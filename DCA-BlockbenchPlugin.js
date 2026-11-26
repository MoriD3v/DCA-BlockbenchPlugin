/**
 * DCA Blockbench Plugin | MoriDev | 1.0.0
 *
 * Converts a bone's position and rotation keyframes into the DCA v1 format
 * ({dca, length, pos, rot}) and previews the camera animation in Blockbench.
 * Also adds Minecraft ticks (20 TPS) to the animation timeline.
 *
 * Convert() takes a Bedrock animation JSON and converts it to DCA.
 * Each track key follows this format:
 * [time, preX, preY, preZ, postX, postY, postZ, lerp, curve]
 * lerp is 1 for Catmull-Rom, and curve is the easing name or 0.
 * Positions are divided by 16, and values are rounded to 5 decimal places.
 *
 * CompileProjectAnimation() uses Blockbench's native Bedrock exporter on a
 * detached copy of the animation, since the exporter sorts keyframes in place
 * and can create animators when baking IK. Any affected poses are restored
 * after the export.
 *
 * Toolkit handles the Tools → DCA dialog, including animation and bone
 * selection, JSON input, and code generation. Manual code edits are preserved,
 * and renaming only changes the generated variable declaration.
 *
 * CameraSession handles the floating camera preview. Blockbench's Preview
 * class doesn't reliably clean up its global orbit listeners, so the monitor
 * uses a separate scene and WebGL context with a cloned camera. Geometry and
 * materials are shared with the editor, and world matrices are synced live.
 * The camera bone and its children are excluded from the preview.
 *
 * Scrubbing shows the exact DCA pose, while playback approximates Bedrock's
 * one-tick camera transitions. SampleTrack follows the same interpolation
 * logic as DCA.js, going from post to pre and using post at the exact key time.
 *
 * TimelineTicks modifies Blockbench's timeline Vue/DOM directly, since there's
 * no native API for customizing the ruler, cursor counter or keyframe tooltips.
 * The setting is also stored in localStorage to keep it across reloads.
 */
(() => {
    "use strict";

    const TicksPerSecond = 20;
    const DegToRad = Math.PI / 180;
    const NumberPattern = /^\s*[-+]?(\d+\.?\d*|\.\d+)(e[-+]?\d+)?\s*$/i;
    const ReservedWords = new Set("arguments eval await break case catch class const continue debugger default delete do else enum export extends false finally for function if implements import in instanceof interface let new null package private protected public return static super switch this throw true try typeof var void while with yield".split(" "));
    const ModelTypes = new Set(["cube", "mesh", "texture_mesh", "billboard", "spline"]);
    const EmptyOption = "dca_empty";
    const SettingId = "dca_toolkit_timeline_ticks";
    const BackupKey = "dca_toolkit.timeline_ticks";

    const Round = value => Math.round(value * 1e5) / 1e5;
    const Ticks = seconds => Math.round(seconds * TicksPerSecond);
    const DefaultName = (animation, bone) =>
        "dca_" + (animation.replace(/^animation\./, "") + "_" + bone).replace(/[^A-Za-z0-9_]/g, "_");
    const OptionsFor = list => list.length ? Object.fromEntries(list.map(item => [item.id, item.name])) : {[EmptyOption]: "—"};
    const CodeSize = text => {
        const bytes = new Blob([text]).size;
        return bytes < 1024 ? bytes + " B" : (bytes / 1024).toFixed(2) + " KB";
    };

    const Easing = new Map();
    const EaseIn = {
        Sine: t => 1 - Math.cos(t * Math.PI / 2),
        Quad: t => t * t, Cubic: t => t ** 3, Quart: t => t ** 4, Quint: t => t ** 5,
        Expo: t => t === 0 ? 0 : 2 ** (10 * t - 10),
        Circ: t => 1 - Math.sqrt(1 - t * t)
    };
    for (const [name, curve] of Object.entries(EaseIn)) {
        Easing.set("easeIn" + name, curve);
        Easing.set("easeOut" + name, t => 1 - curve(1 - t));
        Easing.set("easeInOut" + name, t => t < 0.5 ? curve(2 * t) / 2 : 1 - curve(2 - 2 * t) / 2);
    }

    let ActiveSession = null;
    let ActiveToolkit, ActiveRuler, TicksSetting, TicksToggle;
    const Resources = [];

    // Bedrock JSON -> DCA

    function Numeric(value, where) {
        if (typeof value === "number" || (typeof value === "string" && NumberPattern.test(value))) {
            const number = Number(value);
            if (Number.isFinite(number)) return number;
        }
        throw new Error(`${where}: expected a finite number. Molang expressions are unsupported.`);
    }

    function Rounded(value) {
        const result = Round(value);
        if (!Number.isFinite(result)) throw new Error("A value exceeds DCA’s five-decimal precision range.");
        return result;
    }

    function Vector(value, divisor, where) {
        const values = Array.isArray(value) ? value : [value, value, value];
        if (values.length !== 3) throw new Error(`${where}: expected three components.`);
        return values.map((v, i) => Rounded(Numeric(v, where + "[" + i + "]") / divisor));
    }

    function ReadTrack(raw, channel, warnings) {
        if (raw === undefined) return null;
        const constant = typeof raw !== "object" || Array.isArray(raw) || raw?.vector !== undefined;
        const entries = constant ? [[0, raw]] : Object.entries(raw || {});
        if (!entries.length) throw new Error(`${channel}: no keyframes.`);
        const divisor = channel === "position" ? 16 : 1;
        const track = entries.map(([time, value]) => {
            const t = Numeric(time, channel + " time");
            if (t < 0) throw new Error(`${channel}: negative keyframe time.`);
            const where = `${channel}@${time}`;
            let pre = value, post = value, lerp = 0, curve = 0;
            if (value && typeof value === "object" && !Array.isArray(value)) {
                for (const key of Object.keys(value)) {
                    if (!["pre", "post", "vector", "lerp_mode", "easing", "easing_args"].includes(key)) {
                        warnings.push(`${where}: ignored property "${key}".`);
                    }
                }
                pre = value.vector !== undefined ? value.vector : value.pre ?? value.post;
                post = value.vector !== undefined ? value.vector : value.post ?? value.pre;
                if (pre === undefined) throw new Error(`${where}: missing pre, post or vector.`);
                if (value.lerp_mode === "catmullrom") lerp = 1;
                else if (value.lerp_mode !== undefined && value.lerp_mode !== "linear") {
                    warnings.push(`${where}: unsupported interpolation "${value.lerp_mode}". Using linear.`);
                }
                if (value.easing === "step" || Easing.has(value.easing)) curve = value.easing;
                else if (value.easing !== undefined && value.easing !== "linear") {
                    warnings.push(`${where}: unsupported easing "${value.easing}". Using linear.`);
                }
                if (value.easing_args !== undefined) warnings.push(`${where}: easing arguments ignored.`);
            }
            return [t, ...Vector(pre, divisor, where), ...Vector(post, divisor, where), lerp, curve];
        }).sort((a, b) => a[0] - b[0]);
        for (let i = 1; i < track.length; i++) {
            if (track[i][0] === track[i - 1][0]) throw new Error(`${channel}: duplicate time ${track[i][0]}.`);
        }
        return track;
    }

    function Convert(animation, boneName, warnings) {
        const bone = animation.bones?.[boneName];
        if (!bone || typeof bone !== "object") throw new Error("Choose a bone with position or rotation keyframes.");
        for (const key of Object.keys(bone)) {
            if (!["position", "rotation", "particle_effects", "sound_effects"].includes(key)) {
                warnings.push(`Bone property "${key}" is ignored by DCA.`);
            }
        }
        if (animation.particle_effects || animation.sound_effects) warnings.push("Particle and sound effects are ignored.");
        if (animation.loop) warnings.push("DCA plays the animation once.");
        const pos = ReadTrack(bone.position, "position", warnings);
        const rot = ReadTrack(bone.rotation, "rotation", warnings);
        if (!pos && !rot) throw new Error("The bone has neither position nor rotation.");
        if (!pos) warnings.push("No position track. The camera stays at the entity origin.");
        if (!rot) warnings.push("No rotation track. The camera faces forward.");
        const last = Math.max(pos?.at(-1)[0] ?? 0, rot?.at(-1)[0] ?? 0);
        const length = animation.animation_length === undefined ? last : Numeric(animation.animation_length, "animation_length");
        if (length < 0) throw new Error("Animation length is negative.");
        if (animation.animation_length === undefined) warnings.push(`Using the last keyframe for duration (${last}s).`);
        if (last > length) warnings.push(`Keyframes after the duration (${length}s) are never reached.`);
        for (const track of [pos, rot]) {
            if (track) for (const key of track) key[0] = Rounded(key[0]);
        }
        return {dca: 1, length: Rounded(length), pos, rot};
    }

    function ValidName(name) {
        return typeof name === "string" && /^[A-Za-z_$][A-Za-z0-9_$]*$/.test(name) && !ReservedWords.has(name);
    }

    function FormatTrack(track) {
        if (!track) return "null";
        return "[\n" + track.map(key => "    " + JSON.stringify(key)).join(",\n") + "\n  ]";
    }

    function FormatCode(data, name) {
        if (!ValidName(name)) {
            throw new Error("Enter a valid JavaScript constant name using letters, digits, _ or $.");
        }
        return `export const ${name} = {\n  dca: 1,\n  length: ${data.length},\n  pos: ${FormatTrack(data.pos)},\n  rot: ${FormatTrack(data.rot)}\n};\n`;
    }

    function ParseFile(text) {
        const warnings = [];
        let json;
        try {
            json = JSON.parse(text);
        } catch (error) {
            const clean = text.replace(/("(?:\\.|[^"\\])*")|\/\/[^\n]*|\/\*[\s\S]*?\*\//g, (match, string) => string || "");
            try { json = JSON.parse(clean); }
            catch { throw new Error("Invalid Bedrock JSON. " + error.message); }
            warnings.push("Comments were stripped before parsing.");
        }
        if (!json?.animations || typeof json.animations !== "object" || Array.isArray(json.animations) || !Object.keys(json.animations).length) {
            throw new Error("The file must contain a nonempty animations object.");
        }
        return {animations: json.animations, warnings};
    }

    function CompileProjectAnimation(animation) {
        const copy = new Animation(animation.getUndoCopy());
        const bake = NullObject.all.some(node => node.ik_target && copy.animators[node.uuid]?.position?.length);
        const poses = bake ? [...Group.all, ...Outliner.elements]
            .filter(node => node.constructor.animator && node.mesh)
            .map(({mesh}) => [mesh, mesh.position.clone(), mesh.quaternion.clone(), mesh.scale.clone()]) : [];
        const time = Timeline.time;
        try {
            const json = AnimationCodec.codecs.bedrock.compileAnimation(copy);
            // The native JSON exporter also rounds numeric values.
            return JSON.parse(compileJSON(json, {small: true}));
        } finally {
            if (bake) {
                Timeline.time = time;
                for (const [mesh, position, rotation, scale] of poses) {
                    mesh.position.copy(position);
                    mesh.quaternion.copy(rotation);
                    mesh.scale.copy(scale);
                }
                Canvas.scene.updateMatrixWorld();
            }
        }
    }

    // Camera pose sampling

    function SampleTrack(track, time, out) {
        if (!track) return out.set(0, 0, 0);
        let lo = 0, hi = track.length - 1;
        if (time <= track[0][0]) return out.fromArray(track[0], 4);
        if (time >= track[hi][0]) return out.fromArray(track[hi], 4);
        while (hi - lo > 1) {
            const mid = (lo + hi) >>> 1;
            if (track[mid][0] <= time) lo = mid;
            else hi = mid;
        }
        const a = track[lo], b = track[hi];
        if (a[8] === "step") return out.fromArray(a, 4);
        let u = (time - a[0]) / (b[0] - a[0]);
        if (a[8]) u = Easing.get(a[8])(u);
        const smooth = a[7] === 1 || b[7] === 1;
        const before = track[lo - 1] || a, after = track[hi + 1] || b;
        for (let i = 0; i < 3; i++) {
            const p1 = a[i + 4], p2 = b[i + 1];
            let value = p1 + (p2 - p1) * u;
            if (smooth) {
                const p0 = before[i + 4], p3 = after[i + 1];
                value = 0.5 * (2*p1 + (-p0+p2)*u + (2*p0-5*p1+4*p2-p3)*u*u + (-p0+3*p1-3*p2+p3)*u*u*u);
            }
            out.setComponent(i, value);
        }
        return out;
    }

    function CameraPose(data, time, pose, angles) {
        SampleTrack(data.pos, time, pose.position);
        // Entity yaw zero faces +Z in Minecraft and -Z in the model view. Left is editor -X.
        pose.position.x *= -16;
        pose.position.y *= 16;
        pose.position.z *= 16;
        SampleTrack(data.rot, time, angles).multiplyScalar(DegToRad);
        const up = -Math.sin(angles.x);
        const left = -Math.cos(angles.x) * Math.sin(angles.y);
        const dirLeft = left * Math.cos(angles.z) - up * Math.sin(angles.z);
        const dirUp = left * Math.sin(angles.z) + up * Math.cos(angles.z);
        let forward = Math.cos(angles.x) * Math.cos(angles.y);
        if (Math.hypot(dirLeft, forward) < 0.01) forward = 0.01;
        pose.pitch = -Math.atan2(dirUp, Math.hypot(dirLeft, forward));
        pose.yaw = Math.atan2(-dirLeft, forward);
    }

    // Camera preview

    class CameraSession {
        constructor(animation, bone, data) {
            this.animation = animation;
            this.bone = bone.name;
            this.animatorId = bone.id;
            this.data = data;
            this.lastTick = null;
            this.angles = new THREE.Vector3();
            this.from = {position: new THREE.Vector3(), yaw: 0, pitch: 0};
            this.to = {position: new THREE.Vector3(), yaw: 0, pitch: 0};
            this.events = [];
            this.frame = 0;
            this.moved = false;
        }

        open() {
            const el = Interface.createElement;
            const close = el("button", {type: "button", title: "Stop camera preview", "aria-label": "Stop camera preview"}, Blockbench.getIconNode("close"));
            close.onclick = StopPreview;
            this.label = el("span");
            this.label.textContent = this.bone;
            this.handle = el("header", {title: "Drag camera preview"}, [Blockbench.getIconNode("videocam"), this.label, close]);
            this.surface = el("div", {class: "dca_camera_surface"});
            this.host = el("section", {id: "dca_camera_preview", "aria-label": "DCA Camera Preview"}, [this.handle, this.surface]);
            this.camera = Preview.selected.camPers.clone();
            this.camera.layers.set(0);
            this.renderer = new THREE.WebGLRenderer({alpha: true, antialias: Settings.get("antialiasing")});
            this.renderer.setClearColor(0, 0);
            this.surface.append(this.renderer.domElement);
            this.scene = new THREE.Scene();
            this.collectScene();
            document.body.append(this.host);
            this.enableDragging();
            this.observer = new ResizeObserver(() => {
                this.resize();
                this.schedule();
            });
            this.observer.observe(Interface.preview);
            this.observer.observe(Interface.work_screen);
            this.observer.observe(this.surface);
            this.resize();
            this.events.push(Blockbench.on("display_animation_frame timeline_pause update_settings", () => this.schedule()));
            this.events.push(Blockbench.on("update_scene_shading", () => {
                this.collectScene();
                this.schedule();
            }));
            this.unwatch = Timeline.vue.$watch("playhead", () => this.schedule());
            this.draw();
        }

        collectScene() {
            this.scene.clear();
            this.drawables = [];
            for (const element of Outliner.elements) {
                if (!ModelTypes.has(element.type) || !element.mesh?.isMesh) continue;
                let parent = element;
                while (parent && parent !== "root" && parent.uuid !== this.animatorId) parent = parent.parent;
                if (parent?.uuid === this.animatorId) continue;
                const mesh = element.mesh;
                const copy = new THREE.Mesh(mesh.geometry, mesh.material);
                copy.matrixAutoUpdate = false;
                copy.renderOrder = mesh.renderOrder;
                this.scene.add(copy);
                this.drawables.push({source: mesh, copy});
            }
            this.lights = [];
            Canvas.scene.traverse(node => {
                if (!node.isLight) return;
                const copy = node.clone(false);
                copy.matrixAutoUpdate = false;
                if (node.target) copy.target = node.target;
                this.scene.add(copy);
                this.lights.push({source: node, copy});
            });
        }

        renderScene() {
            // Blockbench updates the animation before the preview renders, so world matrices and inherited visibility are already up to date.
            for (const {source, copy} of this.drawables) {
                let ancestor = source;
                while (ancestor && ancestor.visible && ancestor !== Canvas.scene) ancestor = ancestor.parent;
                copy.visible = ancestor === Canvas.scene;
                if (!copy.visible) continue;
                copy.matrix.copy(source.matrixWorld);
                copy.matrixWorldNeedsUpdate = true;
                copy.material = source.material;
                copy.geometry = source.geometry;
                copy.morphTargetInfluences = source.morphTargetInfluences;
            }
            for (const {source, copy} of this.lights) {
                source.updateWorldMatrix(true, false);
                copy.matrix.copy(source.matrixWorld);
                copy.matrixWorldNeedsUpdate = true;
                copy.color.copy(source.color);
                copy.intensity = source.intensity;
                copy.visible = source.visible;
            }
            this.scene.environment = Canvas.scene.environment;
            this.renderer.render(this.scene, this.camera);
        }

        enableDragging() {
            const handle = this.handle;
            let drag;
            handle.onpointerdown = event => {
                if (drag || event.button !== 0 || event.target.closest("button")) return;
                const rect = this.host.getBoundingClientRect();
                drag = {id: event.pointerId, x: event.clientX - rect.left, y: event.clientY - rect.top};
                handle.setPointerCapture(event.pointerId);
                handle.classList.add("dca_dragging");
                event.preventDefault();
            };
            handle.onpointermove = event => {
                if (event.pointerId !== drag?.id) return;
                this.moved = true;
                this.place(event.clientX - drag.x, event.clientY - drag.y);
            };
            handle.onpointerup = handle.onpointercancel = event => {
                if (handle.hasPointerCapture(event.pointerId)) handle.releasePointerCapture(event.pointerId);
            };
            handle.onlostpointercapture = () => {
                drag = null;
                handle.classList.remove("dca_dragging");
            };
        }

        place(x, y) {
            const bounds = this.bounds;
            this.x = Math.max(bounds.left, Math.min(x, bounds.right - this.width));
            this.y = Math.max(bounds.top, Math.min(y, bounds.bottom - this.height));
            this.host.style.left = this.x + "px";
            this.host.style.top = this.y + "px";
        }

        resize() {
            const viewport = Interface.preview.getBoundingClientRect();
            const work = Interface.work_screen.getBoundingClientRect();
            this.bounds = {
                left: Math.max(0, work.left), top: Math.max(0, work.top),
                right: Math.min(window.innerWidth, work.right), bottom: Math.min(window.innerHeight, work.bottom)
            };
            this.host.style.width = Math.min(viewport.width * 0.42, 440) + "px";
            this.width = this.host.offsetWidth;
            this.height = this.host.offsetHeight;
            this.place(this.moved ? this.x : viewport.right - this.width - 8,
                this.moved ? this.y : viewport.bottom - this.height - 8);
            const width = this.surface.clientWidth, height = this.surface.clientHeight;
            if (!width || !height) return;
            this.renderer.setPixelRatio(window.devicePixelRatio);
            this.renderer.setSize(width, height, false);
            this.camera.aspect = width / height;
            this.camera.updateProjectionMatrix();
        }

        schedule() {
            if (this.frame || ActiveSession !== this) return;
            this.frame = requestAnimationFrame(() => {
                this.frame = 0;
                if (ActiveSession === this) this.draw();
            });
        }

        draw() {
            if (!Modes.animate || Animation.selected !== this.animation) return StopPreview();
            const camera = this.camera;
            const time = Timeline.time;
            let pitch, yaw;
            if (Timeline.playing) {
                // setCamera receives a new target each tick, with a one tick linear transition.
                const tick = Math.floor(time * TicksPerSecond);
                const blend = time * TicksPerSecond - tick;
                if (tick !== this.lastTick) {
                    if (this.lastTick !== null && tick === this.lastTick + 1) {
                        const previous = this.from;
                        this.from = this.to;
                        this.to = previous;
                    } else {
                        CameraPose(this.data, Math.min(Math.max(0, tick - 1) / TicksPerSecond, this.data.length), this.from, this.angles);
                    }
                    CameraPose(this.data, Math.min(tick / TicksPerSecond, this.data.length), this.to, this.angles);
                    this.lastTick = tick;
                }
                camera.position.lerpVectors(this.from.position, this.to.position, blend);
                pitch = this.from.pitch + (this.to.pitch - this.from.pitch) * blend;
                const delta = this.to.yaw - this.from.yaw;
                yaw = this.from.yaw + (delta + 2*Math.PI * Math.round(-delta / (2*Math.PI))) * blend;
            } else {
                this.lastTick = null;
                CameraPose(this.data, Math.min(time, this.data.length), this.to, this.angles);
                camera.position.copy(this.to.position);
                pitch = this.to.pitch;
                yaw = this.to.yaw;
            }
            camera.rotation.set(-pitch, -yaw, 0, "YXZ");
            this.renderer.toneMapping = Preview.selected.renderer.toneMapping;
            this.renderScene();
        }

        refresh() {
            if (!Animation.all.includes(this.animation) || Animation.selected !== this.animation) return StopPreview();
            try {
                const source = CompileProjectAnimation(this.animation);
                const group = OutlinerNode.uuids[this.animatorId];
                const animator = this.animation.animators[this.animatorId];
                this.bone = group?.name || animator?.name || this.bone;
                this.data = Convert(source, this.bone, []);
                this.collectScene();
                this.lastTick = null;
                this.label.textContent = this.bone;
                this.schedule();
            } catch (error) {
                StopPreview();
                Blockbench.showQuickMessage("Camera preview stopped. " + error.message, 4000);
            }
        }

        dispose() {
            cancelAnimationFrame(this.frame);
            this.observer?.disconnect();
            this.unwatch?.();
            this.events.forEach(event => event.delete());
            if (this.handle) {
                this.handle.onpointerdown = this.handle.onpointermove = this.handle.onpointerup = null;
                this.handle.onpointercancel = this.handle.onlostpointercapture = null;
            }
            this.host?.remove();
            this.scene?.clear();
            if (this.renderer) {
                this.renderer.dispose();
                this.renderer.forceContextLoss();
            }
        }
    }

    function StopPreview() {
        const previous = ActiveSession;
        ActiveSession = null;
        previous?.dispose();
    }

    // Toolkit dialog

    class Toolkit {
        constructor() {
            this.animations = [];
            this.bones = [];
            this.source = "project";
            this.notice = Interface.createElement("div", {class: "dca_notice", role: "status"});
            this.details = Interface.createElement("div", {class: "dca_details"});
            this.dialog = new Dialog("dca_toolkit_dialog", {
                title: "DCA", width: 650, buttons: ["Close"], cancelIndex: 0,
                part_order: ["form", "lines"], lines: [this.details, this.notice],
                form: {
                    dca_source: {label: "Source", type: "select", options: {project: "Open project", json: "Bedrock JSON"}},
                    dca_import: {type: "buttons", buttons: ["Open or Paste JSON…"], condition: form => form?.dca_source === "json",
                        click: () => this.inputDialog.show()},
                    dca_animation: {label: "Animation", type: "select", options: () => OptionsFor(this.animations)},
                    dca_bone: {label: "Bone", type: "select", options: () => OptionsFor(this.bones)},
                    dca_name: {label: "Constant", type: "text", description: "JavaScript constant name", placeholder: "dca_animation_camera"},
                    dca_run: {type: "buttons", buttons: ["Generate Code", "Camera Preview"],
                        click: index => index === 0 ? this.generate() : this.preview()},
                    dca_code: {label: "JavaScript", type: "textarea", style: "code", full_width: true, height: 200,
                        placeholder: "Generated JavaScript appears here."},
                    dca_output: {type: "buttons", buttons: ["Copy Code", "Export .js…"],
                        click: index => this.output(index)}
                },
                onFormChange: form => this.changed(form)
            });
            this.inputDialog = new Dialog("dca_toolkit_input", {
                title: "Bedrock Animation JSON", width: 560, buttons: ["Use JSON", "Cancel"],
                form: {
                    dca_pick_file: {type: "buttons", buttons: ["Open JSON File…"], click: () => {
                        Blockbench.import({type: "Bedrock Animation", extensions: ["json"], readtype: "text"}, files => {
                            if (!files.length || Dialog.open !== this.inputDialog) return;
                            this.inputDialog.setFormValues({dca_json: files[0].content}, false);
                        });
                    }},
                    dca_json: {type: "textarea", label: "Animation JSON", full_width: true, height: 220, style: "code",
                        placeholder: "Paste Bedrock animation JSON here."}
                },
                onConfirm: ({dca_json}) => {
                    try {
                        this.file = ParseFile(dca_json);
                        this.reload();
                    } catch (error) {
                        Blockbench.showQuickMessage(error.message, 4000);
                        return false;
                    }
                }
            });
        }

        open() {
            if (Project !== this.project) {
                this.project = Project;
                this.source = "project";
            }
            this.dialog.show();
            this.dialog.setFormValues({dca_source: this.source});
            this.reload(true);
        }

        reload(preferSelection = false) {
            const current = this.item;
            if (this.source === "project") {
                this.animations = Animation.all.map(anim => ({id: anim.uuid, name: anim.name, anim}));
            } else {
                this.animations = Object.entries(this.file?.animations || {}).map(([name, json]) => ({id: "json/" + name, name, json}));
            }
            const active = preferSelection && this.source === "project" && Animation.selected;
            const item = this.animations.find(a => a.id === active?.uuid)
                || this.animations.find(a => a.id === current?.id) || this.animations[0];
            this.selectAnimation(item, preferSelection);
        }

        selectAnimation(item, preferSelection = true) {
            this.item = item;
            this.compiled = null;
            this.bones = [];
            let message;
            if (item) {
                try {
                    this.compiled = item.anim ? CompileProjectAnimation(item.anim) : item.json;
                    const names = Object.keys(this.compiled?.bones || {});
                    const ids = new Map(), duplicates = new Set();
                    if (item.anim) {
                        for (const animator of Object.values(item.anim.animators)) {
                            if (animator.type !== "bone" || !(animator.rotation_global || animator.keyframes.length)) continue;
                            if (ids.has(animator.name)) duplicates.add(animator.name);
                            ids.set(animator.name, animator.uuid);
                        }
                        for (const group of Group.all) {
                            if (!ids.has(group.name)) ids.set(group.name, group.uuid);
                        }
                    }
                    this.bones = names.map(name => ({name, id: ids.get(name) || "bone/" + name, duplicate: duplicates.has(name)}));
                } catch (error) { message = error.message; }
            }
            const selectedIds = preferSelection && item?.anim ? [Group.first_selected?.uuid, Timeline.selected_animator?.uuid] : [];
            const hasTracks = bone => {
                const tracks = this.compiled.bones[bone.name];
                return tracks?.position !== undefined || tracks?.rotation !== undefined;
            };
            const bone = selectedIds.map(id => this.bones.find(b => b.id === id)).find(Boolean)
                || this.bones.find(b => b.id === this.bone?.id)
                || this.bones.find(hasTracks)
                || this.bones[0];
            this.dialog.setFormValues({dca_animation: item?.id || EmptyOption, dca_bone: bone?.id || EmptyOption}, false);
            this.selectBone(bone, message);
        }

        selectBone(bone, error) {
            const key = JSON.stringify([this.source, this.item?.id, this.item?.name, bone?.name]);
            const same = key === this.lastKey;
            this.lastKey = key;
            this.bone = bone;
            this.name = same ? this.name : (bone ? DefaultName(this.item.name, bone.name) : "");
            this.dialog.setFormValues({dca_name: this.name}, false);
            this.build(same, error);
        }

        build(preserveEdits, error) {
            const warnings = this.source === "json" ? [...(this.file?.warnings || [])] : [];
            this.warnings = warnings;
            this.data = null;
            try {
                if (error) throw new Error(error);
                if (!this.item) throw new Error(this.source === "project" ? "Add an animation to the project or choose Bedrock JSON." : "Open a JSON file or paste an animation.");
                if (!this.bone) throw new Error("This animation has no exported bones.");
                if (this.bone.duplicate) warnings.push("Multiple animated bones share this name. The Bedrock export keeps the last track. Give the bones distinct names to export each one.");
                this.data = Convert(this.compiled, this.bone.name, warnings);
                const generated = FormatCode(this.data, this.name);
                if (!preserveEdits || this.original !== generated) this.dialog.setFormValues({dca_code: generated}, false);
                this.original = generated;
                this.setNotice(warnings, false);
            } catch (failure) {
                this.original = null;
                this.dialog.setFormValues({dca_code: ""}, false);
                this.setNotice([...warnings, failure.message], true);
            }
            this.updateOutput(this.dialog.getFormResult().dca_code);
        }

        generate() {
            this.original = null;
            this.reload();
        }

        changed(form) {
            if (form.dca_source !== this.source) {
                this.source = form.dca_source;
                this.reload(true);
            } else if (form.dca_animation !== (this.item?.id || EmptyOption)) {
                this.selectAnimation(this.animations.find(a => a.id === form.dca_animation));
            } else if (form.dca_bone !== (this.bone?.id || EmptyOption)) {
                this.selectBone(this.bones.find(b => b.id === form.dca_bone));
            } else if (form.dca_name !== this.name) {
                this.rename(form.dca_name, form.dca_code);
            } else {
                this.updateOutput(form.dca_code);
            }
        }

        rename(name, text) {
            this.name = name;
            if (!this.data) return;
            try {
                const generated = FormatCode(this.data, name);
                if (this.original && this.original !== text) {
                    const declaration = this.original.slice(0, this.original.indexOf(" = {"));
                    if (text.startsWith(declaration + " =")) text = "export const " + name + text.slice(declaration.length);
                } else {
                    text = generated;
                }
                this.original = generated;
                this.dialog.setFormValues({dca_code: text}, false);
                this.setNotice(this.warnings, false);
            } catch (error) {
                this.setNotice([...this.warnings, error.message], true);
            }
            this.updateOutput(text);
        }

        setNotice(messages, error) {
            this.notice.classList.toggle("dca_error", error);
            this.notice.textContent = messages.join("\n");
        }

        updateOutput(text) {
            const data = this.data;
            const edited = text && text !== this.original;
            this.details.textContent = data
                ? `${data.length} s  ·  ${data.pos?.length || 0} position keys  ·  ${data.rot?.length || 0} rotation keys  ·  ${CodeSize(text)}${edited ? "  ·  Edited" : ""}`
                : "";
            const formData = this.dialog.form.form_data;
            for (const button of formData.dca_output.bar.querySelectorAll("button")) button.disabled = !text;
            const [generate, preview] = formData.dca_run.bar.querySelectorAll("button");
            generate.disabled = !this.bone;
            preview.disabled = !this.canPreview();
            preview.title = preview.disabled ? "Select this project animation in Animate mode to preview it." :
                "Preview the converted tracks. Manual code edits apply to copy and export.";
        }

        canPreview() {
            return !!this.data && Modes.animate && !!this.item?.anim && this.item.anim === Animation.selected;
        }

        preview() {
            if (!this.canPreview()) return;
            StopPreview();
            try {
                ActiveSession = new CameraSession(this.item.anim, this.bone, this.data);
                ActiveSession.open();
                this.dialog.hide();
            } catch (error) {
                StopPreview();
                this.setNotice(["Could not open the camera preview. " + error.message], true);
            }
        }

        async output(index) {
            const text = this.dialog.getFormResult().dca_code;
            if (!text) return;
            if (index === 1) {
                Blockbench.export({resource_id: "dca_toolkit_js", type: "JavaScript", extensions: ["js"],
                    name: ValidName(this.name) ? this.name : "camera_animation", content: text, savetype: "text"});
                return;
            }
            try {
                if (!Blockbench.isWeb) Clipbench.setText(text);
                else await navigator.clipboard.writeText(text);
                Blockbench.showQuickMessage("Code copied.");
            } catch {
                const area = this.dialog.object.querySelector("#dca_code");
                area.focus();
                area.select();
                Blockbench.showQuickMessage(document.execCommand("copy") ? "Code copied." : "Code selected. Use Copy to copy it.");
            }
        }

        close() {
            for (const dialog of [this.inputDialog, this.dialog]) {
                if (Dialog.stack.includes(dialog)) dialog.hide();
            }
        }

        dispose() {
            this.close();
            for (const dialog of [this.inputDialog, this.dialog]) {
                dialog.resize_observer?.disconnect();
                dialog.delete();
            }
        }
    }

    // Timeline ticks

    class TimelineTicks {
        constructor() {
            this.watchers = [];
            this.enter = event => this.hover(event.target);
            this.leave = event => {
                if (!this.tip?.node.contains(event.relatedTarget)) this.clearTip();
            };
        }

        start() {
            const vm = Timeline.vue;
            if (!Modes.animate || !vm || this.root) return;
            this.root = vm.$el;
            this.ruler = this.root.querySelector("#timeline_time");
            this.root.classList.add("dca_ticks");
            this.counter = Interface.createElement("output", {class: "dca_live_tick", title: "Nearest Minecraft tick at 20 TPS", "aria-live": "off"});
            this.root.querySelector("#timeline_corner").append(this.counter);
            this.watchers.push(vm.$watch(() => Ticks(vm.playhead), tick => { this.counter.textContent = tick + "t"; }, {immediate: true}));
            this.watchers.push(vm.$watch(() => {
                const marks = vm.timecodes;
                return [marks.length, marks[0]?.time, marks[0]?.width, marks.at(-1)?.time, vm.size, settings.timecode_frame_number.value].join("/");
            }, () => vm.$nextTick(() => { if (this.root === vm.$el) this.drawRuler(vm); }), {immediate: true}));
            this.root.addEventListener("pointerover", this.enter);
            this.root.addEventListener("pointerout", this.leave);
        }

        drawRuler(vm) {
            const frames = settings.timecode_frame_number.value;
            this.root.classList.toggle("dca_frame_ruler", frames);
            const nodes = this.ruler.getElementsByClassName("timeline_timecode");
            let nextFree = -Infinity;
            for (let i = 0; i < nodes.length; i++) {
                const mark = vm.timecodes[i];
                if (!mark) continue;
                const node = nodes[i];
                const tick = Ticks(mark.time) + "t";
                const seconds = frames ? Round(mark.time) + "s" : "";
                const left = mark.time * vm.size;
                if (left >= nextFree) {
                    node.dataset.dcaTick = tick;
                    if (frames) node.dataset.dcaSeconds = seconds;
                    else delete node.dataset.dcaSeconds;
                    nextFree = left + 8 * Math.max(tick.length, frames ? seconds.length : 0) + 5;
                } else {
                    delete node.dataset.dcaTick;
                    delete node.dataset.dcaSeconds;
                }
            }
        }

        hover(target) {
            const node = target.closest(".keyframe");
            if (node === this.tip?.node) return;
            this.clearTip();
            if (!node || target.closest(".keyframe_bezier_handle")) return;
            const uuid = node.id.replace(/^_/, "");
            const key = Timeline.keyframes.find(k => k.uuid === uuid);
            if (!key) return;
            const tip = this.tip = {node, base: node.getAttribute("title")};
            const update = () => {
                if (this.tip !== tip) return;
                const current = node.getAttribute("title");
                if (current !== tip.text) tip.base = current;
                tip.text = (tip.base ? tip.base + "\n" : "") + `Time: ${Round(key.time)}s\nMinecraft Tick: ${Ticks(key.time)}t`;
                if (current !== tip.text) node.title = tip.text;
            };
            update();
            tip.unwatch = Timeline.vue.$watch(() => key.time, update);
            tip.observer = new MutationObserver(update);
            tip.observer.observe(node, {attributes: true, attributeFilter: ["title"]});
        }

        clearTip() {
            const tip = this.tip;
            if (!tip) return;
            this.tip = null;
            tip.observer.disconnect();
            tip.unwatch();
            if (tip.node.getAttribute("title") !== tip.text) return;
            if (tip.base === null) tip.node.removeAttribute("title");
            else tip.node.title = tip.base;
        }

        stop() {
            if (!this.root) return;
            this.clearTip();
            this.watchers.splice(0).forEach(unwatch => unwatch());
            this.root.removeEventListener("pointerover", this.enter);
            this.root.removeEventListener("pointerout", this.leave);
            this.root.classList.remove("dca_ticks", "dca_frame_ruler");
            this.counter.remove();
            for (const node of this.ruler.querySelectorAll("[data-dca-tick], [data-dca-seconds]")) {
                delete node.dataset.dcaTick;
                delete node.dataset.dcaSeconds;
            }
            this.root = this.counter = this.ruler = null;
        }
    }

    const Styles = `
        #dca_toolkit_dialog .dca_details, #dca_toolkit_dialog .dca_notice {
            margin: 5px 0; font-size: .87em; color: var(--color-subtle_text);
        }
        #dca_toolkit_dialog .dca_notice {white-space: pre-line; max-height: 6em; overflow: auto;}
        #dca_toolkit_dialog .dca_notice.dca_error {color: var(--color-error);}
        #dca_toolkit_dialog #dca_code {font-family: var(--font-code); white-space: pre; overflow: auto;}
        #dca_toolkit_dialog .dca_details:empty, #dca_toolkit_dialog .dca_notice:empty {display: none;}
        #dca_camera_preview {
            position: fixed; z-index: 13;
            border: 1px solid var(--color-border); background: var(--color-back); color: var(--color-text);
        }
        #dca_camera_preview header {
            display: flex; align-items: center; gap: 6px; height: 26px; padding-left: 6px;
            background: var(--color-ui); font-size: .85em;
            touch-action: none; user-select: none; cursor: grab;
        }
        #dca_camera_preview header.dca_dragging {cursor: grabbing;}
        #dca_camera_preview header span {flex: 1; overflow: hidden; text-overflow: ellipsis; white-space: nowrap;}
        #dca_camera_preview header i {font-size: 16px;}
        #dca_camera_preview header button {width: 26px; min-width: 26px; height: 24px; padding: 0;}
        #dca_camera_preview .dca_camera_surface {aspect-ratio: 16/9; overflow: hidden; pointer-events: none;}
        #dca_camera_preview canvas {display: block; width: 100%; height: 100%;}
        #timeline_vue.dca_ticks {--dca-ruler-height: 42px;}
        #timeline_vue.dca_ticks.dca_frame_ruler {--dca-ruler-height: 56px;}
        #timeline_vue.dca_ticks #timeline_header {height: var(--dca-ruler-height);}
        #timeline_vue.dca_ticks #timeline_body {height: calc(100% - var(--dca-ruler-height) - 2px);}
        #timeline_vue.dca_ticks #timeline_corner {position: relative; align-items: flex-start;}
        #timeline_vue.dca_ticks .dca_live_tick, #timeline_vue.dca_ticks .timeline_timecode::after,
        #timeline_vue.dca_ticks .timeline_timecode[data-dca-seconds]::before {
            font: 11px/14px var(--font-code); white-space: nowrap; color: var(--color-subtle_text);
            position: absolute; pointer-events: none;
        }
        #timeline_vue.dca_ticks .dca_live_tick {bottom: 1px; left: 8px;}
        #timeline_vue.dca_ticks .timeline_timecode[data-dca-tick]::after {content: attr(data-dca-tick); bottom: 7px; left: -2px;}
        #timeline_vue.dca_ticks .timeline_timecode[data-dca-seconds]::before {content: attr(data-dca-seconds); bottom: 21px; left: -2px;}
        #timeline_vue.dca_ticks .timeline_marker {top: auto; bottom: 0;}
    `;

    // Plugin registration

    function SyncTicks() {
        if (!TicksSetting) return;
        if (TicksToggle) {
            TicksToggle.value = !!TicksSetting.value;
            TicksToggle.updateEnabledState();
        }
        if (TicksSetting.value && Modes.animate) ActiveRuler.start();
        else ActiveRuler.stop();
    }

    BBPlugin.register("DCA-BlockbenchPlugin", {
        title: "DCA Blockbench Plugin", author: "MoriDev", version: "1.0.0",
        // 5.1 released the per-animation Bedrock AnimationCodec, that's why it's the minimum version.
        min_version: "5.1.0", variant: "both", icon: "videocam",
        tags: ["Minecraft: Bedrock Edition", "Animation"],
        description: "Convert bone animations to DCA, preview camera motion and read Minecraft ticks on the timeline.",
        about: "Go to Tools → DCA to convert an animation from your project or a Bedrock JSON file.\n\nCamera Preview uses the active animation in Animate mode. You can move the preview window by dragging its title bar. The camera bone and everything inside it are hidden for a cleaner view of the model.\n\nThe preview uses the editor's FOV and assumes the entity is standing still at the model origin with a yaw of 0 and nothing blocking the camera's path. Scrubbing through the timeline shows the exact DCA pose, while playback approximates Bedrock's linear 0.05s camera transitions at 20 TPS.\n\nWorld collisions, chunk loading, player camera settings, and the return to third person are handled by the game itself.\n\nAny manual changes to the generated code are included when copying or exporting, but the preview always uses the converted animation tracks.\n\nYou can toggle Timeline Ticks under View → Timeline Ticks. This affects the timeline ruler, cursor counter, and keyframe tooltips.",
        onload() {
            if (ActiveRuler) return;
            ActiveRuler = new TimelineTicks();
            ActiveToolkit = new Toolkit();
            Resources.push(Blockbench.addCSS(Styles));
            TicksSetting = new Setting(SettingId, {
                name: "Timeline Ticks", category: "interface", type: "toggle",
                description: "Show the nearest Minecraft tick on the timeline ruler, cursor and keyframes at 20 TPS.",
                value: localStorage.getItem(BackupKey) !== "false", onChange: SyncTicks
            });
            TicksToggle = new Toggle("dca_toolkit_toggle_ticks", {
                name: "Timeline Ticks", description: TicksSetting.description, category: "animation", linked_setting: SettingId
            });
            const action = new Action("dca_toolkit_open", {
                name: "DCA", description: "Generate JavaScript and preview a DCA camera animation.",
                icon: "videocam", category: "animation", click: () => ActiveToolkit.open()
            });
            MenuBar.addAction(action, "tools");
            MenuBar.addAction(TicksToggle, "view");
            Resources.push(action, TicksToggle,
                Blockbench.on("select_mode select_project update_settings", SyncTicks),
                Blockbench.on("unselect_mode", () => { ActiveRuler.stop(); StopPreview(); }),
                Blockbench.on("unselect_project", () => {
                    StopPreview();
                    ActiveToolkit.close();
                    ActiveToolkit.project = ActiveToolkit.item = ActiveToolkit.compiled = ActiveToolkit.data = null;
                    ActiveToolkit.animations = [];
                    ActiveToolkit.bones = [];
                }),
                Blockbench.on("select_animation remove_animation select_animation_controller_state", () => {
                    if (ActiveSession && (Animation.selected !== ActiveSession.animation || !Animation.all.includes(ActiveSession.animation))) StopPreview();
                    if (Dialog.open === ActiveToolkit.dialog) ActiveToolkit.reload(true);
                }),
                Blockbench.on("finished_edit undo redo", event => {
                    const aspects = event.aspects;
                    if (aspects && !(aspects.keyframes || aspects.animations || aspects.groups || aspects.outliner || aspects.elements)) return;
                    ActiveSession?.refresh();
                    if (Dialog.open === ActiveToolkit.dialog && ActiveToolkit.source === "project") ActiveToolkit.reload();
                })
            );
            SyncTicks();
        },
        onunload() {
            if (!ActiveRuler) return;
            StopPreview();
            ActiveRuler.stop();
            ActiveToolkit.dispose();
            Resources.splice(0).reverse().forEach(resource => resource.delete());
            Settings.stored[SettingId] = {value: TicksSetting.master_value};
            localStorage.setItem(BackupKey, String(TicksSetting.master_value));
            TicksSetting.delete();
            TicksSetting = TicksToggle = ActiveToolkit = ActiveRuler = null;
        }
    });
})();
