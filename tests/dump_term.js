// Headless VM driver for terminal screenshots: no real-time stepping.
// Usage: node tests/dump_term.js symSC.sb3 "expr" /tmp/term.json
const fs = require('fs');
const VM = require('scratch-vm');
console.log = () => {}; console.warn = () => {};
const vm = new VM();
(async () => {
  const sb3 = process.argv[2];
  const expr = process.argv[3];
  const out = process.argv[4] || '/tmp/term.json';
  await vm.loadProject(fs.readFileSync(sb3));
  vm.start();
  clearInterval(vm.runtime._steppingInterval);
  vm.runtime._steppingInterval = null;
  vm.runtime._primitives.pen_stamp = () => {};
  vm.runtime._primitives.pen_clear = () => {};
  const stage = vm.runtime.getTargetForStage();
  const main = vm.runtime.targets.find(t => t.getName() === 'main');
  const printer = vm.runtime.targets.find(t => t.getName() === 'printer');
  const s = n => { const v = Object.values(stage.variables).find(x => x.name === n); return v && v.value; };
  const p = n => { const v = Object.values(printer.variables).find(x => x.name === n); return v && v.value; };
  vm.greenFlag();
  for (let i = 0; i < 160; i++) vm.runtime._step();
  const input = stage.lookupVariableByNameAndType('ui_input', '');
  input.value = expr;
  vm.runtime.startHats('event_whenbroadcastreceived', {BROADCAST_OPTION: 'compute'});
  let done = false;
  for (let i = 0; i < 500; i++) {
    vm.runtime._step();
    if (i % 10 === 0) {
      const tex = s('cas_tex');
      const kinds = s('term_kind') || [];
      if (tex && kinds.indexOf(1) >= 0) { done = true; break; }
    }
  }
  // Let the final term_render broadcast finish before capturing draw calls.
  for (let k = 0; k < 30; k++) vm.runtime._step();
  const data = {
    expr,
    result: s('cas_result'),
    tex: s('cas_tex'),
    lines: s('term_lines'),
    styles: s('term_styles'),
    kinds: s('term_kind'),
    heights: s('term_heights'),
    math: s('term_math'),
    scroll: s('term_scroll'),
    cmds: p('restex_debug'), texerr: p('tex_error'), rterr: p('rt_err'), tokens: p('stex_expr')
  };
  fs.writeFileSync(out, JSON.stringify(data));
  process.exit(0);
})().catch(e => { process.stderr.write(String(e && e.stack || e) + '\n'); process.exit(1); });
