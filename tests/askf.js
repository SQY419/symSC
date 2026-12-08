// Fast ad-hoc runner: load the project once, turbo mode, big work slice per
// step, then run every expression in the same VM session.
//   node askf.js project.sb3 "expr1" "expr2"
const fs = require('fs');
const readline = require('readline');
const VM = require('scratch-vm');
console.log = () => {}; console.warn = () => {}; console.error = () => {};
const out = s => process.stdout.write(s + '\n');
const vm = new VM();
(async () => {
  await vm.loadProject(fs.readFileSync(process.argv[2]));
  const rt = vm.runtime;
  vm.start();
  clearInterval(rt._steppingInterval);
  rt._steppingInterval = null;
  vm.setTurboMode(true);
  rt.currentStepTime = 400;            // 0.75 * 400ms of blocks per step
  rt._primitives.pen_stamp = () => {};
  rt._primitives.pen_clear = () => {};
  const get = n => {
    for (const t of rt.targets) {
      const v = Object.values(t.variables).find(x => x.name === n);
      if (v) return v;
    }
    return null;
  };
  vm.greenFlag();
  for (let i = 0; i < 20; i++) rt._step();
  const inp = get('ui_input'), done = get('ui_done'), res = get('ui_result');
  const extra = get('err');
  let exprs = process.argv.slice(3);
  if (exprs.length === 0) {
    const rl = readline.createInterface({ input: process.stdin });
    const lines = [];
    for await (const line of rl) lines.push(line);
    exprs = lines;
  }
  for (const expr of exprs) {
    if (expr.trim() === '') continue;
    inp.value = expr;
    done.value = 0;
    rt.startHats('event_whenbroadcastreceived', { BROADCAST_OPTION: 'compute' });
    const t0 = Date.now();
    let steps = 0;
    for (; steps < 100000; steps++) {
      rt._step();
      if (Number(done.value) === 1) break;
      if (Date.now() - t0 > 180000) break;
    }
    let r = String(res.value);
    const e = extra ? String(extra.value) : '';
    out(expr + ' => ' + r + '   [' + (Date.now() - t0) + 'ms, ' + steps + ' steps]' + (e ? ' err=' + e : ''));
  }
  process.exit(0);
})().catch(e => { out('FAIL ' + (e && e.stack || e)); process.exit(1); });
