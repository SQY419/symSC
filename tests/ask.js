// Ad-hoc query runner: node tests/ask.js symSC.sb3 "expr1" "expr2" ...
// Prints one `input => output` line per expression (or reads stdin lines when
// no expressions are given).
const fs = require('fs');
const readline = require('readline');
const VM = require('scratch-vm');
console.log = () => {}; console.warn = () => {}; console.error = () => {};
const out = s => process.stdout.write(s + '\n');
const vm = new VM();

function step(n) { for (let i = 0; i < n; i++) vm.runtime._step(); }

(async () => {
  await vm.loadProject(fs.readFileSync(process.argv[2]));
  const rt = vm.runtime;
  vm.start(); clearInterval(rt._steppingInterval); rt._steppingInterval = null;
  rt._primitives.pen_stamp = () => {};
  rt._primitives.pen_clear = () => {};
  const get = n => {
    for (const t of rt.targets) {
      const v = Object.values(t.variables).find(x => x.name === n);
      if (v) return v;
    }
    return null;
  };
  const set = (n, v) => {
    let x = get(n);
    if (!x) {
      // Scratch creates UI variables lazily on first write; mirror that here.
      const stage = rt.getTargetForStage();
      x = stage.lookupOrCreateVariable(n, '');
    }
    x.value = v;
  };
  const start = n => rt.startHats('event_whenbroadcastreceived', { BROADCAST_OPTION: n });

  const run = (e) => {
    set('ui_input', e);
    set('ui_done', 0);
    start('compute');
    step(2);
    for (let i = 0; i < 400000; i++) {
      const d = get('ui_done');
      if (d && Number(d.value) === 1) return String(get('ui_result').value);
      rt._step();
    }
    return 'TIMEOUT';
  };

  let exprs = process.argv.slice(3);
  if (exprs.length === 0) {
    const rl = readline.createInterface({ input: process.stdin });
    const lines = [];
    for await (const line of rl) lines.push(line);
    exprs = lines;
  }
  vm.greenFlag();
  step(300);
  run('1+1');
  for (const e of exprs) {
    if (e.trim() === '') continue;
    out(e + ' => ' + run(e));
  }
  process.exit(0);
})().catch(e => { out('ASK_FAIL: ' + (e && e.stack || e)); process.exit(1); });
