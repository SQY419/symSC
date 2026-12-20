// Drive the real UI API of a symSC sb3 (e.g. ../symSC-backup.sb3) and run
// arbitrary expressions through ui_input + "compute", reading ui_result.
// Usage: node run_cases_api.js <sb3> <cases-file> [out.json]
// Cases file: one expression per line; blank and '#' comment lines ignored.
// Status per case: ok | timeout.
const fs = require('fs');
const VM = require('scratch-vm');
console.log = () => {};
console.warn = () => {};
console.error = () => {};

const sb3 = process.argv[2];
const casesFile = process.argv[3];
const outFile = process.argv[4] || null;
const MAX_STEPS = parseInt(process.env.MAX_STEPS || '3000000', 10);
const maxMs = parseInt(process.env.CASE_TIMEOUT_MS || '120000', 10);
const cases = fs.readFileSync(casesFile, 'utf8').split(/\r?\n/)
  .map(s => s.trim()).filter(s => s !== '' && !s.startsWith('#'));

function listIn(target, name) {
  return Object.values(target.variables).find(v => v.type === 'list' && v.name === name);
}
function varIn(target, name) {
  return Object.values(target.variables).find(v => v.name === name);
}

async function boot() {
  const vm = new VM();
  await vm.loadProject(fs.readFileSync(sb3));
  vm.start();
  vm.greenFlag();
  const deadline = Date.now() + 120000;
  let stage = null;
  while (Date.now() < deadline) {
    stage = vm.runtime.targets.find(t => t.getName() === 'Stage');
    const ready = stage && varIn(stage, 'app_ready');
    if (ready && ready.value == 1) break;
    vm.runtime._step();
  }
  if (!stage || !varIn(stage, 'app_ready') || varIn(stage, 'app_ready').value != 1) {
    throw new Error('app did not become ready');
  }
  return vm;
}

(async () => {
  let vm = await boot();
  const results = [];
  const writeOut = () => {
    if (outFile) fs.writeFileSync(outFile, JSON.stringify(results, null, 2));
  };
  for (const expr of cases) {
    const stage = vm.runtime.targets.find(t => t.getName() === 'Stage');
    const set = (n, val) => { const v = varIn(stage, n); if (!v) throw new Error('missing var ' + n); v.value = val; };
    const get = (n) => { const v = varIn(stage, n); return v ? v.value : undefined; };
    set('ui_input', expr);
    set('ui_done', 0);
    const t0 = Date.now();
    vm.runtime.startHats('event_whenbroadcastreceived', { BROADCAST_OPTION: 'compute' });
    let steps = 0, status = 'ok';
    while (steps++ < MAX_STEPS) {
      vm.runtime._step();
      if (get('ui_done') == 1) break;
      if ((steps & 1023) === 0 && Date.now() - t0 > maxMs) { status = 'timeout'; break; }
    }
    if (get('ui_done') != 1) status = 'timeout';
    results.push({
      case: expr,
      result: status === 'ok' ? String(get('ui_result')) : '',
      error: status === 'ok' ? String(get('ui_error_en')) : '',
      status,
      wall_ms: Date.now() - t0,
      steps,
      ui_ms: status === 'ok' ? get('ui_ms') : null,
    });
    process.stderr.write(`[${results.length}/${cases.length}] ${status} ${expr} => ${JSON.stringify(results[results.length - 1].result)} (${results[results.length - 1].wall_ms}ms)\n`);
    if (status === 'timeout') {
      writeOut();
      // Reset the VM: a stuck compute thread may otherwise keep stepping.
      try { vm.stopAll(); vm.stop(); } catch (e) {}
      vm = await boot();
    } else {
      writeOut();
    }
  }
  process.stdout.write(JSON.stringify(results, null, 2) + '\n');
  process.exit(0);
})().catch(e => { process.stderr.write(String(e && e.stack || e) + '\n'); process.exit(1); });
