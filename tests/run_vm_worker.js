// One regression worker: run a chunk of cases and write the result strings.
const fs = require('fs');
const VM = require('scratch-vm');
console.log = () => {};
console.warn = () => {};
console.error = () => {};

const sb3 = process.argv[2];
const chunkFile = process.argv[3];
const outFile = process.argv[4];
const jobs = JSON.parse(fs.readFileSync(chunkFile, 'utf8'));

function listIn(target, name) {
  return Object.values(target.variables).find(v => v.type === 'list' && v.name === name);
}

const vm = new VM();
vm.loadProject(fs.readFileSync(sb3)).then(async () => {
  // SGCC fast stepping: start once, then drive _step() manually instead of
  // waiting for the 60 Hz interval.
  vm.start();
  if (vm.runtime._steppingInterval) clearInterval(vm.runtime._steppingInterval);
  vm.runtime._steppingInterval = null;
  let target = vm.runtime.targets.find(t => t.getName() === 'tests');
  let deadline = Date.now() + 600000;
  while (!target && Date.now() < deadline) {
    await new Promise(r => setTimeout(r, 20));
    target = vm.runtime.targets.find(t => t.getName() === 'tests');
  }
  if (!target) throw new Error('no tests target');
  const cases = listIn(target, 'cases');
  const results = listIn(target, 'results');
  const finished = listIn(target, 'finished');
  cases.value = jobs.map(j => j.case);
  results.value = [];
  finished.value = [];
  vm.greenFlag();
  let steps = 0;
  const maxSteps = parseInt(process.env.MAX_STEPS || '2000000', 10);
  while (steps++ < maxSteps) {
    vm.runtime._step();
    const t = vm.runtime.targets.find(x => x.getName() === 'tests');
    if (!t) break;
    const f = listIn(t, 'finished');
    if (f && f.value.length > 0) break;
  }
  const t = vm.runtime.targets.find(x => x.getName() === 'tests');
  const f = t && listIn(t, 'finished');
  if (!f || f.value.length === 0) throw new Error('timeout after ' + steps + ' steps');
  const out = listIn(t, 'results').value.map(v => String(v));
  fs.writeFileSync(outFile, JSON.stringify({ jobs: jobs.map(j => j.index), results: out }));
  process.exit(0);
}).catch(e => {
  fs.writeFileSync(outFile, JSON.stringify({ error: String(e && e.stack || e), jobs: jobs.map(j => j.index), results: [] }));
  process.exit(1);
});
