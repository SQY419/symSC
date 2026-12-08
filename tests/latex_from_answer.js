// Re-typeset a stored CAS answer without running the CAS again.
//
//   node tests/latex_from_answer.js symSC.sb3 <answer.txt> [--write]
//   node tests/latex_from_answer.js symSC.sb3 <answer.txt> --check <tex.txt>
//
// <answer.txt> holds exactly what `cas_result` contained for the command
// (tests/fixtures/solve_abs.answer.txt is the solve({x^2+y^2=1,...}) result).
// The project must contain the "latex_from_result" hat in main.gs; it converts
// cas_result -> cas_tex without parsing/solving anything.
//
// --write  also stores the generated LaTeX next to the answer as <answer>.tex
// --check  compares against a stored .tex and exits 1 on a difference
const fs = require('fs');
const VM = require('scratch-vm');
console.log = () => {}; console.warn = () => {}; console.error = () => {};
const out = s => process.stdout.write(s + '\n');

const sb3 = process.argv[2];
const answerFile = process.argv[3];
const flag = process.argv[4] || '';
const expectFile = process.argv[5] || '';

const answer = fs.readFileSync(answerFile, 'utf8').replace(/\s+$/, '');
const vm = new VM();

(async () => {
  await vm.loadProject(fs.readFileSync(sb3));
  const rt = vm.runtime;
  vm.start(); clearInterval(rt._steppingInterval); rt._steppingInterval = null;
  rt._primitives.pen_stamp = () => {}; rt._primitives.pen_clear = () => {};
  const stage = rt.getTargetForStage();
  const main = rt.targets.find(t => t.getName() === 'main') || stage;
  const printer = rt.targets.find(t => t.getName() === 'printer');
  const fv = (t, n) => Object.values(t.variables).find(v => v.name === n);
  const g = n => fv(main, n) || fv(stage, n) || fv(printer, n);

  const uiDefault = fv(stage, 'ui_default');
  if (uiDefault) uiDefault.value = 0;
  vm.greenFlag();
  for (let i = 0; i < 200; i++) rt._step();
  const uiMode = fv(stage, 'ui_mode');
  if (uiMode && uiMode.value === 1) uiMode.value = 0;

  g('cas_result').value = answer;
  if (g('cas_tex')) g('cas_tex').value = '';

  rt.startHats('event_whenbroadcastreceived', { BROADCAST_OPTION: 'latex_from_result' });
  let tex = '';
  for (let i = 0; i < 20000; i++) {
    rt._step();
    tex = String(g('cas_tex').value || '');
    if (tex.length > 0 && i > 2) break;
  }
  if (!tex) {
    out('LATEX_EMPTY (is the latex_from_result hat in this build?)');
    process.exit(1);
  }
  if (flag === '--write') {
    const dest = answerFile.replace(/\.txt$/, '') + '.tex';
    fs.writeFileSync(dest, tex + '\n');
    out('wrote ' + dest + ' (' + tex.length + ' chars)');
    process.exit(0);
  }
  if (flag === '--check') {
    const want = fs.readFileSync(expectFile, 'utf8').replace(/\s+$/, '');
    if (want === tex) { out('LATEX_OK (' + tex.length + ' chars)'); process.exit(0); }
    out('LATEX_DIFF');
    out('  want: ' + want.slice(0, 400));
    out('  got : ' + tex.slice(0, 400));
    process.exit(1);
  }
  out(tex);
  process.exit(0);
})().catch(e => { out(String(e && e.stack || e)); process.exit(1); });
