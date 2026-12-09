// Small interface smoke test for hand-written UIs.  No CAS regression cases.
//   node tests/ui_api_smoke.js symSC.sb3
const fs = require('fs');
const VM = require('scratch-vm');
console.log = () => {}; console.warn = () => {}; console.error = () => {};
const out = s => process.stdout.write(s + '\n');
const fail = m => { out('UI_API_FAIL: ' + m); process.exit(1); };
const vm = new VM();
let stamps = 0;
function step(n) { for (let i = 0; i < n && i < n; i++) vm.runtime._step(); }

(async () => {
  await vm.loadProject(fs.readFileSync(process.argv[2]));
  const rt = vm.runtime;
  vm.start(); clearInterval(rt._steppingInterval); rt._steppingInterval = null;
  rt._primitives.pen_stamp = () => { stamps++; };
  rt._primitives.pen_clear = () => {};
  const stage = rt.getTargetForStage();
  const get = n => Object.values(stage.variables).find(v => v.name === n);
  const set = (n, v) => { const x = get(n); if (!x) fail('missing variable ' + n); x.value = v; };
  const start = n => rt.startHats('event_whenbroadcastreceived', { BROADCAST_OPTION: n });
  // Math-mode whitespace is layout-neutral for both reSTeX and LaTeX, so the
  // delimiters around control words may or may not be spaced in the output.
  const squash = s => String(s).replace(/\s+/g, '');

  vm.greenFlag(); step(200);

  // 1. linear input -> LaTeX
  set('ui_text', 'sqrt(2)');
  start('ui_format'); step(10);
  if (!String(get('ui_input_tex').value).includes('\\sqrt')) fail('ui_format did not produce LaTeX: ' + get('ui_input_tex').value);

  // Unclosed groups close innermost first: ([1 -> ([1]).
  set('ui_text', '([1');
  start('ui_format'); step(10);
  const balanced = String(get('ui_input_tex').value);
  if (!balanced.includes('])') || balanced.includes(')]')) {
    fail('ui_bal closed groups in the wrong order: ' + balanced);
  }

  // 2. submit -> result LaTeX is available in classic mode too
  set('ui_input', '1+1');
  set('ui_done', 0);
  start('compute');
  for (let i = 0; i < 5000 && get('ui_done').value !== 1; i++) rt._step();
  if (get('ui_done').value !== 1) fail('compute did not set ui_done');
  if (squash(get('ui_result_tex').value) !== '2') fail('wrong ui_result_tex: ' + get('ui_result_tex').value);

  // Complex result: the LaTeX path must print a+bi, not a+b\cdot i.
  set('ui_input', '(1+i)*(1-i)+2*i');
  set('ui_done', 0);
  start('compute');
  for (let i = 0; i < 5000 && get('ui_done').value !== 1; i++) rt._step();
  if (get('ui_done').value !== 1) fail('complex compute did not set ui_done');
  if (String(get('ui_result').value) !== '2 + 2*i') fail('wrong complex result: ' + get('ui_result').value);
  if (squash(get('ui_result_tex').value) !== '2+2\\complexi') fail('wrong complex LaTeX: ' + get('ui_result_tex').value);

  // 3. the rendering hook stamps a formula at the requested page position
  set('ui_req_tex', '\\frac{1}{3}');
  set('ui_req_x', 80); set('ui_req_y', 100);
  set('ui_req_size', 24); set('ui_req_style', 2);
  set('ui_req_maxw', 300); set('ui_req_maxh', 100);
  start('ui_erase_pen'); step(2);
  stamps = 0;
  start('ui_draw_formula'); step(20);
  if (stamps === 0) fail('ui_draw_formula produced no stamps');

  // 4. a control sequence after "^" is one script token: 2^\pi must put the
  //    whole pi in the exponent, not just the backslash.
  set('ui_req_tex', '2^\\pi');
  start('ui_erase_pen'); step(2);
  start('ui_draw_formula'); step(20);
  const printer = rt.targets.find(t => t.getName() === 'printer');
  const dbg = printer && Object.values(printer.variables).find(v => v.name === 'restex_debug');
  const rec = dbg ? dbg.value.slice() : [];
  let piSize = 0, baseSize = 0;
  for (let i = 0; i < rec.length; ) {
    if (rec[i] === 'G') {
      if (rec[i + 1] === 'pi') piSize = Number(rec[i + 6]);
      i += 8;
    } else if (rec[i] === 'T') {
      if (rec[i + 1] === 'pi') piSize = Number(rec[i + 4]);
      if (rec[i + 1] === '2') baseSize = Number(rec[i + 4]);
      i += 6;
    } else if (rec[i] === 'L') {
      i += 6;
    } else if (rec[i] === 'F') {
      i += 8;
    } else {
      i += 1;
    }
  }
  if (!(piSize > 0 && baseSize > piSize)) {
    fail('2^\\pi did not put pi in the exponent (base=' + baseSize + ' script=' + piSize + ')');
  }

  out('UI_API_SMOKE_OK stamps=' + stamps + ' input_tex=' + get('ui_input_tex').value + ' result_tex=' + get('ui_result_tex').value);
  process.exit(0);
})().catch(e => { out('UI_API_FAIL: ' + (e && e.stack || e)); process.exit(1); });
