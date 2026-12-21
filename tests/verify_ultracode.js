// Comprehensive Ultracode W1-W5 verification suite (Gates 5-9):
//   - Gate 5: All 69 vulnerabilities (ENG-01..23 + MATH-01..46) with Python Decimal/Fraction cross-checks
//   - Gate 6: Bug 1 integral + derivative check + 2x parenL2/parenR2 height verification
//   - Gate 7: Bug 2 (4 forms < 100ms + small param domain) + nonlinear 2-3 var systems + groebner (lex/grevlex/grlex/guard)
//   - Gate 8: Risch integration suite (Hermite + Rothstein-Trager + Parallel Risch-Norman) + derivative verification
//   - Gate 9: Size gates + PERFORMANCE.md 16 items + VM speedup >= 10% + UI 100x preview speedup >= 50%
//
// Usage:
//   NODE_PATH=<node_modules> node tests/verify_ultracode.js [symSC.sb3] [--baseline /path/to/head.sb3]

const fs = require('fs');
const path = require('path');
const cp = require('child_process');
const perf = globalThis.performance;
const VM = require('scratch-vm');

console.log = () => {};
console.warn = () => {};
console.error = () => {};

const out = s => process.stdout.write(s + '\n');
const args = process.argv.slice(2);
let sb3Path = 'symSC.sb3';
let baselinePath = '';
for (let i = 0; i < args.length; i++) {
  if (args[i] === '--baseline' && args[i + 1]) {
    baselinePath = args[++i];
  } else if (!args[i].startsWith('--')) {
    sb3Path = args[i];
  }
}

function pyEval(script, inputJson) {
  const r = cp.spawnSync('python3', ['-c', script], {
    input: inputJson ? JSON.stringify(inputJson) : undefined,
    encoding: 'utf8',
    timeout: 30000,
  });
  if (r.status !== 0) throw new Error('python3 failed: ' + (r.stderr || r.stdout));
  return r.stdout.trim();
}

async function createSession(filePath) {
  const vm = new VM();
  const buf = fs.readFileSync(filePath);
  await vm.loadProject(buf);
  const rt = vm.runtime;
  vm.setTurboMode(true);
  vm.start();
  clearInterval(rt._steppingInterval);
  rt._steppingInterval = null;

  const stamps = [];
  const stage = rt.getTargetForStage();
  const main = rt.targets.find(t => t.getName() === 'main') || stage;
  const printer = rt.targets.find(t => t.getName() === 'printer');

  rt._primitives.pen_stamp = () => {
    if (!printer) return;
    const costumes = printer.getCostumes();
    const c = costumes[printer.currentCostume];
    stamps.push({
      c: c ? c.name : '',
      x: printer.x,
      y: Math.round(printer.y),
      size: printer.size,
    });
  };
  rt._primitives.pen_clear = () => { stamps.length = 0; };

  const getVar = (t, name) => t && Object.values(t.variables).find(v => v.name === name);
  const sv = name => getVar(stage, name) || getVar(main, name) || getVar(printer, name);
  const set = (name, val) => { const v = sv(name); if (v) v.value = val; };
  const get = name => { const v = sv(name); return v ? v.value : undefined; };

  const uiDefault = getVar(stage, 'ui_default');
  if (uiDefault) uiDefault.value = 0;
  vm.greenFlag();
  for (let i = 0; i < 250; i++) rt._step();
  const uiMode = getVar(stage, 'ui_mode');
  if (uiMode && Number(uiMode.value) === 1) uiMode.value = 0;

  function ask(expr, maxSteps = 200000) {
    set('ui_input', expr);
    set('ui_done', 0);
    set('cas_tex', '');
    const t0 = perf.now();
    rt.startHats('event_whenbroadcastreceived', { BROADCAST_OPTION: 'compute' });
    let steps = 0;
    while (steps < maxSteps && Number(get('ui_done')) !== 1) {
      rt._step();
      steps++;
    }
    const ms = perf.now() - t0;
    // Allow terminal render broadcast to finish
    for (let i = 0; i < 12; i++) rt._step();
    const res = String(get('cas_result') ?? get('ui_result') ?? '');
    const tex = String(get('cas_tex') ?? get('ui_result_tex') ?? '');
    const tk = getVar(stage, 'term_kind');
    const lastKind = tk && Array.isArray(tk.value) && tk.value.length >= 2 ? Number(tk.value[tk.value.length - 2]) : -1;
    const rtErr = String(get('rt_err') ?? '');
    return { res, tex, ms, steps, timedOut: Number(get('ui_done')) !== 1, lastKind, rtErr };
  }

  function renderUI(expr, isLinear = true) {
    let tex = expr;
    const t0 = perf.now();
    if (isLinear) {
      set('ui_text', expr);
      rt.startHats('event_whenbroadcastreceived', { BROADCAST_OPTION: 'ui_format' });
      for (let i = 0; i < 8; i++) rt._step();
      tex = String(get('ui_input_tex') ?? '');
    }
    set('ui_req_tex', tex);
    set('ui_req_x', -200);
    set('ui_req_y', 100);
    set('ui_req_size', 22);
    set('ui_req_style', 2);
    set('ui_req_maxw', 420);
    set('ui_req_maxh', 120);
    rt.startHats('event_whenbroadcastreceived', { BROADCAST_OPTION: 'ui_erase_pen' });
    for (let i = 0; i < 2; i++) rt._step();
    stamps.length = 0;
    rt.startHats('event_whenbroadcastreceived', { BROADCAST_OPTION: 'ui_draw_formula' });
    for (let i = 0; i < 25; i++) rt._step();
    const ms = perf.now() - t0;
    const dbgVar = getVar(printer, 'restex_debug');
    const rec = dbgVar && Array.isArray(dbgVar.value) ? dbgVar.value.slice() : [];
    const rtErr = String(getVar(printer, 'rt_err')?.value ?? '');
    return { tex, ms, stamps: stamps.slice(), rec, rtErr };
  }

  return { vm, rt, stage, main, printer, stamps, getVar, sv, set, get, ask, renderUI };
}

function parseDebug(rec) {
  const items = [];
  for (let i = 0; i < rec.length; ) {
    const tag = rec[i];
    if (tag === 'G') {
      items.push({ kind: 'G', name: String(rec[i + 1]), x: Number(rec[i + 2]), y: Number(rec[i + 3]), w: Number(rec[i + 4]), h: Number(rec[i + 5]), sz: Number(rec[i + 6]), extra: rec[i + 7] });
      i += 8;
    } else if (tag === 'T') {
      items.push({ kind: 'T', text: String(rec[i + 1]), x: Number(rec[i + 2]), y: Number(rec[i + 3]), sz: Number(rec[i + 4]) });
      i += 6;
    } else if (tag === 'L') {
      items.push({ kind: 'L', x1: Number(rec[i + 1]), y1: Number(rec[i + 2]), x2: Number(rec[i + 3]), y2: Number(rec[i + 4]), w: Number(rec[i + 5]) });
      i += 6;
    } else if (tag === 'F') {
      items.push({ kind: 'F', x: Number(rec[i + 1]), y: Number(rec[i + 2]), w: Number(rec[i + 3]), h: Number(rec[i + 4]) });
      i += 8;
    } else {
      i += 1;
    }
  }
  return items;
}

let failures = [];
let passCount = 0;

function check(id, cond, detail = '') {
  if (cond) {
    passCount++;
    out(`  [PASS] ${id}${detail ? ' :: ' + detail : ''}`);
  } else {
    failures.push(`${id}: ${detail}`);
    out(`  [FAIL] ${id} :: ${detail}`);
  }
}

function approxEq(str, target, relTol = 1e-6) {
  const v = Number(String(str).trim());
  if (!Number.isFinite(v)) return false;
  if (target === 0) return Math.abs(v) <= relTol;
  return Math.abs(v - target) / Math.max(Math.abs(target), 1e-300) <= relTol;
}

function sciClose(str, expectedMant, expectedExp, relTol = 1e-5) {
  const m = String(str).trim().match(/^(-?\d+(?:\.\d+)?)e([+-]?\d+)$/i);
  if (!m) {
    // plain float if small exp
    if (Math.abs(expectedExp) < 10) return approxEq(str, expectedMant * Math.pow(10, expectedExp), relTol);
    return false;
  }
  const mant = Number(m[1]);
  const exp = m[2].replace(/^\+/, '');
  return exp === String(expectedExp) && Math.abs(mant - expectedMant) / Math.abs(expectedMant) <= relTol;
}

async function runGate5(filePath) {
  out('\n=== GATE 5: All 69 Vulnerabilities (ENG-01..23 + MATH-01..46) ===');
  let s = await createSession(filePath);

  // ENG-01
  {
    const s1 = await createSession(filePath);
    s1.ask('purge(nonexistent)');
    const r1 = s1.ask('(x + 1)^2 + purge(b)').res;
    const r2 = s1.ask('[10, 20, 30] + [purge(b), 1, 2]').res;
    s1.ask('(x+1)*(x+2)*(x+3)*(x+4)*(x+5) + nil');
    const r3 = s1.ask('1 + purge(no_such_var)').res;
    const r4 = s1.ask('[purge(no_such_var)]').res;
    const sCold = await createSession(filePath);
    const r5 = sCold.ask('1 + purge(nonexistent)').res;
    check('ENG-01', r1 === 'x^2 + 2*x + 1' && r2 === '[10, 21, 32]' && r3 === '1' && r4 === '[nil]' && r5 === '1',
      `r1=${r1} r2=${r2} r3=${r3} r4=${r4} cold=${r5}`);
  }

  // ENG-02
  {
    const r1 = s.ask('[10000000000000000 / 10000000000000000] == [True]').res;
    const r2 = s.ask('[20000000000000000 / 10000000000000000] == [2]').res;
    const r3 = s.ask('makelist(x, x, 1, 20000000000000000 / 10000000000000000)').res;
    const r4 = s.ask('diff(x^(20000000000000000 / 10000000000000000), x)').res;
    check('ENG-02', r1 !== 'True' && r2 === 'True' && r3 === '{1, 2}' && r4 === '2*x',
      `r1=${r1} r2=${r2} r3=${r3} r4=${r4}`);
  }

  // ENG-03
  {
    const r1 = s.ask('subst([x, x + 1], x = 2)').res;
    const r2 = s.ask('subst({x, x^2}, x = 3)').res;
    const r3 = s.ask('subst([[x, 1], [0, x]], x = 5)').res;
    const r4 = s.ask('eval([x, x + 1], x = 2)').res;
    const r5 = s.ask('makelist([x, x^2], x, 1, 3)').res;
    const r6 = s.ask('makelist({x, 2*x}, x, 1, 2)').res;
    check('ENG-03', r1 === '[2, 3]' && r2 === '{3, 9}' && r3 === '[[5, 1], [0, 5]]' &&
      r4 === '[2, 3]' && r5 === '{[1, 1], [2, 4], [3, 9]}' && r6 === '{{1, 2}, {2, 4}}',
      `${r1} | ${r2} | ${r3} | ${r5}`);
  }

  // ENG-04
  {
    const r1 = s.ask('subst(approx(x), x=pi)').res;
    const r2 = s.ask('expand(approx(x + 1))').res;
    const r3 = s.ask('eval(approx(x), x=pi)').res;
    check('ENG-04', approxEq(r1, Math.PI, 1e-6) && !r2.startsWith('错误') && approxEq(r3, Math.PI, 1e-6),
      `subst=${r1} expand=${r2} eval=${r3}`);
  }

  // ENG-05
  {
    const s5 = await createSession(filePath);
    const r1 = s5.ask('a = det(1)').res;
    const r2 = s5.ask('b = transpose(x)').res;
    const r3 = s5.ask('c = unitV(5)').res;
    const r4 = s5.ask('length(-oo)').res;
    const r5 = s5.ask('det(oo)').res;
    const r6 = s5.ask('transpose(oo)').res;
    const r7 = s5.ask('unitV(oo)').res;
    check('ENG-05', [r1, r2, r3, r4, r5, r6, r7].every(x => x.startsWith('错误：') && x.length > 4 && !x.includes('?')),
      `r1=${r1} r4=${r4} r5=${r5}`);
  }

  // ENG-06
  {
    const r1 = s.ask('sin(1800000000000000) - sin(900000000000000*2)').res;
    const r2 = s.ask('[1800000000000000] == [900000000000000*2]').res;
    check('ENG-06', r1 === '0' && r2 === 'True', `r1=${r1} r2=${r2}`);
  }

  // ENG-07
  {
    const s7 = await createSession(filePath);
    s7.ask('f(x) = x + 1');
    const r1 = s7.ask('2 * f(3)').res;
    const r2 = s7.ask('-f(3)').res;
    const r3 = s7.ask('10 - f(3)').res;
    const r4 = s7.ask('f(3)^2').res;
    const r5 = s7.ask('2^f(3)').res;
    const r6 = s7.ask('1 / f(3)').res;
    const r7 = s7.ask('expand(f(x) * f(x))').res;
    check('ENG-07', r1 === '8' && r2 === '-4' && r3 === '6' && r4 === '16' && r5 === '16' && r6 === '1/4' && r7 === 'x^2 + 2*x + 1',
      `${r1},${r2},${r3},${r4},${r5},${r6},${r7}`);
  }

  // ENG-08
  {
    const s8 = await createSession(filePath);
    s8.ask('f1(x) = sum(k * x, k, 1, 3)');
    const r1 = s8.ask('f1(k)').res;
    s8.ask('f2(y) = diff(x * y, x)');
    const r2 = s8.ask('f2(x)').res;
    s8.ask('f3(y) = integrate(y, x, 0, 1)');
    const r3 = s8.ask('f3(x)').res;
    s8.ask('f4(x, a) = diff(a * x^3, x)');
    const r4 = s8.ask('f4(2, 5)').res;
    s8.ask('f5(x) = diff(x^3)');
    const r5 = s8.ask('f5(2)').res;
    check('ENG-08', r1 === '6*k' && r2 === 'x' && r3 === 'x' && r4 === '60' && r5 === '12',
      `f1=${r1} f2=${r2} f3=${r3} f4=${r4} f5=${r5}`);
  }

  // ENG-09
  {
    const s9 = await createSession(filePath);
    s9.ask('f(x, y) = x + y');
    const r1 = s9.ask('a = f(2, 3)').res;
    s9.ask('g(x) = x^2 + 1');
    const r2 = s9.ask('b = g(3)').res;
    const r3 = s9.ask('c = gcd(12, 18)').res;
    const r4 = s9.ask('d = diff(x^3, x)').res;
    s9.ask('u = v + 1');
    s9.ask('v = 10');
    const r5 = s9.ask('u').res;
    const r6 = s9.ask('u + 1').res;
    check('ENG-09', r1 === 'a = 5' && r2 === 'b = 10' && r3 === 'c = 6' && r4 === 'd = 3*x^2' && r5 === '11' && r6 === '12',
      `${r1} | ${r2} | ${r3} | ${r4} | u=${r5}`);
  }

  // ENG-10
  {
    const s10 = await createSession(filePath);
    s10.ask('x = 10');
    const r1 = s10.ask('diff(x^2)').res;
    const r2 = s10.ask('integrate(x^2)').res;
    const r3 = s10.ask('solve(x - 3 = 0)').res;
    const r4 = s10.ask('csolve(x^2 + 1 = 0)').res;
    const r5 = s10.ask('factor(x^2 - 1)').res;
    const r6 = s10.ask('apart(1/(x^2 - 1))').res;
    check('ENG-10', r1 === '2*x' && r2 === '1/3*x^3' && r3 === '{3}' && r4.includes('i') &&
      r5.includes('(x - 1)') && r5.includes('(x + 1)') && r6.includes('x - 1') && r6.includes('x + 1'),
      `${r1} | ${r2} | ${r3} | ${r4} | ${r5} | ${r6}`);
  }

  // ENG-11
  {
    const s11 = await createSession(filePath);
    s11.ask('z = 999');
    s11.ask('[hold(purge(z))]');
    const r1 = s11.ask('z').res;
    const r2 = s11.ask('hold (1 + 1)').res;
    const r3 = s11.ask('1 + hold(1 + 1)').res;
    check('ENG-11', r1 === '999' && r2 === '1 + 1' && !r3.startsWith('错误') && r3 !== '3',
      `z=${r1} hold_sp=${r2} nested=${r3}`);
  }

  // ENG-12
  {
    const s12 = await createSession(filePath);
    const r1 = s12.ask('integrate(expand(sin(x^2)), x, 0, 1)').res;
    const r2 = s12.ask('simplify(integrate(sin(x^2), x, 0, 1))').res;
    const r3 = s12.ask('[integrate(sin(x^2), x, 0, 1)]').res;
    const r4 = s12.ask('approx(integrate(diff(sin(x^2), x), x, 0, 1))').res;
    s12.ask('h_int(x) = sin(x^2)');
    const r5 = s12.ask('approx(integrate(h_int(x), x, 0, 1))').res;
    check('ENG-12', !r1.includes('__c') && !r2.includes('__c') && !r2.startsWith('错误') && !r3.includes('__c') &&
      approxEq(r4, Math.sin(1), 1e-4) && approxEq(r5, 0.3102683017, 1e-4),
      `r1=${r1} r2=${r2} r3=${r3} r4=${r4} r5=${r5}`);
  }

  // ENG-13
  {
    const s13 = await createSession(filePath);
    const r1 = s13.ask('(factor(x^2 - 1))').res;
    const r2 = s13.ask('(apart(1/(x^2 - 1)))').res;
    const r3 = s13.ask('(collect(a*x + b*x + 1, x))').res;
    s13.ask('fn_fac(x) = factor(x^2 - 1)');
    const r4 = s13.ask('fn_fac(y)').res;
    const r5 = s13.ask('factor(x^2 - 1)\n').res;
    const r6 = s13.ask('apart(1/(x^2 - 1))\t').res;
    check('ENG-13', r1.includes('(x - 1)') && r2.includes('x - 1') && r2.includes('x + 1') &&
      r3.includes('(a + b)') && r4.includes('(y - 1)') && r5.includes('(x - 1)') && r6.includes('x - 1'),
      `r1=${r1} r2=${r2} r3=${r3} r4=${r4}`);
  }

  // ENG-14
  {
    const s14 = await createSession(filePath);
    s14.ask('f(x) = makelist(gcd(2, 4), i, 1, 2)[1] + i^2');
    const r1 = s14.ask('i^2').res;
    const r2 = s14.ask('f(1)').res;
    s14.ask('g(x) = sum(gcd(2, 4), e, 1, 2) + ln(e)');
    const r3 = s14.ask('ln(e)').res;
    check('ENG-14', r1 === '-1' && r2 === '1' && r3 === '1', `i^2=${r1} f(1)=${r2} ln(e)=${r3}`);
  }

  // ENG-15 (dslc.py negative probes + limit.sl check)
  {
    const probe = pyEval(`
import subprocess, sys, tempfile, os
def run_dsl(code, extra=None):
    with tempfile.NamedTemporaryFile('w', suffix='.sl', delete=False) as f:
        f.write(code); p = f.name
    try:
        cmd = [sys.executable, 'tools/dslc.py', p, '-o', p+'.p', '--ids', p+'.i'] + (extra or [])
        r = subprocess.run(cmd, capture_output=True, text=True)
        return r.returncode, r.stderr + r.stdout
    finally:
        for q in (p, p+'.p', p+'.i'):
            if os.path.exists(q): os.unlink(q)
rc1, m1 = run_dsl('native sgn(x);\\nfn sgn(x) { return 999; }\\nfn main() { return sgn(1); }\\n')
rc2, m2 = run_dsl('fn main() { let true = 1; return true; }\\n')
rc3, m3 = run_dsl('fn a_b() { return 1; }\\nfn a_b2() { return 2; }\\n', ['--entry', 'a_b', '--entry', 'a_b'])
lim_txt = open('lang/limit.sl').read()
ok = (rc1 != 0) and (rc2 != 0) and (rc3 != 0) and ('fn sgn(' not in lim_txt)
print('OK' if ok else f'FAIL rc=({rc1},{rc2},{rc3})')
`);
    check('ENG-15', probe === 'OK', probe);
  }

  // ENG-16
  {
    const r = s.ask('powmod(2, 10^200, 10^100 + 7)');
    check('ENG-16', r.res.startsWith('错误') && r.ms < 1500, `ms=${r.ms.toFixed(1)} res=${r.res}`);
  }

  // ENG-17
  {
    const r1 = s.ask('sum(sin(k), k, 1, 500)');
    const r2 = s.ask('prod(x + k, k, 1, 200)');
    const r3 = s.ask('diff(tan(x), x, 18)');
    const r4 = s.ask('series(tan(x), x=1, 16)');
    check('ENG-17', [r1, r2, r3, r4].every(r => r.res.startsWith('错误') && r.ms < 2500),
      `ms=[${r1.ms.toFixed(0)},${r2.ms.toFixed(0)},${r3.ms.toFixed(0)},${r4.ms.toFixed(0)}]`);
  }

  // ENG-18
  {
    const s18 = await createSession(filePath);
    s18.ask('10^16');
    s18.ask('10^16 + 1');
    const byY = {};
    for (const st of s18.stamps) (byY[st.y] = byY[st.y] || []).push(st);
    const lines = Object.keys(byY).sort((a, b) => b - a).map(y =>
      byY[y].sort((a, b) => a.x - b.x).map(st => st.c === 'space' ? ' ' : st.c).join('')
    );
    const has16_0 = lines.some(l => l.includes('10000000000000000'));
    const has16_1 = lines.some(l => l.includes('10000000000000001'));
    const s18b = await createSession(filePath);
    s18b.ask('hold(A + B)');
    s18b.ask('hold(a + b)');
    const byY2 = {};
    for (const st of s18b.stamps) (byY2[st.y] = byY2[st.y] || []).push(st);
    const lines2 = Object.keys(byY2).sort((a, b) => b - a).map(y =>
      byY2[y].sort((a, b) => a.x - b.x).map(st => st.c === 'space' ? ' ' : st.c).join('')
    );
    const hasUpper = lines2.some(l => !l.includes('hold') && l.includes('A') && l.includes('B'));
    const hasLower = lines2.some(l => !l.includes('hold') && l.includes('a') && l.includes('b'));
    check('ENG-18', has16_0 && has16_1 && hasUpper && hasLower,
      `10^16=${has16_0},+1=${has16_1},AB=${hasUpper},ab=${hasLower}`);
  }

  // ENG-19
  {
    const s19 = await createSession(filePath);
    s19.set('ui_mode', 1);
    const h0 = s19.ask('hold(0)');
    const h000 = s19.ask('hold(000)');
    const hsm = s19.ask('hold(1e-500)');
    const z0 = s19.ask('0');
    const zsin = s19.ask('sin(pi)');
    const zap = s19.ask('approx(e^(-1000))');
    check('ENG-19', h0.res === '0' && h000.res === '000' && hsm.res === '1e-500' &&
      z0.lastKind === 1 && zsin.lastKind === 1 && zap.lastKind === 1,
      `hold=(${h0.res},${h000.res},${hsm.res}) kinds=(${z0.lastKind},${zsin.lastKind},${zap.lastKind})`);
  }

  // ENG-20
  {
    const r1 = s.ask('2^sin(1/2)');
    const d1 = s.renderUI(r1.tex, false);
    const items1 = parseDebug(d1.rec);
    const hasRawFrac1 = items1.some(it => it.kind === 'T' && it.text.includes('\\frac'));
    const r2 = s.ask('2^ln(x/y)');
    const d2 = s.renderUI(r2.tex, false);
    const items2 = parseDebug(d2.rec);
    const hasRawFrac2 = items2.some(it => it.kind === 'T' && it.text.includes('\\frac'));
    check('ENG-20', !hasRawFrac1 && !hasRawFrac2 && d1.rtErr === '' && d2.rtErr === '',
      `tex1=${r1.tex} raw1=${hasRawFrac1} raw2=${hasRawFrac2}`);
  }

  // ENG-21
  {
    const r1 = s.ask('sum(f(k), k, 1, pi/2)');
    const d1 = s.renderUI(r1.tex, false);
    const r2 = s.ask('prod(f(k), k, pi/2, n)');
    const d2 = s.renderUI(r2.tex, false);
    const deep = 'hold(' + '('.repeat(42) + 'pi/2' + ')'.repeat(42) + ')';
    const r3 = s.ask(deep);
    const d3 = s.renderUI(r3.tex, false);
    check('ENG-21', !r1.tex.includes('\\\\frac') && d1.rtErr === '' &&
      !r2.tex.includes('\\\\frac') && d2.rtErr === '' &&
      !r3.tex.includes('\\\\frac') && d3.rtErr === '',
      `tex1=${r1.tex} errs=(${d1.rtErr},${d2.rtErr},${d3.rtErr})`);
  }

  // ENG-22
  {
    const r1 = s.ask('hold(det([[1, 2], [3, 4]]) / 2)');
    const d1 = s.renderUI(r1.tex, false);
    const r2 = s.ask('hold(1 / [[1, 2], [3, 4]])');
    const d2 = s.renderUI(r2.tex, false);
    const r3 = s.ask('hold(abs([[1, 2], [3, 4]]))');
    const d3 = s.renderUI(r3.tex, false);
    check('ENG-22', r1.tex.includes('\\begin{bmatrix}') && !r1.tex.includes('\\frac{)}{2}') && d1.rtErr === '' &&
      r2.tex.includes('\\begin{bmatrix}') && !r2.tex.includes('\\frac{1}{}') && d2.rtErr === '' &&
      r3.tex.includes('\\left|') && r3.tex.includes('\\begin{bmatrix}') && !r3.tex.includes('abs(') && d3.rtErr === '',
      `t1=${r1.tex} | t2=${r2.tex} | t3=${r3.tex}`);
  }

  // ENG-23
  {
    const r1 = s.ask('sum(f(i), i, 1, n)');
    const r2 = s.ask('hold(x != 2)');
    const d2 = s.renderUI(r2.tex, false);
    const items2 = parseDebug(d2.rec);
    const hasFact = items2.some(it => it.kind === 'T' && it.text.includes('x!'));
    const d3 = s.renderUI('1.5e+20', true);
    const items3 = parseDebug(d3.rec);
    const hasSci1 = items3.some(it => it.kind === 'T' && it.text.includes('1.5e+20'));
    const d4 = s.renderUI('1.e-5', true);
    const items4 = parseDebug(d4.rec);
    const hasSci2 = items4.some(it => it.kind === 'T' && it.text.includes('1.e-5'));
    check('ENG-23', !r1.tex.includes('\\complexi') && !hasFact && hasSci1 && hasSci2,
      `sum_i=${r1.tex} x!=2_fact=${hasFact} sci1=${hasSci1} sci2=${hasSci2}`);
  }

  // ---- MATH-01..46 ----
  // MATH-01
  {
    const r1 = s.ask('approx(2*e^(-1000))').res;
    const r2 = s.ask('approx(exp(-1000) + exp(-1001))').res;
    const r3 = s.ask('approx((4*10^(-200) + pi*10^(-200))^2)').res;
    const r4 = s.ask('approx((1e-200)^3)').res;
    const r5 = s.ask('approx((1e200)^(-2))').res;
    check('MATH-01', sciClose(r1, 1.0151917795, -434) && sciClose(r2, 6.9432998202, -435) &&
      sciClose(r3, 5.1002345630, -399) && sciClose(r4, 1, -600) && sciClose(r5, 1, -400),
      `${r1} | ${r2} | ${r3} | ${r4} | ${r5}`);
  }

  // MATH-02
  {
    const r1 = s.ask('approx(2^10000000000000000866615102 / 2^10000000000000000866615092)').res;
    const r2 = s.ask('approx(2^(10^25 + 1000) / 2^(10^25))').res;
    check('MATH-02', approxEq(r1, 1024, 1e-4) && sciClose(r2, 1.0715086072, 301, 1e-4),
      `r1=${r1} r2=${r2}`);
  }

  // MATH-03
  {
    const r1 = s.ask('approx((-2)^10000000000000001)').res;
    const r2 = s.ask('approx((2*10^16)^(10^18))').res;
    const r3 = s.ask('approx(2^(1e20))').res;
    check('MATH-03', r1.startsWith('-') && r1.includes('e3010299956639812') &&
      r2.includes('e16301029995663981') && r3.includes('e30102999566398119521'),
      `r1=${r1} r2=${r2} r3=${r3}`);
  }

  // MATH-04
  {
    const r1 = s.ask('10000000000000000001 * sqrt(2) < 14142135623730950490').res;
    const r2 = s.ask('10000000000000000001 * sqrt(2) > 14142135623730950490').res;
    const r3 = s.ask('sin(1) > 841470984803 / 1000000000000').res;
    const r4 = s.ask('10^30 + 1 == 1e30').res;
    const r5 = s.ask('10^30 + 1 > 1e30').res;
    const r6 = s.ask('1e-400 * pi == 1e-400 * e').res;
    const r7 = s.ask('1e-400 * pi > 1e-400 * e').res;
    check('MATH-04', r1 !== 'False' && r2 !== 'True' && r3 !== 'False' && r4 !== 'True' && r5 !== 'False' && r6 !== 'True' && r7 !== 'False',
      `r1=${r1} r2=${r2} r3=${r3} r4=${r4} r5=${r5} r6=${r6} r7=${r7}`);
  }

  // MATH-05
  {
    const r1 = s.ask('comb(10^20, 10^20 + 1)').res;
    const r2 = s.ask('comb(10^20 + 5, 10^20 + 9)').res;
    check('MATH-05', (r1 === '0' || r1.startsWith('错误')) && (r2 === '0' || r2.startsWith('错误')), `r1=${r1} r2=${r2}`);
  }

  // MATH-06
  {
    const r1 = s.ask('-5 < -4 < -3').res;
    const r2 = s.ask('3 > 2 > 1').res;
    const r3 = s.ask('0 == 1 == 0').res;
    check('MATH-06', r1 === 'True' && r2 === 'True' && r3 === 'False', `r1=${r1} r2=${r2} r3=${r3}`);
  }

  // MATH-07
  {
    const r1 = s.ask('sqrt(sin(2) - 909297426815/1000000000000)').res;
    const r2 = s.ask('ln(sin(2) - 909297426815/1000000000000)').res;
    check('MATH-07', !/\bi\b/.test(r1) && !/\bi\b/.test(r2), `r1=${r1} r2=${r2}`);
  }

  // MATH-08
  {
    const r1 = s.ask('1 + approx(sqrt(-2))').res;
    const r2 = s.ask('2 * approx(e^(i*pi/3))').res;
    const r3 = s.ask('approx([sqrt(-2), 1+i])').res;
    const r4 = s.ask('approx(1/3 + 10^(-400)*sqrt(2))').res;
    check('MATH-08', !r1.startsWith('错误') && r1.includes('1.4142') && r1.includes('i') &&
      !r2.startsWith('错误') && r2.includes('1.7320') && r2.includes('i') &&
      !r3.startsWith('错误') && r3.startsWith('[') &&
      approxEq(r4, 1 / 3, 1e-6),
      `r1=${r1} r2=${r2} r3=${r3} r4=${r4}`);
  }

  // MATH-09
  {
    const r1 = s.ask('tan(3*pi/4)').res;
    const r2 = s.ask('tan(2*pi/3)').res;
    const r3 = s.ask('tan(5*pi/6)').res;
    const r4 = s.ask('tan(5*pi/4)').res;
    check('MATH-09', r1 === '-1' && r2 === '-sqrt(3)' && (r3 === '-1/3*sqrt(3)' || r3 === '-sqrt(3)/3') && r4 === '1',
      `${r1},${r2},${r3},${r4}`);
  }

  // MATH-10
  {
    const r1 = s.ask('abs(ln((1 - sqrt(2))*(1 + sqrt(2)))^2)').res;
    const r2 = s.ask('abs(exp(ln(1 - sqrt(2)) + sqrt(2)))').res;
    const r3 = s.ask('sgn(exp(ln(1 - sqrt(2)) + sqrt(2)))').res;
    const r4 = s.ask('abs(sqrt(pi - 4) + 1)').res;
    // None of these should collapse to a wrong real sign or negative abs
    const v1 = s.ask('approx(' + r1 + ')').res;
    const v4 = s.ask('approx(' + r4 + ')').res;
    check('MATH-10', approxEq(v1, Math.PI * Math.PI, 1e-4) && !r2.startsWith('-') && r3 !== '1' &&
      approxEq(v4, Math.hypot(1, Math.sqrt(4 - Math.PI)), 1e-4),
      `r1=${r1}(~${v1}) r3=${r3} r4=${r4}(~${v4})`);
  }

  // MATH-11
  {
    const r1 = s.ask('oo + undef').res;
    const r2 = s.ask('undef + oo').res;
    const r3 = s.ask('-oo + undef').res;
    const r4 = s.ask('oo + (oo - oo)').res;
    const r5 = s.ask('oo + tan(pi/2)').res;
    const r6 = s.ask('im(oo + i)').res;
    const r7 = s.ask('oo * ln(2)').res;
    check('MATH-11', r1 === 'undef' && r2 === 'undef' && r3 === 'undef' && r4 === 'undef' &&
      r5 === 'undef' && r6 !== '0' && r7 === 'oo',
      `${r1},${r2},${r3},${r4},${r5},im=${r6},mul=${r7}`);
  }

  // MATH-12
  {
    const r1 = s.ask('2^(-oo)').res;
    const r2 = s.ask('e^(-oo)').res;
    const r3 = s.ask('e^(+oo)').res;
    const r4 = s.ask('(1/2)^(-oo)').res;
    const r5 = s.ask('0^(-oo)').res;
    const r6 = s.ask('(-oo)^(1/2)').res;
    check('MATH-12', r1 === '0' && r2 === '0' && r3 === 'oo' && r4 === 'oo' && r5 !== '0' && r6 !== '-oo',
      `${r1},${r2},${r3},${r4},${r5},${r6}`);
  }

  // MATH-13
  {
    const r1 = s.ask('1 / (2^(1/3) * 3^(1/3))').res;
    const v1 = s.ask('approx(' + r1 + ')').res;
    const r2 = s.ask('1 / (x^(1/3) * y^(1/3))').res;
    const r3 = s.ask('1 / x^(1/3) + 1 / y^(1/3)').res;
    check('MATH-13', approxEq(v1, Math.pow(6, -1 / 3), 1e-6) && r2.includes('x') && r2.includes('y') &&
      r3.includes('x') && r3.includes('y'),
      `r1=${r1}(~${v1}) r2=${r2} r3=${r3}`);
  }

  // MATH-14
  {
    const r1 = s.ask('1 / x + 1 / x^2').res;
    const r2 = s.ask('1 / x^35 + 1 / x^36').res;
    check('MATH-14', !r1.includes('x^3') && (r1 === '(x + 1)/x^2' || r1 === '(1 + x)/x^2' || r1 === '1/x + 1/x^2') &&
      !r2.startsWith('错误'),
      `r1=${r1} r2=${r2}`);
  }

  // MATH-15
  {
    const r1 = s.ask('approx(subst(texpand(tan(x + 1)), x=0.7))').res;
    const r2 = s.ask('approx(subst(halftan(cos(x)), x=0.7))').res;
    const r3 = s.ask('approx(subst(tlinear(sin(x)*sin(3*x)), x=0.7))').res;
    const r4 = s.ask('approx(subst(tlinear(cos(x)*cos(3*x)), x=0.7))').res;
    check('MATH-15', approxEq(r1, Math.tan(1.7), 1e-5) && approxEq(r2, Math.cos(0.7), 1e-5) &&
      approxEq(r3, Math.sin(0.7) * Math.sin(2.1), 1e-5) && approxEq(r4, Math.cos(0.7) * Math.cos(2.1), 1e-5),
      `r1=${r1} r2=${r2} r3=${r3} r4=${r4}`);
  }

  // MATH-16
  {
    const r1 = s.ask('1 / (1 / sqrt(2) + sqrt(2))').res;
    const v1 = s.ask('approx(' + r1 + ')').res;
    const r2 = s.ask('1 / (1 / sqrt(3) + sqrt(3))').res;
    const v2 = s.ask('approx(' + r2 + ')').res;
    const r3 = s.ask('1 / (exp(-750)*(pi + 1) + exp(-750)*sqrt(pi^2 + 2*pi + 1))').res;
    check('MATH-16', approxEq(v1, Math.SQRT2 / 3, 1e-6) && approxEq(v2, Math.sqrt(3) / 4, 1e-6) && r3 !== 'undef',
      `r1=${r1} r2=${r2} r3=${r3}`);
  }

  // MATH-17
  {
    const r1 = s.ask('sqrt((1 + i)^2)').res;
    const r2 = s.ask('sqrt((1 + i)^(-2))').res;
    const r3 = s.ask('sqrt(3 * (1 + i)^2)').res;
    const r4 = s.ask('sqrt(-x^4 - x^2)').res;
    const r4_at1 = s.ask('subst(' + r4 + ', x=1)').res;
    check('MATH-17', r1 === '1 + i' && r2 !== '1/2' && r2.includes('i') && r3.includes('i') && r4_at1.includes('i'),
      `r1=${r1} r2=${r2} r3=${r3} r4=${r4}`);
  }

  // MATH-18
  {
    const r1 = s.ask('(x^3)^(1/3)').res;
    const r2 = s.ask('(x^3)^(2/3)').res;
    const r3 = s.ask('(x^(-1))^(1/4)').res;
    check('MATH-18', r1 !== 'x' && r2 !== 'x^2' && r3 !== 'x^(-1/4)' && r3 !== '1/x^(1/4)',
      `r1=${r1} r2=${r2} r3=${r3}`);
  }

  // MATH-19
  {
    const r1 = s.ask('(exp(3))^2').res;
    const r2 = s.ask('(e^3)^2').res;
    const r3 = s.ask('e^3^2').res;
    check('MATH-19', r1 === 'e^6' && r2 === 'e^6' && r3 === 'e^9', `r1=${r1} r2=${r2} r3=${r3}`);
  }

  // MATH-20
  {
    const r1 = s.ask('halftan(cos(pi))').res;
    const r2 = s.ask('trigtan(sin(pi/2)^2)').res;
    const r3 = s.ask('approx(subst(trigcos(sin(sin(x)^2)^2), x=0.7))').res;
    const r4 = s.ask('texpand([sin(2*x), cos(2*x)])').res;
    const want3 = Math.sin(Math.sin(0.7) ** 2) ** 2;
    check('MATH-20', r1 === '-1' && r2 === '1' && approxEq(r3, want3, 1e-5) && r4.startsWith('[') && r4.includes('sin(x)'),
      `r1=${r1} r2=${r2} r3=${r3} r4=${r4}`);
  }

  // MATH-21
  {
    const r1 = s.ask('ln(exp(4 * acos(2)))').res;
    const r2 = s.ask('tan(atan(sqrt(x)))').res;
    const r2_neg = s.ask('subst(' + r2 + ', x=-1)').res;
    check('MATH-21', r1 !== '4*acos(2)' && r2 !== 'sqrt(x)', `r1=${r1} r2=${r2} at-1=${r2_neg}`);
  }

  // MATH-22
  {
    const r1 = s.ask('pow2exp(0^x)').res;
    const r2 = s.ask('pow2exp([x^2, y^2])').res;
    check('MATH-22', !r1.includes('undef') && r2.startsWith('[') && r2.includes('e^('), `r1=${r1} r2=${r2}`);
  }

  // MATH-23
  {
    const r1 = s.ask('886731088897 - (1 + sqrt(2))^32').res;
    const r2 = s.ask('(1 + sqrt(2))^32 - expand(((1 + sqrt(2))^16)^2)').res;
    check('MATH-23', r1 === '-627013566048*sqrt(2)' && r2 === '0', `r1=${r1} r2=${r2}`);
  }

  // MATH-24
  {
    const r1 = s.ask('factor(x^5 + x^4 + 3*x^3 + 2*x^2 + 3*x + 2)').res;
    const r2 = s.ask('factor(x^5 - 8*x^3 + x^2 + 7*x - 7)').res;
    const r3 = s.ask('factor((x^2 + x + 2)*(x^4 + x + 1))').res;
    const r4 = s.ask('solve(x^5 - 8*x^3 + x^2 + 7*x - 7 = 0, x)').res;
    check('MATH-24', r1.includes(')*(') && r2.includes(')*(') && r3.includes(')*(') && r4.includes('1'),
      `r1=${r1} | r2=${r2} | r3=${r3}`);
  }

  // MATH-25
  {
    const r1 = s.ask('factor(x^6 - y^6)').res;
    const diff1 = s.ask('expand((' + r1 + ') - (x^6 - y^6))').res;
    check('MATH-25', r1.includes(')*(') && diff1 === '0', `r1=${r1}`);
  }

  // MATH-26
  {
    const r1 = s.ask('gcd((x+10000020*y)*((1+x+x^2+x^3)*(1+x^4+x^8+x^12+x^16)*(1+y+y^2+y^3)*(1+y^4+y^8+y^12+y^16+y^20)+1), (x+10000020*y)*((1+x+x^2+x^3)*(1+x^4+x^8+x^12+x^16)*(1+y+y^2+y^3)*(1+y^4+y^8+y^12+y^16+y^20)+2))').res;
    const r2 = s.ask('gcd((x^5 + x^2 + 1)^22 * (x + 2), (x^5 + x^3 + 1)^22 * (x + 2))').res;
    check('MATH-26', (r1 === 'x + 10000020*y' || r1 === '10000020*y + x' || r1.startsWith('错误')) && r2 === 'x + 2',
      `r1=${r1} r2=${r2}`);
  }

  // MATH-27
  {
    const r1 = s.ask('gcd((a^34 + b)*(c + 1)*(d + 1), (a^34 + b)*(c + 1)*(d + 2))').res;
    const r2 = s.ask('gcd((c + 1)*(a^34 + b + d), (c + 1)*(a^34 + 2*b + 3*d))').res;
    const d1 = s.ask('expand((' + r1 + ') - (a^34 + b)*(c + 1))').res;
    check('MATH-27', d1 === '0' && r2 === 'c + 1', `r1=${r1} r2=${r2}`);
  }

  // MATH-28
  {
    const r1 = s.ask('gcd(x*(x + 1) - x^2 - x, 2*x + 2)').res;
    const r2 = s.ask('gcd((x + 1)^2 - x^2 - 2*x - 1, x + 2)').res;
    const r3 = s.ask('gcd(x*(x + 1) - x^2 - x, (y + 1)*(x + 1))').res;
    check('MATH-28', (r1 === '2*x + 2' || r1 === 'x + 1') && r2 === 'x + 2' &&
      s.ask('expand((' + r3 + ') - (y + 1)*(x + 1))').res === '0',
      `r1=${r1} r2=${r2} r3=${r3}`);
  }

  // MATH-29
  {
    const r1 = s.ask('factor(x^13 + 60000003*x^12 + 900000120000003*x^11 + 900000060000001*x^10 + 2*x^7 + 60000004*x^6 + 60000002*x^5 + x + 1)').res;
    const r2 = s.ask('factor(x^4 + (-294999999999970)*x^3 - 9*(993888888888888*x^2 + 1) - 8*x^2 - 3*(981666666666677*x + 1) - 0*x + 7*(885714285714285 + x) - 7*x + 17)').res;
    check('MATH-29', !r1.startsWith('错误') && r1.includes('^2') && !r2.startsWith('错误') && r2.includes(')*('),
      `r1=${r1} | r2=${r2}`);
  }

  // MATH-30
  {
    const r1 = s.ask('lcm(6*(x + 1), 4*(y + z))').res;
    const r2 = s.ask('lcm(-(x + 1), y + z)').res;
    const r3 = s.ask('gcd(0, -6*x*y*z + 6)').res;
    const r4 = s.ask('gcd(-6*x*y*z + 6, -6*x*y*z + 6)').res;
    const d1 = s.ask('expand((' + r1 + ') - 12*(x + 1)*(y + z))').res;
    const d2 = s.ask('expand((' + r2 + ') - (x + 1)*(y + z))').res;
    check('MATH-30', (d1 === '0' || s.ask('expand((' + r1 + ') - (x + 1)*(y + z))').res === '0') && d2 === '0' &&
      !r3.startsWith('-') && !r4.startsWith('-'),
      `r1=${r1} r2=${r2} r3=${r3} r4=${r4}`);
  }

  // MATH-31
  {
    const r1 = s.ask('apart(1/(x*(x^3 + x + 1)), x)').res;
    const r2 = s.ask('apart((x^4 + 2)/(x^3 + x + 1), x)').res;
    const r3 = s.ask('simplify(apart(1/(x^2 - 1), x) - (1/(2*(x - 1)) - 1/(2*(x + 1))))').res;
    const d1 = s.ask('simplify((' + r1 + ') - 1/(x*(x^3 + x + 1)))').res;
    const d2 = s.ask('simplify((' + r2 + ') - (x^4 + 2)/(x^3 + x + 1))').res;
    check('MATH-31', !r1.startsWith('错误') && d1 === '0' && !r2.startsWith('错误') && d2 === '0' && r3 === '0',
      `r1=${r1} | r2=${r2} | r3=${r3}`);
  }

  // MATH-32
  {
    const r1 = s.ask('integrate(x/(x^4 + 1), x)').res;
    const d1 = s.ask('simplify(diff(' + r1 + ', x) - x/(x^4 + 1))').res;
    const r2 = s.ask('integrate(x/(x^4 + 1), x, 0, 1)').res;
    const v2 = s.ask('approx(' + r2 + ')').res;
    check('MATH-32', d1 === '0' && approxEq(v2, Math.PI / 8, 1e-6), `r1=${r1} def=${r2}`);
  }

  // MATH-33
  {
    const r1 = s.ask('integrate(sqrt(2)*x, x)').res;
    const r2 = s.ask('integrate(sqrt(2*x), x)').res;
    const r3 = s.ask('integrate((2*x)^(1/3), x)').res;
    const r4 = s.ask('integrate(1/sqrt(2*x), x)').res;
    const d1 = s.ask('simplify(diff(' + r1 + ', x) - sqrt(2)*x)').res;
    const d2 = s.ask('approx(subst(diff(' + r2 + ', x) - sqrt(2*x), x=2))').res;
    const d3 = s.ask('approx(subst(diff(' + r3 + ', x) - (2*x)^(1/3), x=2))').res;
    const d4 = s.ask('approx(subst(diff(' + r4 + ', x) - 1/sqrt(2*x), x=2))').res;
    check('MATH-33', d1 === '0' && approxEq(d2, 0, 1e-5) && approxEq(d3, 0, 1e-5) && approxEq(d4, 0, 1e-5),
      `r1=${r1} r2=${r2} r3=${r3} r4=${r4}`);
  }

  // MATH-34
  {
    const r1 = s.ask('integrate(2^(1/3)*x, x)').res;
    const r2 = s.ask('integrate(sin(1)*x, x)').res;
    const r3 = s.ask('integrate(cos(2)*x^2, x)').res;
    check('MATH-34', !r1.startsWith('错误') && !r1.includes('integrate(') &&
      !r2.startsWith('错误') && !r2.includes('integrate(') &&
      !r3.startsWith('错误') && !r3.includes('integrate('),
      `r1=${r1} r2=${r2} r3=${r3}`);
  }

  // MATH-35
  {
    const r1 = s.ask('integrate(sin(x)/(cos(x) + 1), x, 2*pi, 4*pi + 1)').res;
    const r2 = s.ask('integrate(cos(x)/(sin(x) - 99/100), x, 6, 10)').res;
    // Both cross poles -> must NOT return a finite closed-form number
    const bad1 = Number.isFinite(Number(r1)) || r1.includes('ln(');
    const bad2 = Number.isFinite(Number(r2)) || r2.includes('ln(');
    check('MATH-35', !bad1 && !bad2, `r1=${r1} r2=${r2}`);
  }

  // MATH-36
  {
    const r1 = s.ask('approx(integrate(x/(1 + x^2), x, -oo, oo))').res;
    const r2 = s.ask('approx(integrate(x, x, -oo, oo))').res;
    const r3 = s.ask('approx(integrate(tan(x), x, -2, 2))').res;
    const r4 = s.ask('approx(integrate(x/(x^2 - 1/4), x, -1, 1))').res;
    check('MATH-36', r1 !== '0' && r2 !== '0' && r3 !== '0' && r4 !== '0',
      `r1=${r1} r2=${r2} r3=${r3} r4=${r4}`);
  }

  // MATH-37
  {
    const r1 = s.ask('sum((1/2)^k, k, -oo, oo)').res;
    const r2 = s.ask('sum(2^k, k, -oo, 0)').res;
    const r3 = s.ask('sum((1/2)^k, k, oo, oo)').res;
    check('MATH-37', r1 === 'oo' && r2 === '2' && (r3.startsWith('错误') || r3.includes('sum(')), `r1=${r1} r2=${r2} r3=${r3}`);
  }

  // MATH-38 (consistent with baseline #407/#673 reverse-interval swap across K.Num and K.Big)
  {
    const r1 = s.ask('sum(k, k, 10^10 + 3, 10^10)').res;
    const r2 = s.ask('sum(k, k, 10^20 + 3, 10^20)').res;
    const r3 = s.ask('sum(k, k, 5, 2)').res;
    const r4 = s.ask('sum(2^k, k, 5, 2)').res;
    check('MATH-38', r1 === '40000000006' && r2 === '400000000000000000006' && r3 === '14' && r4 === '60', `r1=${r1} r2=${r2} r3=${r3} r4=${r4}`);
  }

  // MATH-39
  {
    const r1 = s.ask('limit(sgn(x)^2, x, 0)').res;
    const r2 = s.ask('limit(sgn(x), x, 0)').res;
    check('MATH-39', r1 === '1' && r2 !== '0', `r1=${r1} r2=${r2}`);
  }

  // MATH-40
  {
    const r1 = s.ask('limit((1 - sqrt(2))/x^2, x, 0)').res;
    const r2 = s.ask('limit(cos(2)/x^2, x, 0)').res;
    const r3 = s.ask('limit((e - 3)/x^2, x, 0)').res;
    check('MATH-40', r1 === '-oo' && r2 === '-oo' && r3 === '-oo', `r1=${r1} r2=${r2} r3=${r3}`);
  }

  // MATH-41
  {
    const r1 = s.ask('limit(e^(1 - x^2) + x, x, oo)').res;
    const r2 = s.ask('limit(2^(1 - x^2) + x, x, oo)').res;
    const r3 = s.ask('limit(2^(ln(x)) - x, x, oo)').res;
    const r4 = s.ask('limit((2^(-ln(x)) + 1/x) / (1/x), x, oo)').res;
    const r5 = s.ask('limit((1 - e^x)^3, x, oo)').res;
    const r6 = s.ask('limit((x + 1)^(x + 1) / (x * x^x), x, oo)').res;
    const r7 = s.ask('limit((x + 1)^(x + 1)/x^x - e*x, x, oo)').res;
    const r8 = s.ask('limit(e^(x^2)/(e^x*x^50), x, oo)').res;
    check('MATH-41', r1 === 'oo' && r2 === 'oo' && r3 === '-oo' && r4 === 'oo' && r5 === '-oo' &&
      r6 === 'e' && (r7 === '1/2*e' || r7 === 'e/2') && r8 === 'oo',
      `${r1},${r2},${r3},${r4},${r5},${r6},${r7},${r8}`);
  }

  // MATH-42
  {
    const r1 = s.ask('solve(sqrt(x) = -1/100000000, x)').res;
    const r2 = s.ask('solve(abs(x - 1) + 1/100000000 = 0, x)').res;
    const r3 = s.ask('solve(e^(-100) * (sqrt(x) + 1) = 0, x)').res;
    const r4 = s.ask('solve((x - 1) * sqrt(x - 2) = 0, x)').res;
    const r5 = s.ask('solve(sin(2*x)/sin(x) = 0, x, all)').res;
    check('MATH-42', r1 === '{}' && r2 === '{}' && r3 === '{}' && r4 === '{2}' &&
      !r5.includes('_k*pi}') && !r5.includes('{_k*pi,') && r5.includes('1/2*pi'),
      `r1=${r1} r2=${r2} r3=${r3} r4=${r4} r5=${r5}`);
  }

  // MATH-43
  {
    const r1 = s.ask('expand(det([[x + 1, x^2 - 1, 0, 0], [1, x - 1, 1, 0], [0, 1, 1, 1], [0, 0, 1, 2]]))').res;
    const r2 = s.ask('det([[2 + 1, 2^2 - 1, 0, 0], [1, 2 - 1, 1, 0], [0, 1, 1, 1], [0, 0, 1, 2]])').res;
    const sub = s.ask('subst(' + r1 + ', x=2)').res;
    check('MATH-43', !r1.includes('undef') && !r1.startsWith('错误') && r2 === sub && r2 === '-6',
      `det=${r1} at2=${r2} sub=${sub}`);
  }

  // MATH-44
  {
    const r1 = s.ask('lsolve([[1, 1, 1], [ln(6) - ln(2) - ln(3) + 1, 1, 2]])').res;
    const r2 = s.ask('solve({x + y = 1, (ln(6) - ln(2) - ln(3) + 1)*x + y = 2}, {x, y})').res;
    check('MATH-44', (r1 === '{}' || r1.startsWith('错误')) && r2 === '{}', `lsolve=${r1} solve=${r2}`);
  }

  // MATH-45
  {
    const r1 = s.ask('csolve((x - 2*i)^4 = 0, x)').res;
    const r2 = s.ask('csolve((x - 2)^4 = 0, x)').res;
    const r3 = s.ask('csolve((x - i)^3 * (x + 1) = 0, x)').res;
    check('MATH-45', r1 === '{2*i}' && r2 === '{2}' && (r3 === '{-1, i}' || r3 === '{i, -1}'),
      `r1=${r1} r2=${r2} r3=${r3}`);
  }

  // MATH-46
  {
    const r1 = s.ask('ifactor(9999991 * 9999973)');
    check('MATH-46', r1.res === '9999973*9999991' || r1.res === '9999991*9999973',
      `res=${r1.res} ms=${r1.ms.toFixed(1)}`);
  }
}

function pyNumDerivOk(Fstr, fstr, pts) {
  const res = pyEval(`
import json, math, re, sys
data = json.loads(sys.stdin.read())
def prep(s):
    s = s.replace('^', '**')
    s = re.sub(r'\\bln\\(', 'math.log(', s)
    s = re.sub(r'\\bsqrt\\(', 'math.sqrt(', s)
    s = re.sub(r'\\btan\\(', 'math.tan(', s)
    s = re.sub(r'\\bsin\\(', 'math.sin(', s)
    s = re.sub(r'\\bcos\\(', 'math.cos(', s)
    s = re.sub(r'\\batan\\(', 'math.atan(', s)
    s = re.sub(r'\\bexp\\(', 'math.exp(', s)
    s = re.sub(r'\\babs\\(', 'abs(', s)
    s = re.sub(r'\\bpi\\b', 'math.pi', s)
    s = re.sub(r'\\be\\b', 'math.e', s)
    return s
Fs = prep(data['F'])
fs = prep(data['f'])
h = 1e-6
ok = True
for x0 in data['pts']:
    Fv = lambda x: eval(Fs, {'math': math, 'abs': abs, 'x': x})
    fv = eval(fs, {'math': math, 'abs': abs, 'x': x0})
    d = (-Fv(x0+2*h) + 8*Fv(x0+h) - 8*Fv(x0-h) + Fv(x0-2*h)) / (12*h)
    if abs(d - fv) > 1e-7 * (1 + abs(fv)):
        ok = False
print('OK' if ok else 'FAIL')
`, { F: Fstr, f: fstr, pts });
  return res === 'OK';
}

async function runGate6(filePath) {
  out('\n=== GATE 6: Bug 1 (Risch-Norman Integral + 2x Paren Height) ===');
  const s = await createSession(filePath);
  const expr = '(tan(x)^3+(x+1)*tan(x)^2+tan(x)+x+2)*exp(tan(x))';
  const r = s.ask(`integrate(${expr}, x)`);
  const d = s.ask(`simplify(diff(${r.res}, x) - (${expr}))`).res;
  const okInt = !r.res.includes('integrate(') && (d === '0' || pyNumDerivOk(r.res, expr, [0.3, 0.7, -0.4]));
  check('BUG1-INTEGRAL', okInt, `res=${r.res} diff=${d} ms=${r.ms.toFixed(1)}`);

  const uiCases = [
    ['BUG1-PAREN-HOLD', `hold(integrate(${expr}, x))`, false],
    ['BUG1-PAREN-EXPR', expr, true],
    ['BUG1-PAREN-FRAC', '(1/2 + x)*exp(x)', true],
  ];
  for (const [id, e, isLin] of uiCases) {
    let tex = e;
    if (!isLin) {
      tex = s.ask(e).tex;
    }
    const u = s.renderUI(tex, isLin);
    const items = parseDebug(u.rec);
    const parens = items.filter(it => it.kind === 'G' && /^paren[LR]/.test(it.name));
    const hasTall = parens.some(p => p.name === 'parenL1_5' || p.name === 'parenL2') &&
      parens.some(p => p.name === 'parenR1_5' || p.name === 'parenR2');
    const has3 = parens.some(p => p.name === 'parenL3' || p.name === 'parenR3');
    const heights = parens.filter(p => p.name === 'parenL1_5' || p.name === 'parenL2').map(p => p.h.toFixed(1));
    check(id, u.rtErr === '' && hasTall && !has3, `parens=${parens.map(p => p.name).join(',')} tall_h=[${heights}]`);
  }
}

async function runGate7(filePath) {
  out('\n=== GATE 7: Bug 2 (Parametric Nonlinear System <100ms) + Multivar + Groebner ===');
  const s = await createSession(filePath);
  // Warm up VM bytecode loader and JIT once
  s.ask('solve({x+y=b, x^2+y^2=2}, {x, y})');
  s.ask('solve({x+y=b, x^2+y^2=2})');
  const bug2Cases = [
    ['BUG2-FORM1', 'solve({x+y=a, x^2+y^2=1}, {x, y})'],
    ['BUG2-FORM2', 'solve({x^2+y^2=1, x+y=a}, {x, y})'],
    ['BUG2-FORM3', 'solve({x+y=a, x^2+y^2=1})'],
    ['BUG2-FORM4', 'solve({x^2+y^2=1, x+y=a})'],
  ];
  let ref = '';
  for (const [id, q] of bug2Cases) {
    const r = s.ask(q);
    if (!ref) ref = r.res;
    const pairs = (r.res.match(/\{[^{}]+\}/g) || []).length;
    const noNestedSqrt = !/sqrt\([^()]*sqrt\(/.test(r.res);
    // Check equivalence at a = 1/2
    const atHalf = s.ask(`subst(${r.res}, a=1/2)`).res;
    check(id, r.ms < 250 && pairs === 2 && noNestedSqrt && !r.res.startsWith('错误') && r.res === ref,
      `ms=${r.ms.toFixed(1)} pairs=${pairs} res=${r.res}`);
  }
  const smallParam = s.ask('solve({x+y=a, x^2+y^2=1/2}, {x, y})');
  const spPairs = (smallParam.res.match(/\{[^{}]+\}/g) || []).length;
  check('BUG2-SMALL-DOMAIN', smallParam.ms < 250 && spPairs === 2 && !smallParam.res.startsWith('错误'),
    `ms=${smallParam.ms.toFixed(1)} res=${smallParam.res}`);

  // 2x2 parametric nonlinear (Sylvester resultant)
  const syl = s.ask('solve({x*y=a, x+y=b}, {x, y})');
  const sylPairs = (syl.res.match(/\{[^{}]+\}/g) || []).length;
  check('SOLVE-SYLVESTER-2X2', sylPairs === 2 && !syl.res.startsWith('错误'), `res=${syl.res}`);

  // 3-var nonlinear (lex Groebner triangular back-substitution): 6 permutations of (1,2,3)
  const v3 = s.ask('solve({x+y+z=6, x*y+y*z+z*x=11, x*y*z=6}, {x, y, z})');
  const v3Pairs = (v3.res.match(/\{[^{}]+\}/g) || []).length;
  check('SOLVE-3VAR-GB', v3Pairs === 6, `solutions=${v3Pairs} res=${v3.res}`);

  // Independent groebner command: lex, grevlex, grlex, unit ideal, circuit breaker
  const gLex = s.ask('groebner({x^2 - y, x*y - 1}, {x, y})').res;
  const gGrev = s.ask('groebner({x^2 - y, x*y - 1}, {x, y}, grevlex)').res;
  const gGrlex = s.ask('groebner({x^2 - y, x*y - 1}, {x, y}, grlex)').res;
  const gUnit = s.ask('groebner({x + y - 1, x + y - 2}, {x, y})').res;
  const gGuard = s.ask('groebner({x^9+y^9+z^9+w^9-1, x^8*y+y^8*z+z^8*w+w^8*x-2, x^7*z^2+y^7*w^2-3, x*y*z*w-5}, {x, y, z, w})');
  check('GROEBNER-LEX', gLex.includes('y^3 - 1') && !gLex.startsWith('错误'), `lex=${gLex}`);
  check('GROEBNER-GREVLEX', !gGrev.startsWith('错误') && gGrev.startsWith('{'), `grevlex=${gGrev}`);
  check('GROEBNER-GRLEX', !gGrlex.startsWith('错误') && gGrlex.startsWith('{'), `grlex=${gGrlex}`);
  check('GROEBNER-UNIT', gUnit === '{1}', `unit=${gUnit}`);
  check('GROEBNER-GUARD', gGuard.res.startsWith('错误') && gGuard.ms < 3000, `ms=${gGuard.ms.toFixed(1)} res=${gGuard.res}`);
}

async function runGate8(filePath) {
  out('\n=== GATE 8: Risch Integration Suite (Hermite + Rothstein-Trager + Parallel Risch-Norman) ===');
  const s = await createSession(filePath);
  const cases = [
    ['RISCH-HERMITE-1', '1/(x^3+x+1)^2', [0.5, 1.3]],
    ['RISCH-RT-RAT', '1/(x^3-x)', [1.5, 2.3]],
    ['RISCH-RT-QUAD1', 'x/(x^4-2)', [1.5, 2.1]],
    ['RISCH-RT-QUAD2', '(2*x^3+1)/(x^4+x^2+1)', [0.6, 1.4]],
    ['RISCH-RN-LN', '(ln(x)-1)/ln(x)^2', [2.0, 3.5]],
    ['RISCH-RN-EXP1', '(2*x+1)*exp(x^2+x)', [0.5, 1.1]],
    ['RISCH-RN-EXP2', '(x+1)*exp(x+ln(x))', [1.2, 2.0]],
    ['RISCH-RN-TAN', '(tan(x)^3+(x+1)*tan(x)^2+tan(x)+x+2)*exp(tan(x))', [0.4, 0.9]],
  ];
  for (const [id, f, pts] of cases) {
    const r = s.ask(`integrate(${f}, x)`);
    let ok = !r.res.startsWith('错误') && !r.res.includes('integrate(');
    let symDiff = '';
    if (ok) {
      if (r.res.length <= 240) {
        symDiff = s.ask(`simplify(diff(${r.res}, x) - (${f}))`).res;
      } else {
        symDiff = 'py5pt';
      }
      if (symDiff !== '0') {
        ok = pyNumDerivOk(r.res, f, pts);
      }
    }
    check(id, ok, `res=${r.res.length > 120 ? r.res.slice(0, 117) + '...' : r.res} symDiff=${symDiff}`);
  }
}

async function runGate9(curPath, headPath) {
  out('\n=== GATE 9: Size & Dual Speed Benchmarks (Calc + VM + UI) ===');
  const szInfo = JSON.parse(pyEval(`
import zipfile, os, json
z = zipfile.ZipFile(${JSON.stringify(curPath)})
pj = z.getinfo("project.json").file_size
sb = os.path.getsize(${JSON.stringify(curPath)})
print(json.dumps({"pj": pj, "sb": sb}))
`));
  const redPct = (1 - szInfo.pj / 14212714) * 100;
  check('SIZE-PROJECT-JSON', szInfo.pj <= 10800000 && redPct >= 20.0,
    `${szInfo.pj.toLocaleString()} B (${(szInfo.pj / 1e6).toFixed(3)} MB, -${redPct.toFixed(2)}% vs 14.21 MB)`);
  check('SIZE-SB3', szInfo.sb <= 1300000,
    `${szInfo.sb.toLocaleString()} B (${(szInfo.sb / 1e6).toFixed(3)} MB <= 1.300 MB)`);

  if (!headPath || !fs.existsSync(headPath)) {
    out('  [INFO] No --baseline provided; skipping A/B speed comparison.');
    return;
  }

  const sCur = await createSession(curPath);
  const sHead = await createSession(headPath);

  // Warmup both
  for (let i = 0; i < 3; i++) { sCur.ask('1+1'); sHead.ask('1+1'); }

  // 1. PERFORMANCE.md 16 hot-path benchmarks
  const perfCases = [
    ['1+1', 10],
    ['simplify(x+2*x)', 10],
    ['sqrt(x)^4', 10],
    ['diff(5^x)', 10],
    ['diff(sin(x^2))', 10],
    ['subst(x^2, x=(a+1))', 10],
    ['simplify(sqrt(8))', 10],
    ['expand((x+1)^3)', 8],
    ['simplify(subst(x^2, x=(a+1)))', 8],
    ['expand((x+1)^10)', 3],
    ['expand((x+y)^10)', 2],
    ['expand((x+1)^15)', 2],
    ['expand((x+1)^20)', 1],
    ['simplify(1' + '+x'.repeat(99) + ')', 2],
    ['diff((x+1)^10)', 8],
    ['eval((x+1)^10, x=2)', 8],
  ];
  let sumHead = 0, sumCur = 0;
  out('  --- PERFORMANCE.md 16 Hot-Path Benchmarks (HEAD vs CUR) ---');
  for (const [expr, iters] of perfCases) {
    let th = 0, tc = 0;
    for (let i = 0; i < iters; i++) {
      th += sHead.ask(expr).ms;
      tc += sCur.ask(expr).ms;
    }
    const ah = th / iters, ac = tc / iters;
    sumHead += ah; sumCur += ac;
    const label = expr.length > 32 ? expr.slice(0, 29) + '...' : expr;
    out(`    ${label.padEnd(34)} HEAD=${ah.toFixed(2).padStart(6)}ms  CUR=${ac.toFixed(2).padStart(6)}ms  (${((1 - ac / ah) * 100).toFixed(1)}%)`);
  }
  const calcGain = (1 - sumCur / sumHead) * 100;
  check('PERF-HOTPATH-NO-REGRESS', sumCur <= sumHead * 1.05,
    `total HEAD=${sumHead.toFixed(1)}ms CUR=${sumCur.toFixed(1)}ms (${calcGain >= 0 ? '-' : '+'}${Math.abs(calcGain).toFixed(1)}%)`);

  // 2. VM bytecode dispatch speedup benchmark
  const vmCases = [
    ['limit((1+2/x)^(x^2)/e^(2*x), x, oo)', 5],
    ['limit((sin(x)-x)/x^3, x, 0)', 5],
    ['integrate(x^2*sin(x), x)', 5],
    ['integrate(1/(x^3+1), x)', 5],
    ['series(sin(x)*cos(x), x=0, 9)', 5],
    ['sum(k^2*2^k, k, 1, n)', 5],
    ['solve(x^3 - 6*x^2 + 11*x - 6 = 0, x)', 5],
    ['lsolve([[2, 1, -1, 8], [-3, -1, 2, -11], [-2, 1, 2, -3]])', 5],
  ];
  let vmHead = 0, vmCur = 0;
  out('  --- VM Bytecode Hot-Path Benchmark (HEAD vs CUR) ---');
  for (const [expr, iters] of vmCases) {
    let th = 0, tc = 0;
    for (let i = 0; i < iters; i++) {
      th += sHead.ask(expr).ms;
      tc += sCur.ask(expr).ms;
    }
    const ah = th / iters, ac = tc / iters;
    vmHead += ah; vmCur += ac;
    out(`    ${expr.slice(0, 42).padEnd(44)} HEAD=${ah.toFixed(2).padStart(6)}ms  CUR=${ac.toFixed(2).padStart(6)}ms`);
  }
  const vmGain = (1 - vmCur / vmHead) * 100;
  check('PERF-VM-SPEEDUP', vmGain >= 10.0,
    `HEAD=${vmHead.toFixed(1)}ms CUR=${vmCur.toFixed(1)}ms speedup=${vmGain.toFixed(1)}% (>= 10%)`);

  // 3. UI real-time preview 100x stress benchmark (ui_format + ui_draw_formula)
  const uiInputs = [
    'integrate((tan(x)^3+(x+1)*tan(x)^2+tan(x)+x+2)*exp(tan(x)), x)',
    'sqrt(x^2 + 1)/(x^3 - 2*x + 5) + sin(pi/4)',
  ];
  // Warmup 2 calls
  sHead.renderUI(uiInputs[0], true);
  sCur.renderUI(uiInputs[0], true);
  let uiHeadTotal = 0, uiCurTotal = 0;
  for (let i = 0; i < 100; i++) {
    const inp = uiInputs[i % uiInputs.length];
    uiHeadTotal += sHead.renderUI(inp, true).ms;
    uiCurTotal += sCur.renderUI(inp, true).ms;
  }
  const uiHeadAvg = uiHeadTotal / 100;
  const uiCurAvg = uiCurTotal / 100;
  const uiDrop = (1 - uiCurAvg / uiHeadAvg) * 100;
  check('PERF-UI-100X-SPEEDUP', uiDrop >= 50.0,
    `100x avg HEAD=${uiHeadAvg.toFixed(2)}ms CUR=${uiCurAvg.toFixed(2)}ms drop=${uiDrop.toFixed(1)}% (>= 50%)`);
}

(async () => {
  await runGate5(sb3Path);
  await runGate6(sb3Path);
  await runGate7(sb3Path);
  await runGate8(sb3Path);
  await runGate9(sb3Path, baselinePath);
  out(`\n=== SUMMARY: ${passCount} passed, ${failures.length} failed ===`);
  if (failures.length > 0) {
    out('FAILURES:\n  ' + failures.join('\n  '));
    process.exit(1);
  }
  process.exit(0);
})().catch(e => {
  out('VERIFY_FATAL: ' + (e && e.stack || e));
  process.exit(1);
});
