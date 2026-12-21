// Acceptance verification suite for Gemini Handoff Tasks 2, 4, and 5 + Code Review Fixes:
//   - Task 2: Advanced Linear Algebra (trace, rref, rank, inv, nullspace, charpoly, eigenvals, eigenvects; help(det) aligned with pre-existing n x n det)
//   - Task 4: Assumption System (assume/assumptions/forget/purge/clear) & Univariate Real Inequality Solver
//   - Task 5: Hyperbolic/Inverse-Hyperbolic, Factorial/Gamma/Floor/Ceil & Forward/Inverse Laplace Transforms
//   - Code Review Regression Suite: ENG-01..ENG-04 & MATH-01..MATH-08 + 2D TeX / reSTeX rendering zero-error checks
//
// Usage:
//   NODE_PATH=tests/node_modules node tests/verify_gemini_245.js [symSC.sb3]

const fs = require('fs');
const VM = require('scratch-vm');

console.log = () => {};
console.warn = () => {};
console.error = () => {};

const out = s => process.stdout.write(s + '\n');
const sb3Path = process.argv[2] || 'symSC.sb3';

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
  for (let i = 0; i < 300; i++) rt._step();
  const uiMode = getVar(stage, 'ui_mode');
  if (uiMode && Number(uiMode.value) === 1) uiMode.value = 0;

  function ask(expr, maxSteps = 400000) {
    set('ui_input', expr);
    set('ui_done', 0);
    set('cas_tex', '');
    rt.startHats('event_whenbroadcastreceived', { BROADCAST_OPTION: 'compute' });
    let steps = 0;
    while (steps < maxSteps && Number(get('ui_done')) !== 1) {
      rt._step();
      steps++;
    }
    for (let i = 0; i < 16; i++) rt._step();
    const res = String(get('cas_result') ?? get('ui_result') ?? '');
    const tex = String(get('ui_result_tex') ?? get('cas_tex') ?? '');
    const errEn = String(get('ui_error_en') ?? '');
    const rtErr = String(getVar(printer, 'rt_err')?.value ?? '');
    return { res, tex, errEn, rtErr, timedOut: Number(get('ui_done')) !== 1 };
  }

  function pressKey(key) {
    rt.startHats('event_whenkeypressed', { KEY_OPTION: key });
    for (let i = 0; i < 40; i++) rt._step();
  }

  function renderTex(tex) {
    set('ui_req_tex', tex);
    set('ui_req_x', -200);
    set('ui_req_y', 100);
    set('ui_req_size', 22);
    set('ui_req_style', 2);
    set('ui_req_maxw', 420);
    set('ui_req_maxh', 120);
    rt.startHats('event_whenbroadcastreceived', { BROADCAST_OPTION: 'ui_erase_pen' });
    for (let i = 0; i < 4; i++) rt._step();
    stamps.length = 0;
    rt.startHats('event_whenbroadcastreceived', { BROADCAST_OPTION: 'ui_draw_formula' });
    for (let i = 0; i < 35; i++) rt._step();
    const rtErr = String(getVar(printer, 'rt_err')?.value ?? '');
    return { stamps: stamps.length, rtErr };
  }

  return { ask, pressKey, renderTex };
}

(async () => {
  const s = await createSession(sb3Path);
  let passed = 0;
  let failed = 0;

  function check(label, ok, detail = '') {
    if (ok) {
      passed++;
    } else {
      failed++;
      out(`[FAIL] ${label}${detail ? ' -> ' + detail : ''}`);
    }
  }

  function eq(label, expr, expected) {
    const r = s.ask(expr);
    check(label, !r.timedOut && r.res === expected && r.rtErr === '', `got=${JSON.stringify(r.res)}, expected=${JSON.stringify(expected)}, rtErr=${JSON.stringify(r.rtErr)}`);
    return r;
  }

  function eqZero(label, diffExpr) {
    const r = s.ask(`simplify(${diffExpr})`);
    check(label, !r.timedOut && r.res === '0' && r.rtErr === '', `simplify(${diffExpr}) => ${JSON.stringify(r.res)}`);
  }

  function expectErr(label, expr, zhSub, enExact) {
    const r = s.ask(expr);
    const ok = !r.timedOut && r.res.startsWith('错误：') && r.res.includes(zhSub) && (!enExact || r.errEn === enExact);
    check(label, ok, `got=${JSON.stringify(r.res)}, errEn=${JSON.stringify(r.errEn)}`);
  }

  // =========================================================================
  // 1. Task 2: Advanced Linear Algebra Suite
  // =========================================================================
  out('--- [1/7] Task 2: Linear Algebra Suite ---');
  {
    // Note: arbitrary n x n det (det_nxn / det_big in lib/algebra.gs) pre-existed in 8ce7f32; Task 2 aligned stale help(det) text.
    const hd = s.ask('help(det)');
    check('T2.01 help(det) doc aligned with pre-existing n x n det', !hd.res.includes('1x1/2x2/3x3') && hd.res.includes('n x n'), hd.res);

    eq('T2.02 det 4x4 numeric', 'det([[1,2,3,4],[5,6,7,8],[2,6,4,8],[3,1,1,2]])', '72');
    eq('T2.03 det 5x5 tridiagonal', 'det([[2,1,0,0,0],[1,2,1,0,0],[0,1,2,1,0],[0,0,1,2,1],[0,0,0,1,2]])', '6');
    eq('T2.04 det 4x4 zero-pivot permutation', 'det([[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,0,1,0]])', '1');
    eqZero('T2.05 det 4x4 symbolic upper block', 'det([[a,1,0,0],[0,a,1,0],[0,0,b,1],[0,0,0,b]]) - a^2*b^2');

    eq('T2.06 trace 3x3 numeric', 'trace([[1, 2, 3], [4, 5, 6], [7, 8, 9]])', '15');
    eq('T2.07 trace 2x2 symbolic', 'trace([[a, b], [c, d]])', 'a + d');
    expectErr('T2.08 trace non-square error', 'trace([[1, 2, 3], [4, 5, 6]])', 'trace 需要方阵', 'trace requires a square matrix');

    eq('T2.09 rref 3x4 full-row-rank', 'rref([[1, 2, -1, -4], [2, 3, -1, -11], [-2, 0, -3, 22]])', '[[1, 0, 0, -8], [0, 1, 0, 1], [0, 0, 1, -2]]');
    eq('T2.10 rref 3x4 rank-deficient', 'rref([[1, 2, 3, 4], [2, 4, 6, 8], [1, 3, 4, 6]])', '[[1, 0, 1, 0], [0, 1, 1, 2], [0, 0, 0, 0]]');
    eq('T2.11 rref symbolic dependent rows', 'rref([[1, a], [2, 2*a]])', '[[1, a], [0, 0]]');

    eq('T2.12 rank 3x3 rank-2', 'rank([[1, 2, 3], [2, 4, 6], [1, 1, 1]])', '2');
    eq('T2.13 rank zero matrix', 'rank([[0, 0, 0], [0, 0, 0]])', '0');
    eq('T2.14 rank symbolic dependent', 'rank([[1, a], [2, 2*a]])', '1');
    eq('T2.15 rank symbolic generic', 'rank([[1, a], [1, b]])', '2');

    s.ask('A3 = [[2, 1, 1], [1, 3, 2], [1, 0, 0]]');
    eq('T2.16 inv 3x3 back-check A*inv(A)=I', 'A3 * inv(A3)', '[[1, 0, 0], [0, 1, 0], [0, 0, 1]]');
    s.ask('A4 = [[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [0, 0, 0, 1]]');
    eq('T2.17 inv 4x4 back-check A*inv(A)=I', 'A4 * inv(A4)', '[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]');
    s.ask('AS = [[a, b], [c, d]]');
    eq('T2.18 inv 2x2 symbolic back-check', 'simplify(AS * inv(AS))', '[[1, 0], [0, 1]]');
    expectErr('T2.19 inv singular error', 'inv([[1, 2], [2, 4]])', '矩阵不可逆', 'Matrix is singular');
    expectErr('T2.20 inv non-square error', 'inv([[1, 2, 3], [4, 5, 6]])', 'inv 需要方阵', 'inv requires a square matrix');
    s.ask('purge(A3)'); s.ask('purge(A4)'); s.ask('purge(AS)');

    eq('T2.21 nullspace full-rank empty', 'nullspace([[1, 0], [0, 1]])', '{}');
    eq('T2.22 nullspace zero matrix canonical basis', 'nullspace([[0, 0, 0], [0, 0, 0]])', '{[1, 0, 0], [0, 1, 0], [0, 0, 1]}');
    s.ask('AN = [[1, 2, 1, 3], [2, 4, 3, 7]]');
    s.ask('NS = nullspace(AN)');
    eq('T2.23 nullspace rank-nullity count', 'length(NS)', '2');
    eq('T2.24 nullspace basis vector 1 back-check', 'AN * NS[1]', '[0, 0]');
    eq('T2.25 nullspace basis vector 2 back-check', 'AN * NS[2]', '[0, 0]');
    s.ask('ANS = [[1, a, 0], [0, 0, 1]]');
    s.ask('NSS = nullspace(ANS)');
    eq('T2.26 nullspace symbolic back-check', 'simplify(ANS * NSS[1])', '[0, 0]');
    s.ask('purge(AN)'); s.ask('purge(NS)'); s.ask('purge(ANS)'); s.ask('purge(NSS)');

    eq('T2.27 charpoly default var x', 'charpoly([[1, 2], [3, 4]])', 'x^2 - 5*x - 2');
    eq('T2.28 charpoly custom var lam', 'charpoly([[1, 2], [3, 4]], lam)', 'lam^2 - 5*lam - 2');
    s.ask('x = 5');
    eq('T2.29 charpoly bound-var isolation (1-arg)', 'charpoly([[1, 2], [3, 4]])', 'x^2 - 5*x - 2');
    eq('T2.30 charpoly bound-var isolation (2-arg)', 'charpoly([[1, 2], [3, 4]], x)', 'x^2 - 5*x - 2');
    s.ask('purge(x)');

    eq('T2.31 eigenvals rational', 'eigenvals([[2, 1], [1, 2]])', '{1, 3}');
    eq('T2.32 eigenvals radical', 'eigenvals([[1, 2], [3, 1]])', '{-sqrt(6) + 1, sqrt(6) + 1}');
    eq('T2.33 eigenvals complex conjugate', 'eigenvals([[0, -1], [1, 0]])', '{-i, i}');
    eq('T2.34 eigenvals symbolic triangular', 'eigenvals([[a, 1], [0, b]])', '{a, b}');

    // Algebraic back-check helper: for every {lam, mult, {v1, ...}} in eigenvects(M), verify M*v - lam*v == [0,...]
    function verifyEigenvects(tag, matStr, zeroVec, expectedSummary) {
      s.ask(`EM = ${matStr}`);
      const ev = s.ask('EV = eigenvects(EM)');
      if (expectedSummary) {
        check(`${tag} structure`, ev.res.includes(expectedSummary), ev.res);
      }
      const cnt = Number(s.ask('length(EV)').res);
      let okAll = cnt >= 1;
      for (let i = 1; i <= cnt; i++) {
        const vcnt = Number(s.ask(`length(EV[${i}][3])`).res);
        if (!(vcnt >= 1)) okAll = false;
        for (let j = 1; j <= vcnt; j++) {
          const chk = s.ask(`simplify(EM * EV[${i}][3][${j}] - EV[${i}][1] * EV[${i}][3][${j}])`);
          if (chk.res !== zeroVec) okAll = false;
        }
      }
      check(`${tag} back-check (A - lam*I)*v = 0`, okAll, ev.res);
      s.ask('purge(EM)');
      s.ask('purge(EV)');
    }

    verifyEigenvects('T2.35 eigenvects rational 2x2', '[[2, 1], [1, 2]]', '[0, 0]');
    verifyEigenvects('T2.36 eigenvects radical 2x2', '[[1, 2], [3, 1]]', '[0, 0]');
    verifyEigenvects('T2.37 eigenvects complex 2x2', '[[0, -1], [1, 0]]', '[0, 0]');
    verifyEigenvects('T2.38 eigenvects symbolic 2x2', '[[a, 1], [0, b]]', '[0, 0]');
    verifyEigenvects('T2.39 eigenvects repeated diagonalizable 3x3', '[[2, 0, 0], [0, 2, 0], [0, 0, 3]]', '[0, 0, 0]', '{2, 2, {[1, 0, 0], [0, 1, 0]}}');
    verifyEigenvects('T2.40 eigenvects defective Jordan 3x3', '[[2, 1, 0], [0, 2, 0], [0, 0, 3]]', '[0, 0, 0]', '{2, 2, {[1, 0, 0]}}');
  }

  // =========================================================================
  // 2. Task 4: Assumption System & Real Inequality Solver
  // =========================================================================
  out('--- [2/4] Task 4: Assume System & Inequality Solver ---');
  {
    eq('T4.01 initial assumptions empty', 'assumptions()', '{}');
    s.ask('assume(x > 0, a, real)');
    eq('T4.02 sqrt(x^2) under x > 0', 'sqrt(x^2)', 'x');
    eq('T4.03 abs(x) under x > 0', 'abs(x)', 'x');
    eq('T4.04 sgn(x) under x > 0', 'sgn(x)', '1');
    eq('T4.05 ln(x^2) under x > 0', 'ln(x^2)', '2*ln(x)');
    eq('T4.06 ln(x^a) under x > 0, a real', 'ln(x^a)', 'ln(x)*a');

    s.ask('forget(x)');
    s.ask('assume(x < 0)');
    eq('T4.07 sqrt(x^2) under x < 0', 'sqrt(x^2)', '-x');
    eq('T4.08 abs(x) under x < 0', 'abs(x)', '-x');
    eq('T4.09 sgn(x) under x < 0', 'sgn(x)', '-1');
    eq('T4.10 (x^3)^(1/3) under x < 0', '(x^3)^(1/3)', 'x');

    // Tightening & atomic rollback on contradiction
    s.ask('forget()');
    s.ask('assume(x > 0)');
    eq('T4.11 compatible bound tightening', 'assume(x > 2)', '{x > 2}');
    expectErr('T4.12 contradictory bound rejected', 'assume(x < -1)', '假设条件矛盾', 'Contradictory assumption');
    eq('T4.13 atomic rollback keeps prior assumption', 'assumptions()', '{x > 2}');

    // Chained assumption 0 < a < 1 -> offset sign, ln sign, limit
    s.ask('forget()');
    eq('T4.14 chained assumption 0 < a < 1', 'assume(0 < a < 1)', '{0 < a < 1}');
    eq('T4.15 sgn(a - 1) under 0 < a < 1', 'sgn(a - 1)', '-1');
    eq('T4.16 sgn(ln(a)) under 0 < a < 1', 'sgn(ln(a))', '-1');
    eq('T4.17 limit(a^x, x, oo) under 0 < a < 1', 'limit(a^x, x, oo)', '0');

    s.ask('forget(a)');
    s.ask('assume(a > 1)');
    eq('T4.18 limit(a^x, x, oo) under a > 1', 'limit(a^x, x, oo)', 'oo');
    eq('T4.19 limit(a^(-x), x, oo) under a > 1', 'limit(a^(-x), x, oo)', '0');

    s.ask('forget()');
    s.ask('assume(a > 0)');
    eq('T4.20 limit(e^(-a*x), x, oo) under a > 0', 'limit(e^(-a*x), x, oo)', '0');

    // Parametric definite integral & zero residue after forget()
    s.ask('forget()');
    s.ask('assume(a > -1)');
    eq('T4.21 integrate(x^a, x, 0, 1) under a > -1', 'integrate(x^a, x, 0, 1)', '1/(a + 1)');
    eq('T4.22 forget() clears all', 'forget()', '{}');
    eq('T4.23 integrate(x^a, x, 0, 1) unevaluated after forget()', 'integrate(x^a, x, 0, 1)', 'integrate(x^a, x, 0, 1)');
    eq('T4.24 sqrt(x^2) reverts to abs(x) after forget()', 'sqrt(x^2)', 'abs(x)');

    // Integer, even, odd assumptions
    s.ask('assume(n, integer)');
    eq('T4.25 sin(n*pi) == 0', 'sin(n*pi)', '0');
    eq('T4.26 tan(n*pi) == 0', 'tan(n*pi)', '0');
    eq('T4.27 cos(2*n*pi) == 1', 'cos(2*n*pi)', '1');
    eq('T4.28 cos((2*n + 1)*pi) == -1', 'cos((2*n + 1)*pi)', '-1');
    eq('T4.29 (-1)^(2*n) == 1', '(-1)^(2*n)', '1');
    eq('T4.30 (-1)^(2*n + 1) == -1', '(-1)^(2*n + 1)', '-1');
    eq('T4.31 floor(n + 1/2) == n', 'floor(n + 1/2)', 'n');
    eq('T4.32 ceil(n + 1/2) == n + 1', 'ceil(n + 1/2)', 'n + 1');

    s.ask('forget(n)');
    s.ask('assume(k, even, m, odd)');
    eq('T4.33 cos(k*pi) under even', 'cos(k*pi)', '1');
    eq('T4.34 (-1)^m under odd', '(-1)^m', '-1');
    expectErr('T4.35 even + odd contradiction', 'assume(k, odd)', '假设条件矛盾', 'Contradictory assumption');

    // purge(x) and 'c' key clear sync
    s.ask('forget()');
    s.ask('assume(z > 0)');
    s.ask('purge(z)');
    eq('T4.36 purge(z) clears assumption on z', 'assumptions()', '{}');
    s.ask('assume(w > 0)');
    s.pressKey('c');
    eq('T4.37 key c (term_clear) clears assumptions', 'assumptions()', '{}');

    // Univariate real inequality solver
    eq('T4.38 quadratic open interval', 'solve(x^2 - 5*x + 6 < 0)', '{2 < x < 3}');
    eq('T4.39 quadratic disjoint closed rays', 'solve(x^2 - 5*x + 6 >= 0)', '{x <= 2, x >= 3}');
    eq('T4.40 cubic with isolated double root', 'solve((x - 1)^2 * (x + 2) <= 0)', '{x <= -2, x = 1}');
    eq('T4.41 punctured real line', 'solve((x - 1)^2 > 0)', '{x < 1, x > 1}');
    eq('T4.42 universal inequality {True}', 'solve(x^2 + 1 > 0)', '{True}');
    eq('T4.43 unsatisfiable inequality {}', 'solve(x^2 + 1 < 0)', '{}');
    eq('T4.44 rational inequality excludes pole', 'solve((x - 1)/(x + 2) <= 0)', '{-2 < x <= 1}');
    eq('T4.45 1/x >= 0 excludes 0', 'solve(1/x >= 0)', '{x > 0}');
    eq('T4.46 single abs inequality', 'solve(abs(2*x - 1) < 3)', '{-1 < x < 2}');
    eq('T4.47 multi-abs piecewise merge', 'solve(abs(x - 1) + abs(x + 2) <= 5)', '{-3 <= x <= 2}');
    eq('T4.48 inequality system intersection', 'solve({x^2 - 4 < 0, 2*x - 1 >= 0})', '{1/2 <= x < 2}');
    eq('T4.49 chained inequality in solve', 'solve(1 <= 2*x - 1 < 5)', '{1 <= x < 3}');
  }

  // =========================================================================
  // 3. Task 5: Special Functions & Laplace / Inverse Laplace Transform
  // =========================================================================
  out('--- [3/4] Task 5: Special Functions & Laplace Transform ---');
  {
    eq('T5.01 hyperbolic zeros/ones', '[sinh(0), cosh(0), tanh(0), asinh(0), acosh(1), atanh(0)]', '[0, 1, 0, 0, 0, 0]');
    eq('T5.02 container mapping', 'sinh([0, x])', '[0, sinh(x)]');
    eq('T5.03 odd/even parity', '[sinh(-x) + sinh(x), cosh(-x) - cosh(x), tanh(-x) + tanh(x), asinh(-x) + asinh(x), atanh(-x) + atanh(x)]', '[0, 0, 0, 0, 0]');
    eq('T5.04 inverse compositions', '[sinh(asinh(x)), cosh(acosh(x)), tanh(atanh(x))]', '[x, x, x]');
    eq('T5.05 cosh^2 - sinh^2 == 1', 'simplify(cosh(x)^2 - sinh(x)^2)', '1');
    eq('T5.06 1 - tanh^2 - 1/cosh^2 == 0', 'simplify(1 - tanh(x)^2 - 1/cosh(x)^2)', '0');
    eqZero('T5.07 pow2exp(sinh(x))', 'pow2exp(sinh(x)) - (e^x - e^(-x))/2');
    eqZero('T5.08 pow2exp(asinh(x))', 'pow2exp(asinh(x)) - ln(x + sqrt(x^2 + 1))');

    eq('T5.09 diff sinh/cosh', '[diff(sinh(x), x), diff(cosh(x), x)]', '[cosh(x), sinh(x)]');
    eqZero('T5.10 diff tanh', 'diff(tanh(x), x) - 1/cosh(x)^2');
    eqZero('T5.11 diff asinh', 'diff(asinh(x), x) - 1/sqrt(x^2 + 1)');
    eqZero('T5.12 diff acosh', 'diff(acosh(x), x) - 1/sqrt(x^2 - 1)');
    eqZero('T5.13 diff atanh', 'diff(atanh(x), x) - 1/(1 - x^2)');
    eqZero('T5.14 integrate tanh(2*x+1) derivative back-check', 'diff(integrate(tanh(2*x + 1), x), x) - tanh(2*x + 1)');
    eqZero('T5.15 integrate x*cosh(x) IBP', 'integrate(x*cosh(x), x) - (x*sinh(x) - cosh(x))');

    eq('T5.16 series sinh(x) order 5', 'series(sinh(x), x=0, 5)', '1/120*x^5 + 1/6*x^3 + x');
    eq('T5.17 series tanh(x) order 5', 'series(tanh(x), x=0, 5)', '2/15*x^5 - 1/3*x^3 + x');
    eq('T5.18 limit tanh(+oo/-oo)', '[limit(tanh(x), x, oo), limit(tanh(x), x, -oo), limit(sinh(x)/x, x, 0)]', '[1, -1, 1]');
    eq('T5.19 approx(tanh(1000)) overflow-safe', 'approx(tanh(1000))', '1');
    const shBig = s.ask('approx(sinh(1000))');
    check('T5.20 approx(sinh(1000)) BigFloat', !shBig.res.startsWith('错误：') && shBig.res.includes('e433'), shBig.res);

    // Factorial, Gamma, Floor, Ceil
    eq('T5.21 factorial 0!, 5!, 20!', '[0!, 5!, factorial(6), 20!]', '[1, 120, 720, 2432902008176640000]');
    const f100 = s.ask('100!');
    check('T5.22 100! exact 158-digit BigInt', f100.res.length === 158 && f100.res.startsWith('93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000'), f100.res);
    eq('T5.23 != vs ! lexer disambiguation', '[5 != 3, 5 != 5, 3! != 5]', '[True, False, True]');
    eq('T5.24 symbolic factorial ratio (n+1)!/n!', 'simplify((n + 1)!/n!)', 'n + 1');
    expectErr('T5.25 negative factorial error', '(-1)!', '阶乘参数必须是非负整数', 'Factorial requires a non-negative integer');
    expectErr('T5.26 fractional factorial error', '(1/2)!', '阶乘参数必须是非负整数', 'Factorial requires a non-negative integer');

    eq('T5.27 gamma exact integers & half-integers', '[gamma(6), gamma(1/2), gamma(5/2), gamma(-1/2)]', '[120, sqrt(pi), 3/4*sqrt(pi), -2*sqrt(pi)]');
    eq('T5.28 gamma(0) pole -> undef', 'gamma(0)', 'undef');
    eq('T5.29 gamma(-3) pole -> undef', 'gamma(-3)', 'undef');
    const g13 = Number(s.ask('approx(gamma(1/3))').res);
    check('T5.30 approx(gamma(1/3)) Lanczos precision', Number.isFinite(g13) && Math.abs(g13 - 2.6789385347077476) < 1e-10, String(g13));
    const g200 = s.ask('approx(gamma(200))');
    check('T5.31 approx(gamma(200)) Stirling BigFloat', !g200.res.startsWith('错误：') && g200.res.includes('e372'), g200.res);

    eq('T5.32 floor/ceil rationals', '[floor(7/3), floor(-7/3), ceil(7/3), ceil(-7/3)]', '[2, -3, 3, -2]');
    eq('T5.33 floor/ceil real constants', '[floor(pi), ceil(pi), floor(-pi), ceil(e), floor(sqrt(2)), ceil(sqrt(2))]', '[3, 4, -4, 3, 1, 2]');

    // Laplace & Inverse Laplace
    s.ask('t = 7'); s.ask('s = 9');
    eq('T5.34 laplace bound-var isolation against global t,s', 'laplace(t^2, t, s)', '2/s^3');
    eq('T5.35 ilaplace bound-var isolation against global s,t', 'ilaplace(2/s^3, s, t)', 't^2');
    s.ask('purge(t)'); s.ask('purge(s)');

    expectErr('T5.36 ilaplace improper constant error', 'ilaplace(1, s, t)', 'ilaplace 需要真分式', 'ilaplace requires a strictly proper rational expression');
    expectErr('T5.37 ilaplace improper rational s/(s+1) error', 'ilaplace(s/(s + 1), s, t)', 'ilaplace 需要真分式', 'ilaplace requires a strictly proper rational expression');

    eq('T5.38 laplace(1) & laplace(t^4)', '[laplace(1, t, s), laplace(t^4, t, s)]', '[1/s, 24/s^5]');
    eqZero('T5.39 laplace(1/sqrt(t))', 'laplace(1/sqrt(t), t, s) - sqrt(pi)/sqrt(s)');
    eqZero('T5.40 laplace(sqrt(t))', 'laplace(sqrt(t), t, s) - 1/2*sqrt(pi)/s^(3/2)');
    eqZero('T5.41 laplace(e^(-3*t))', 'laplace(e^(-3*t), t, s) - 1/(s + 3)');
    eqZero('T5.42 laplace(sin(3*t)) & cos(3*t)', 'laplace(sin(3*t), t, s) - 3/(s^2 + 9)');
    eqZero('T5.43 laplace(sinh(2*t))', 'laplace(sinh(2*t), t, s) - 2/(s^2 - 4)');
    eqZero('T5.44 laplace(cosh(2*t))', 'laplace(cosh(2*t), t, s) - s/(s^2 - 4)');
    eqZero('T5.45 laplace(e^(-2*t)*sin(3*t))', 'laplace(e^(-2*t)*sin(3*t), t, s) - 3/((s + 2)^2 + 9)');
    eqZero('T5.46 laplace(t^2*e^(3*t))', 'laplace(t^2*e^(3*t), t, s) - 2/(s - 3)^3');
    eqZero('T5.47 laplace(t*cos(2*t))', 'laplace(t*cos(2*t), t, s) - (s^2 - 4)/(s^2 + 4)^2');

    eqZero('T5.48 ilaplace partial fractions', 'ilaplace((2*s + 3)/((s + 1)*(s + 2)), s, t) - (e^(-t) + e^(-2*t))');
    eqZero('T5.49 ilaplace repeated linear pole', 'ilaplace(1/(s - 2)^3, s, t) - 1/2*t^2*e^(2*t)');
    eqZero('T5.50 ilaplace completing the square', 'ilaplace((s + 1)/(s^2 + 2*s + 5), s, t) - e^(-t)*cos(2*t)');
    eqZero('T5.51 ilaplace repeated quadratic pole', 'ilaplace(2*s/(s^2 + 1)^2, s, t) - t*sin(t)');

    // Full round-trip checks: simplify(ilaplace(laplace(f, t, s), s, t) - f) == 0
    for (const [idx, f] of [
      't^3 + 2*t - 5',
      'e^(-2*t)*cos(3*t)',
      't*sin(2*t)',
      'sinh(2*t)',
      't^2*e^(-t)',
    ].entries()) {
      eqZero(`T5.5${2 + idx} round-trip ${f}`, `ilaplace(laplace(${f}, t, s), s, t) - (${f})`);
    }
  }

  // =========================================================================
  // 4. Phase-2 Bugfixes: Nested Radicals, Solvable Quartics/Composites & Composed Trig/Hyperbolic
  // =========================================================================
  out('--- [4/5] Nested Radicals, Quartics & Composed Trig/Hyperbolic Solver ---');
  {
    // Screenshot regression & 2x2 biquadratic / power-composite nonlinear systems
    eq('P2.01 screenshot Solve({x^2-y^2=2,x*y=1})', 'Solve({x^2-y^2=2,x*y=1})', '{{-sqrt(sqrt(2) + 1), -sqrt(sqrt(2) - 1)}, {sqrt(sqrt(2) + 1), sqrt(sqrt(2) - 1)}}');
    s.ask('S1 = Solve({x^2-y^2=2,x*y=1})');
    eqZero('P2.02 S1 pair 1 eq1 back-check', '(S1[1][1])^2 - (S1[1][2])^2 - 2');
    check('P2.03 S1 pair 1 eq2 back-check', s.ask('simplify(((S1[1][1])*(S1[1][2]))^2 - 1)').res === '0' && Math.abs(Number(s.ask('approx((S1[1][1])*(S1[1][2]) - 1)').res)) < 1e-12);
    eqZero('P2.04 S1 pair 2 eq1 back-check', '(S1[2][1])^2 - (S1[2][2])^2 - 2');
    check('P2.05 S1 pair 2 eq2 back-check', s.ask('simplify(((S1[2][1])*(S1[2][2]))^2 - 1)').res === '0' && Math.abs(Number(s.ask('approx((S1[2][1])*(S1[2][2]) - 1)').res)) < 1e-12);
    s.ask('purge(S1)');

    eq('P2.06 exact radical 2x2 #998 in normal UI mode', 'solve({x^2+y^2=1,x*y=1/4},{x,y})', '{{-1/4*sqrt(6) + 1/4*sqrt(2), -1/4*sqrt(2) - 1/4*sqrt(6)}, {-1/4*sqrt(2) - 1/4*sqrt(6), -1/4*sqrt(6) + 1/4*sqrt(2)}, {1/4*sqrt(2) + 1/4*sqrt(6), -1/4*sqrt(2) + 1/4*sqrt(6)}, {-1/4*sqrt(2) + 1/4*sqrt(6), 1/4*sqrt(2) + 1/4*sqrt(6)}}');
    eq('P2.07 2x2 cubic-product system {x^3-y^3=2,x*y=1}', 'solve({x^3-y^3=2,x*y=1},{x,y})', '{{-1/(sqrt(2) + 1)^(1/3), -(sqrt(2) + 1)^(1/3)}, {(sqrt(2) - 1)^(-1/3), (sqrt(2) - 1)^(1/3)}}');

    // Rational-coefficient sqrt denesting & nested-surd rationalization
    eq('P2.08 rational-coeff sqrt denesting sqrt(3/2+sqrt(2))', 'simplify(sqrt(3/2 + sqrt(2)))', '1/2*sqrt(2) + 1');
    eq('P2.09 rational-coeff sqrt denesting sqrt(1/2+sqrt(3)/4)', 'simplify(sqrt(1/2 + 1/4*sqrt(3)))', '1/4*sqrt(2) + 1/4*sqrt(6)');
    eq('P2.10 nested-surd denominator 1/sqrt(sqrt(2)+1)', 'simplify(1/sqrt(sqrt(2) + 1))', 'sqrt(sqrt(2) - 1)');
    eq('P2.11 nested-surd denominator 1/sqrt(3/2+sqrt(2))', 'simplify(1/sqrt(3/2 + sqrt(2)))', '-sqrt(2) + 2');

    // Biquadratic, power-composite, shifted-biquadratic & quasi-palindromic quartics
    eq('P2.12 biquadratic with mixed sign surd roots (no spurious i)', 'solve(x^4 - 2*x^2 - 1 = 0, x)', '{-sqrt(sqrt(2) + 1), sqrt(sqrt(2) + 1)}');
    eq('P2.13 biquadratic with 4 denested roots', 'solve(x^4 - 4*x^2 + 1 = 0, x)', '{-1/2*sqrt(2) - 1/2*sqrt(6), -1/2*sqrt(6) + 1/2*sqrt(2), -1/2*sqrt(2) + 1/2*sqrt(6), 1/2*sqrt(2) + 1/2*sqrt(6)}');
    eq('P2.14 degree-6 even power composite', 'solve(x^6 - 4*x^3 + 1 = 0, x)', '{(-sqrt(3) + 2)^(1/3), (sqrt(3) + 2)^(1/3)}');
    eq('P2.15 shifted biquadratic (x+1)^4 - 2*(x+1)^2 - 1 = 0', 'solve((x + 1)^4 - 2*(x + 1)^2 - 1 = 0, x)', '{-sqrt(sqrt(2) + 1) - 1, sqrt(sqrt(2) + 1) - 1}');
    eq('P2.16 nested quadratic composite (x^2+x)^2 - 4*(x^2+x) + 1 = 0', 'solve((x^2 + x)^2 - 4*(x^2 + x) + 1 = 0, x)', '{-sqrt(sqrt(3) + 9/4) - 1/2, -sqrt(-sqrt(3) + 9/4) - 1/2, sqrt(-sqrt(3) + 9/4) - 1/2, sqrt(sqrt(3) + 9/4) - 1/2}');
    eq('P2.17 symmetric palindromic quartic', 'solve(x^4 - 4*x^3 + 5*x^2 - 4*x + 1 = 0, x)', '{-1/2*sqrt(5) + 3/2, 1/2*sqrt(5) + 3/2}');
    eq('P2.18 anti-symmetric reciprocal quartic', 'solve(x^4 - 2*x^3 - x^2 + 2*x + 1 = 0, x)', '{-1/2*sqrt(5) + 1/2, 1/2*sqrt(5) + 1/2}');
    eq('P2.19 scaled quasi-palindromic quartic (lam=-2)', 'solve(x^4 - 2*x^3 - 3*x^2 + 4*x + 4 = 0, x)', '{-1, 2}');

    // Nested radicals, multi-radicals, and grouped polynomial-coeff radicals
    eq('P2.20 nested radical sqrt(x+sqrt(x+2))=2', 'solve(sqrt(x + sqrt(x + 2)) = 2, x)', '{2}');
    eq('P2.21 nested radical sqrt(x+sqrt(2*x-1))=sqrt(2)', 'solve(sqrt(x + sqrt(2*x - 1)) = sqrt(2), x)', '{1}');
    eq('P2.22 two-radical sum sqrt(x+1)+sqrt(x-1)=3', 'solve(sqrt(x + 1) + sqrt(x - 1) = 3, x)', '{85/36}');
    eq('P2.23 two-radical difference sqrt(2*x+3)-sqrt(x+1)=1', 'solve(sqrt(2*x + 3) - sqrt(x + 1) = 1, x)', '{-1, 3}');
    eq('P2.24 zero-RHS product radical (x-2)*sqrt(x+1)=0', 'solve((x - 2)*sqrt(x + 1) = 0, x)', '{-1, 2}');
    eq('P2.25 grouped radical (x+1)*sqrt(x+1)=8', 'solve(x*sqrt(x + 1) + sqrt(x + 1) = 8, x)', '{3}');

    // Nonlinear composed trigonometric, inverse-trig & hyperbolic equations
    eq('P2.26 user bug report solve(sin(x*x)=1)', 'solve(sin(x*x) = 1)', '{-1/2*sqrt(2)*sqrt(pi), 1/2*sqrt(2)*sqrt(pi)}');
    eq('P2.27 solve(sin(x*x)=1, x, all) general family', 'solve(sin(x*x) = 1, x, all)', '{-sqrt(2*pi*_k + 1/2*pi), sqrt(2*pi*_k + 1/2*pi)}');
    eq('P2.28 solve(sin(x^2)=1/2, x) two principal branches', 'solve(sin(x^2) = 1/2, x)', '{-1/6*sqrt(30)*sqrt(pi), -1/6*sqrt(6)*sqrt(pi), 1/6*sqrt(6)*sqrt(pi), 1/6*sqrt(30)*sqrt(pi)}');
    eq('P2.29 solve(sin(x^2)=1/2, x, all) two periodic families', 'solve(sin(x^2) = 1/2, x, all)', '{-sqrt(2*pi*_k + 1/6*pi), sqrt(2*pi*_k + 1/6*pi), -sqrt(2*pi*_k + 5/6*pi), sqrt(2*pi*_k + 5/6*pi)}');
    eq('P2.30 solve(cos(x^2)=1/2, x)', 'solve(cos(x^2) = 1/2, x)', '{-1/3*sqrt(15)*sqrt(pi), -1/3*sqrt(3)*sqrt(pi), 1/3*sqrt(3)*sqrt(pi), 1/3*sqrt(15)*sqrt(pi)}');
    eq('P2.31 solve(tan(x^2)=1, x)', 'solve(tan(x^2) = 1, x)', '{-1/2*sqrt(pi), 1/2*sqrt(pi)}');
    eq('P2.32 nonpositive inner arg solve(sin(-x^2)=1, x)', 'solve(sin(-x^2) = 1, x)', '{-1/2*sqrt(6)*sqrt(pi), 1/2*sqrt(6)*sqrt(pi)}');
    eq('P2.33 nonpositive inner arg solve(sin(-x^2)=1, x, all)', 'solve(sin(-x^2) = 1, x, all)', '{-sqrt(-2*pi*_k - 1/2*pi), sqrt(-2*pi*_k - 1/2*pi)}');
    eq('P2.34 strictly positive inner arg solve(cos(exp(x))=1, x)', 'solve(cos(exp(x)) = 1, x)', '{ln(2) + ln(pi)}');
    eq('P2.35 radical inner arg solve(sin(sqrt(x))=1/2, x)', 'solve(sin(sqrt(x)) = 1/2, x)', '{1/36*pi^2, 25/36*pi^2}');
    eq('P2.36 quadratic in sin(x^2): 2*sin(x^2)^2-sin(x^2)-1=0', 'solve(2*sin(x^2)^2 - sin(x^2) - 1 = 0, x)', '{-1/6*sqrt(66)*sqrt(pi), -1/6*sqrt(42)*sqrt(pi), -1/2*sqrt(2)*sqrt(pi), 1/2*sqrt(2)*sqrt(pi), 1/6*sqrt(42)*sqrt(pi), 1/6*sqrt(66)*sqrt(pi)}');
    eq('P2.37 out-of-range composed trig solve(sin(x^2)=2, x)', 'solve(sin(x^2) = 2, x)', '{}');

    // Inverse-trig & hyperbolic / inverse-hyperbolic equations
    eq('P2.38 solve(asin(x^2-1)=pi/6, x)', 'solve(asin(x^2 - 1) = pi/6, x)', '{-1/2*sqrt(6), 1/2*sqrt(6)}');
    eq('P2.39 solve(acos(2*x-1)=pi/3, x)', 'solve(acos(2*x - 1) = pi/3, x)', '{3/4}');
    eq('P2.40 solve(atan(x^2)=pi/4, x)', 'solve(atan(x^2) = pi/4, x)', '{-1, 1}');
    eq('P2.41 out-of-range asin(x)=2 empty', 'solve(asin(x) = 2, x)', '{}');
    eq('P2.42 solve(sinh(x^2-1)=0, x)', 'solve(sinh(x^2 - 1) = 0, x)', '{-1, 1}');
    eq('P2.43 solve(cosh(x)=2, x)', 'solve(cosh(x) = 2, x)', '{-acosh(2), acosh(2)}');
    eq('P2.44 out-of-range cosh(x)=1/2 empty', 'solve(cosh(x) = 1/2, x)', '{}');
    eq('P2.45 solve(tanh(2*x)=1/2, x)', 'solve(tanh(2*x) = 1/2, x)', '{1/2*atanh(1/2)}');
    eq('P2.46 inverse hyperbolic [asinh, acosh, atanh]', '[solve(asinh(x) = 1, x), solve(acosh(x) = 1, x), solve(atanh(x) = 1, x)]', '[{sinh(1)}, {cosh(1)}, {tanh(1)}]');
  }

  // =========================================================================
  // 5. Phase-3 Bugfixes: Improper, Divergent-Pole & Parity-Symmetric Definite Integrals
  // =========================================================================
  out('--- [5/6] Improper, Divergent-Pole & Parity-Symmetric Definite Integrals ---');
  {
    // Bug 1: Interior pole splitting & divergent Lebesgue/Riemann definite integrals -> undef / oo / -oo
    eq('P3.01 user bug 1 integrate(1/x, x, -1, 1) -> undef', 'integrate(1/x, x, -1, 1)', 'undef');
    eq('P3.02 reversed bounds integrate(1/x, x, 1, -1) -> undef', 'integrate(1/x, x, 1, -1)', 'undef');
    eq('P3.03 one-sided divergent integrate(1/x, x, 0, 1) -> oo', 'integrate(1/x, x, 0, 1)', 'oo');
    eq('P3.04 negative one-sided divergent integrate(1/x, x, -1, 0) -> -oo', 'integrate(1/x, x, -1, 0)', '-oo');
    eq('P3.05 even-order interior pole integrate(1/x^2, x, -1, 1) -> oo', 'integrate(1/x^2, x, -1, 1)', 'oo');
    eq('P3.06 trig interior pole integrate(tan(x), x, 0, pi) -> undef', 'integrate(tan(x), x, 0, pi)', 'undef');
    eq('P3.07 shifted interior pole integrate(1/(x - 1), x, 0, 2) -> undef', 'integrate(1/(x - 1), x, 0, 2)', 'undef');
    eq('P3.08 rational interior pole integrate(1/(x^2 - 1), x, 0, 2) -> undef', 'integrate(1/(x^2 - 1), x, 0, 2)', 'undef');
    eq('P3.09 reciprocal cos interior pole integrate(1/cos(x), x, 0, pi) -> undef', 'integrate(1/cos(x), x, 0, pi)', 'undef');
    eq('P3.10 even-order trig pole integrate(sec(x)^2, x, 0, pi) -> oo', 'integrate(sec(x)^2, x, 0, pi)', 'oo');

    // Bug 2: Odd-symmetry definite integrals on finite intervals [a, b] around midpoint (a+b)/2
    eq('P3.11 user bug 2 integrate(sin(x)/(1+x*x), x, -1, 1) -> 0', 'integrate(sin(x)/(1+x*x), x, -1, 1)', '0');
    eq('P3.12 symbolic symmetric bounds integrate(sin(x)/(1+x^2), x, -a, a) -> 0', 'integrate(sin(x)/(1+x^2), x, -a, a)', '0');
    eq('P3.13 non-elementary odd integrand integrate(x*exp(-x^2), x, -2, 2) -> 0', 'integrate(x*exp(-x^2), x, -2, 2)', '0');
    eq('P3.14 midpoint-odd trig integrate(cos(x)/(2 + sin(x)^2), x, 0, pi) -> 0', 'integrate(cos(x)/(2 + sin(x)^2), x, 0, pi)', '0');
    eq('P3.15 log-odd integrand integrate(ln(sqrt(1 + x^2) + x), x, -2, 2) -> 0', 'integrate(ln(sqrt(1 + x^2) + x), x, -2, 2)', '0');
    eq('P3.16 L1-integrable endpoint-singular odd integrate(sin(x)/sqrt(1 - x^2), x, -1, 1) -> 0', 'integrate(sin(x)/sqrt(1 - x^2), x, -1, 1)', '0');
    eq('P3.17 infinite-bound odd integral without antiderivative stays unevaluated', 'integrate(sin(x)/(1 + x^2), x, -oo, oo)', 'integrate(sin(x)/(1 + x^2), x, -oo, oo)');
    eq('P3.18 odd integrand with interior poles integrate(x/(x^2 - 1/4), x, -1, 1) -> undef', 'integrate(x/(x^2 - 1/4), x, -1, 1)', 'undef');

    // Bug 3: Convergent endpoint-singular improper integrals via one-sided limits
    eq('P3.19 user bug 3 integrate(ln(x), x, 0, 1) -> -1', 'integrate(ln(x), x, 0, 1)', '-1');
    eq('P3.20 reversed bounds integrate(ln(x), x, 1, 0) -> 1', 'integrate(ln(x), x, 1, 0)', '1');
    eq('P3.21 power-log improper [x*ln(x), sqrt(x)*ln(x), ln(x)/sqrt(x)] on [0,1]', '[integrate(x*ln(x), x, 0, 1), integrate(sqrt(x)*ln(x), x, 0, 1), integrate(ln(x)/sqrt(x), x, 0, 1)]', '[-1/4, -4/9, -4]');
    eq('P3.22 endpoint radical & upper-log improper [1/sqrt(x), 1/sqrt(1-x), ln(1-x)]', '[integrate(1/sqrt(x), x, 0, 4), integrate(1/sqrt(1 - x), x, 0, 1), integrate(ln(1 - x), x, 0, 1)]', '[4, 2, -1]');
    eq('P3.23 approx(integrate(1/x, x, -1, 1)) & approx(integrate(1/x, x, 0, 1)) preserve undef/oo', '[approx(integrate(1/x, x, -1, 1)), approx(integrate(1/x, x, 0, 1))]', '[undef, oo]');
  }

  // =========================================================================
  // 6. Code Review Regression Suite (ENG-01..ENG-04, MATH-01..MATH-08)
  // =========================================================================
  out('--- [6/7] Code Review Regression Suite (ENG-01..04, MATH-01..08) ---');
  {
    // ENG-01: Arbitrary-depth (3D/4D+) stack-safe container mapping for special functions
    eq('CR.ENG01.1 3D sinh container', 'sinh({{{0, x}}, {{0, -x}}})', '{{{0, sinh(x)}}, {{0, -sinh(x)}}}');
    eq('CR.ENG01.2 3D floor container', 'floor([[[1/2, 3/2]], [[5/2, 7/2]]])', '[[[0, 1]], [[2, 3]]]');
    eq('CR.ENG01.3 3D factorial container', '({{{1, 2}}, {{3, 4}}})!', '{{{1, 2}}, {{6, 24}}}');
    eq('CR.ENG01.4 4D ceil container', 'ceil([[[[1/3, -1/3]]]])', '[[[[1, 0]]]]');
    expectErr('CR.ENG01.5 3D container error unwinds cleanly', '({{{1, -2}}, {{3, 4}}})!', '阶乘参数必须是非负整数');
    eq('CR.ENG01.6 post-error container state clean', 'sinh([[0, x], [-x, 0]])', '[[0, sinh(x)], [-sinh(x), 0]]');

    // ENG-02: Dummy-variable shadowing against global assume(...)
    s.ask('forget()');
    s.ask('assume(x > 0, t < 0)');
    eq('CR.ENG02.1 definite integrate shadows assume(x>0)', 'integrate(abs(x)*sin(x), x, -1, 1)', '0');
    eq('CR.ENG02.1b definite integrate sqrt(x^2) on [-2,-1] not collapsed to -3/2', 'integrate(sqrt(x^2), x, -2, -1)', 'integrate(sqrt(x^2), x, -2, -1)');
    eq('CR.ENG02.2 approx(integrate) shadows assume(x>0)', 'approx(integrate(abs(x), x, -2, -1))', '1.5');
    eq('CR.ENG02.3 limit at negative point shadows assume(x>0)', 'limit(abs(x)/x, x, -2)', '-1');
    expectErr('CR.ENG02.4 two-sided limit at 0 shadows assume(x>0)', 'limit(abs(x)/x, x, 0)', '极限无法求值');
    eqZero('CR.ENG02.5 series at x=-2 shadows assume(x>0)', 'expand(series(abs(x), x=-2, 2) - (-x))');
    eq('CR.ENG02.6 diff at point x=-2 shadows assume(x>0)', 'diff(abs(x), x=-2)', '-1');
    eq('CR.ENG02.7 sum shadows assume(x>0)', 'sum(abs(x), x, -2, 2)', '6');
    eq('CR.ENG02.8 prod shadows assume(x>0)', 'prod(abs(x) + 1, x, -1, 1)', '4');
    eq('CR.ENG02.9 makelist shadows assume(x>0)', 'makelist(abs(x), x, -1, 1)', '{1, 0, 1}');
    eq('CR.ENG02.10 laplace shadows assume(t<0)', 'laplace(abs(t), t, s)', '1/s^2');
    eq('CR.ENG02.11 outer assume(x>0) preserved after calls', 'abs(x)', 'x');
    s.ask('forget()');

    // ENG-03: Custom function hygiene on free output vars of laplace / ilaplace / charpoly
    s.ask('g_lp(a) = laplace(cos(a*t), t, s)');
    eq('CR.ENG03.1 g_lp(s) no __bv leak', 'g_lp(s)', '1/(2*s)');
    eq('CR.ENG03.2 g_lp(2*s) no __bv leak', 'g_lp(2*s)', '1/(5*s)');
    s.ask('g_lp2(a) = laplace(e^(a*t), t, s)');
    eq('CR.ENG03.3 g_lp2(2*s) no __bv leak', 'g_lp2(2*s)', '-1/s');
    const glpPole = s.ask('g_lp2(s)');
    check('CR.ENG03.4 g_lp2(s) pole has no __bv leak', !glpPole.res.includes('__bv'), glpPole.res);
    s.ask('p_ilp(a) = ilaplace(1/(s - a), s, t)');
    eq('CR.ENG03.5 ilaplace output var collision p_ilp(t)', 'p_ilp(t)', 'e^(t^2)');
    s.ask('h_cp(a) = charpoly([[a, 1], [0, 2]], x)');
    eq('CR.ENG03.6 charpoly output var collision h_cp(x)', 'h_cp(x)', '0');
    eqZero('CR.ENG03.7 charpoly h_cp(x + 1)', 'h_cp(x + 1) - (2 - x)');
    s.ask('q_lp(a, s) = laplace(sin(a*t), t, s)');
    eqZero('CR.ENG03.8 laplace output var as param q_lp(3, s + 1)', 'q_lp(3, s + 1) - 3/((s + 1)^2 + 9)');
    s.ask('purge(g_lp)'); s.ask('purge(g_lp2)'); s.ask('purge(p_ilp)'); s.ask('purge(h_cp)'); s.ask('purge(q_lp)');

    // ENG-04: LaTeX relational operators \le, \ge, \ne, =
    const rIneqTex = s.ask('solve(x^2 - 5*x + 6 >= 0)');
    const dIneqTex = s.renderTex(rIneqTex.tex);
    check('CR.ENG04.1 LaTeX emits \\le and \\ge and renders', rIneqTex.tex.includes('\\le') && rIneqTex.tex.includes('\\ge') && !rIneqTex.tex.includes('<=') && !rIneqTex.tex.includes('>=') && dIneqTex.rtErr === '' && dIneqTex.stamps > 0, rIneqTex.tex);
    const rNeTex = s.ask('hold(x != 0)');
    const dNeTex = s.renderTex(rNeTex.tex);
    check('CR.ENG04.2 LaTeX emits \\ne and renders', rNeTex.tex.includes('\\ne') && !rNeTex.tex.includes('!=') && dNeTex.rtErr === '' && dNeTex.stamps > 0, rNeTex.tex);
    const rEqTex = s.ask('hold(x == 1)');
    const dEqTex = s.renderTex(rEqTex.tex);
    check('CR.ENG04.3 LaTeX emits = for == and renders', !rEqTex.tex.includes('==') && rEqTex.tex.includes('=') && dEqTex.rtErr === '' && dEqTex.stamps > 0, rEqTex.tex);

    // MATH-01: Incomparable constant bound (sentinel 99) never implies x > 0 or x > 1
    s.ask('forget()');
    s.ask('assume(x > sin(1/1000000) - 1/1000000)');
    eq('CR.MATH01.1 sgn(x) stays symbolic under negative-bound incomparable expr', 'sgn(x)', 'sgn(x)');
    eq('CR.MATH01.2 abs(x) stays symbolic under negative-bound incomparable expr', 'abs(x)', 'abs(x)');
    s.ask('forget()');
    s.ask('assume(x > 1 + sin(1/1000000) - 1/1000000)');
    eq('CR.MATH01.3 sgn(ln(x)) stays symbolic under <1 incomparable expr', 'sgn(ln(x))', 'sgn(ln(x))');
    s.ask('forget()');

    // MATH-02: Pre-cancellation zero-denominator poles excluded in real inequality solver
    eq('CR.MATH02.1 solve(abs(x)/x > 0, x) excludes 0', 'solve(abs(x)/x > 0, x)', '{x > 0}');
    eq('CR.MATH02.2 solve((x - 1)/(x^2 - 1) >= 0, x) excludes x=1', 'solve((x - 1)/(x^2 - 1) >= 0, x)', '{-1 < x < 1, x > 1}');
    eq('CR.MATH02.3 solve(x/x > 0, x) excludes x=0', 'solve(x/x > 0, x)', '{x < 0, x > 0}');
    eq('CR.MATH02.4 1-arg solve(x/x > 0) infers x and excludes 0', 'solve(x/x > 0)', '{x < 0, x > 0}');
    eq('CR.MATH02.5 negative power solve(x^(-1)*x > 0, x) excludes 0', 'solve(x^(-1)*x > 0, x)', '{x < 0, x > 0}');

    // MATH-03: Forward/inverse Laplace target variable collision error (S2-03)
    expectErr('CR.MATH03.1 laplace(t*cos(s*t), t, s) target var collision error', 'laplace(t * cos(s*t), t, s)', 'laplace 的变量无效', 'Invalid laplace variable');
    expectErr('CR.MATH03.2 laplace(cos(s*t), t, s) target var collision error', 'laplace(cos(s*t), t, s)', 'laplace 的变量无效', 'Invalid laplace variable');
    expectErr('CR.MATH03.3 laplace(e^(s*t), t, s) target var collision error', 'laplace(e^(s*t), t, s)', 'laplace 的变量无效', 'Invalid laplace variable');
    expectErr('CR.MATH03.4 ilaplace(1/(s - t), s, t) target var collision error', 'ilaplace(1/(s - t), s, t)', 'ilaplace 的变量无效', 'Invalid ilaplace variable');

    // MATH-04: Numeric tolerance partial-pivoting nullspace for 3x3+ irreducible eigenvects
    function verifyNumericEigenvects(tag, matStr, expectedCount) {
      s.ask(`NM = ${matStr}`);
      const ev = s.ask('NEV = eigenvects(NM)');
      const cnt = Number(s.ask('length(NEV)').res);
      let okAll = cnt === expectedCount;
      for (let i = 1; i <= cnt; i++) {
        const vcnt = Number(s.ask(`length(NEV[${i}][3])`).res);
        if (vcnt < 1) { okAll = false; continue; }
        for (let j = 1; j <= vcnt; j++) {
          s.ask(`NRV = approx(NM * NEV[${i}][3][${j}] - NEV[${i}][1] * NEV[${i}][3][${j}])`);
          const dim = Number(s.ask('length(NRV)').res);
          let vnorm = 0;
          for (let d = 1; d <= dim; d++) {
            const re = Number(s.ask(`approx(re(NRV[${d}]))`).res);
            const im = Number(s.ask(`approx(im(NRV[${d}]))`).res);
            const vr = Number(s.ask(`approx(re(NEV[${i}][3][${j}][${d}]))`).res);
            const vi = Number(s.ask(`approx(im(NEV[${i}][3][${j}][${d}]))`).res);
            vnorm += vr * vr + vi * vi;
            if (!Number.isFinite(re) || !Number.isFinite(im) || Math.hypot(re, im) > 1e-6) okAll = false;
          }
          if (!(vnorm > 1e-10)) okAll = false;
          s.ask('purge(NRV)');
        }
      }
      check(tag, okAll, ev.res);
      s.ask('purge(NM)'); s.ask('purge(NEV)');
    }
    verifyNumericEigenvects('CR.MATH04.1 symmetric 3x3 irreducible integer eigenvects', '[[1, 2, 0], [2, 2, 1], [0, 1, 3]]', 3);
    verifyNumericEigenvects('CR.MATH04.2 companion 3x3 complex-float eigenvects', '[[0, 1, 0], [0, 0, 1], [1, 1, 0]]', 3);

    // MATH-05: ilaplace on combined half-integer power sums
    eqZero('CR.MATH05.1 round-trip sqrt(t) + 1/sqrt(t)', 'expand(ilaplace(laplace(sqrt(t) + 1/sqrt(t), t, s), s, t) - (sqrt(t) + 1/sqrt(t)))');
    eqZero('CR.MATH05.2 round-trip t + sqrt(t)', 'expand(ilaplace(laplace(t + sqrt(t), t, s), s, t) - (t + sqrt(t)))');
    eqZero('CR.MATH05.3 ilaplace((2*s + 1)/s^(3/2))', 'expand(ilaplace((2*s + 1)/s^(3/2), s, t) - (2/(sqrt(pi)*sqrt(t)) + 2*sqrt(t)/sqrt(pi)))');
    eqZero('CR.MATH05.4 round-trip cos(t) + 1/sqrt(t)', 'expand(ilaplace(laplace(cos(t) + 1/sqrt(t), t, s), s, t) - (cos(t) + 1/sqrt(t)))');

    // MATH-06: cosh(acosh(u)) & tanh(atanh(u)) guard when u is provably out of real domain
    const thOut1 = s.ask('tanh(atanh(x^2 + 2))');
    check('CR.MATH06.1 tanh(atanh(x^2+2)) does not collapse', thOut1.res.includes('atanh') && thOut1.res !== 'x^2 + 2', thOut1.res);
    const thOut2 = s.ask('tanh(atanh(-x^2 - 2))');
    check('CR.MATH06.2 tanh(atanh(-x^2-2)) does not collapse', thOut2.res.includes('atanh') && thOut2.res !== '-x^2 - 2', thOut2.res);
    const chOut1 = s.ask('cosh(acosh(1/2 - x^2))');
    check('CR.MATH06.3 cosh(acosh(1/2-x^2)) does not collapse', chOut1.res.includes('acosh'), chOut1.res);

    // MATH-07: Principal-period composed trig boundaries & negative half-period
    eq('CR.MATH07.1 solve(cos(x^2)=1, x)', 'solve(cos(x^2) = 1, x)', '{-sqrt(2)*sqrt(pi), 0, sqrt(2)*sqrt(pi)}');
    eq('CR.MATH07.2 solve(tan(x^2)=0, x)', 'solve(tan(x^2) = 0, x)', '{-sqrt(pi), 0, sqrt(pi)}');
    eq('CR.MATH07.3 solve(sin(x^2 - 4)=0, x)', 'solve(sin(x^2 - 4) = 0, x)', '{-sqrt(pi + 4), -2, -sqrt(-pi + 4), sqrt(-pi + 4), 2, sqrt(pi + 4)}');

    // MATH-08: Large transcendental bounds (>1e14) in integer-domain assume
    s.ask('forget()');
    const lgAs = s.ask('assume(n, integer, n > 10^20 + pi)');
    check('CR.MATH08.1 integer assume > 10^20 + pi accepted', !lgAs.res.startsWith('错误：'), lgAs.res);
    eq('CR.MATH08.2 sgn(n) == 1 & sin(n*pi) == 0 under large integer bound', '[sgn(n), sin(n*pi)]', '[1, 0]');
    s.ask('forget()');
  }

  // =========================================================================
  // 7. 2D LaTeX & reSTeX Rendering Zero-Error Contract
  // =========================================================================
  out('--- [7/7] 2D LaTeX & reSTeX Rendering Checks ---');
  {
    const renderSamples = [
      'rref([[1, 2, -1], [2, 4, 0]])',
      'solve((x - 1)^2 * (x + 2) <= 0)',
      'solve(abs(2*x - 1) < 3)',
      'solve(x^2 + 1 < 0)',
      '(n + 1)! + sinh(x) + cosh(x)',
      'gamma(5/2) + floor(x) + ceil(x)',
      'Solve({x^2 - y^2 = 2, x*y = 1})',
      'solve(sin(x*x) = 1)',
      'solve(sin(x*x) = 1, x, all)',
      'integrate(1/x, x, -1, 1)',
      'integrate(sin(x)/(1 + x*x), x, -1, 1)',
      'integrate(ln(x), x, 0, 1)',
    ];
    for (let i = 0; i < renderSamples.length; i++) {
      const expr = renderSamples[i];
      const r = s.ask(expr);
      const d = s.renderTex(r.tex);
      check(
        `R.${i + 1} 2D render ${expr}`,
        r.tex.length > 0 && r.rtErr === '' && d.rtErr === '' && d.stamps > 0,
        `tex=${JSON.stringify(r.tex)}, rtErr=${JSON.stringify(d.rtErr)}, stamps=${d.stamps}`
      );
    }
  }

  out(`================================================================`);
  out(`Summary: ${passed} passed, ${failed} failed (total ${passed + failed})`);
  if (failed > 0) {
    process.exit(1);
  }
  out('VERIFY_GEMINI_245_ALL_PASS');
})().catch(e => {
  out('FATAL: ' + (e && e.stack ? e.stack : e));
  process.exit(1);
});
