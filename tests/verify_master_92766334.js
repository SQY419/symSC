// Master End-to-End Acceptance Suite for Commit 92766334 (Waves 0 -> 4)
// Usage:
//   NODE_PATH=tests/node_modules node tests/verify_master_92766334.js [symSC.sb3]

'use strict';

const fs = require('fs');
const path = require('path');
const cp = require('child_process');
const perf = globalThis.performance;
const VM = require('scratch-vm');
const scratchParser = require('scratch-parser');

console.log = () => {};
console.warn = () => {};
console.error = () => {};

const out = s => process.stdout.write(s + '\n');
const repoRoot = path.resolve(__dirname, '..');
const sb3Path = process.argv[2]
  ? path.resolve(process.cwd(), process.argv[2])
  : path.join(repoRoot, 'symSC.sb3');

function parseGsList(filePath, name) {
  const txt = fs.readFileSync(filePath, 'utf8');
  const re = new RegExp(`\\blist\\s+${name}\\s*=\\s*\\[`);
  const m = re.exec(txt);
  if (!m) throw new Error(`Cannot locate list ${name} in ${filePath}`);
  let i = m.index + m[0].length - 1;
  let inStr = false;
  let esc = false;
  let depth = 0;
  let end = -1;
  for (; i < txt.length; i++) {
    const ch = txt[i];
    if (inStr) {
      if (esc) esc = false;
      else if (ch === '\\') esc = true;
      else if (ch === '"') inStr = false;
    } else {
      if (ch === '"') inStr = true;
      else if (ch === '[') depth++;
      else if (ch === ']') {
        depth--;
        if (depth === 0) {
          end = i + 1;
          break;
        }
      }
    }
  }
  if (end < 0) throw new Error(`Unterminated list ${name} in ${filePath}`);
  return JSON.parse(txt.slice(m.index + m[0].length - 1, end));
}

function checkSb3Schema(filePath) {
  return new Promise((resolve, reject) => {
    const buf = fs.readFileSync(filePath);
    scratchParser(buf, false, (err, res) => {
      if (err) return reject(new Error(`scratch-parser error: ${err}`));
      const proj = res[0];
      for (const t of proj.targets) {
        let phase = 0;
        for (const [id, b] of Object.entries(t.blocks || {})) {
          if (!b || typeof b !== 'object' || Array.isArray(b)) continue;
          const p = b.opcode === 'procedures_prototype' ? 0
            : b.opcode === 'procedures_definition' ? 1 : 2;
          if (p < phase) {
            return reject(new Error(`Block order invariant violated: target=${t.name} block=${id} opcode=${b.opcode}`));
          }
          phase = p;
        }
      }
      resolve(proj);
    });
  });
}

function parseComplexFloat(s) {
  const txt = String(s).replace(/\s+/g, '');
  if (/^-?\d+(?:\.\d+)?(?:e[+-]?\d+)?$/i.test(txt)) {
    return { re: Number(txt), im: 0 };
  }
  if (/^-?\d*(?:\.\d+)?(?:e[+-]?\d+)?\*?i$/i.test(txt)) {
    const coeff = txt.replace(/\*?i$/i, '');
    if (coeff === '' || coeff === '+') return { re: 0, im: 1 };
    if (coeff === '-') return { re: 0, im: -1 };
    return { re: 0, im: Number(coeff) };
  }
  const m = txt.match(/^(-?\d+(?:\.\d+)?(?:e[+-]?\d+)?)([+-](?:\d+(?:\.\d+)?(?:e[+-]?\d+)?)?)\*?i$/i);
  if (!m) return null;
  const re = Number(m[1]);
  let imStr = m[2];
  if (imStr === '+') imStr = '1';
  else if (imStr === '-') imStr = '-1';
  return { re, im: Number(imStr) };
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
  const set = (name, val) => {
    let v = sv(name);
    if (!v) v = stage.lookupOrCreateVariable(name, '');
    v.value = val;
  };
  const get = name => { const v = sv(name); return v ? v.value : undefined; };
  const start = name => rt.startHats('event_whenbroadcastreceived', { BROADCAST_OPTION: name });

  const uiDefault = getVar(stage, 'ui_default');
  if (uiDefault) uiDefault.value = 0;
  vm.greenFlag();
  for (let i = 0; i < 300; i++) rt._step();
  const uiMode = getVar(stage, 'ui_mode');
  if (uiMode && Number(uiMode.value) === 1) uiMode.value = 0;

  function ask(expr, maxSteps = 400000) {
    const termList = getVar(stage, 'term_lines');
    const mathList = getVar(stage, 'term_math');
    const labelList = getVar(stage, 'term_labels');
    const termBefore = termList ? termList.value.length : 0;
    const mathBefore = mathList ? mathList.value.length : 0;
    const labelBefore = labelList ? labelList.value.length : 0;
    set('ui_input', expr);
    set('ui_done', 0);
    set('cas_tex', '');
    set('ui_result_tex', '');
    const t0 = perf.now();
    start('compute');
    let steps = 0;
    while (steps < maxSteps && Number(get('ui_done')) !== 1) {
      rt._step();
      steps++;
    }
    const ms = perf.now() - t0;
    for (let i = 0; i < 16; i++) rt._step();
    const res = String(get('cas_result') ?? get('ui_result') ?? '');
    const tex = String(get('ui_result_tex') || get('cas_tex') || '');
    const errEn = String(get('ui_error_en') ?? '');
    const rtErr = String(getVar(printer, 'rt_err')?.value ?? '');
    const noticeZh = String(get('ui_notice_zh') ?? '');
    const noticeEn = String(get('ui_notice_en') ?? '');
    const addedTerm = termList ? termList.value.slice(termBefore).map(String) : [];
    const addedMath = mathList ? mathList.value.slice(mathBefore).map(String) : [];
    const addedLabels = labelList ? labelList.value.slice(labelBefore).map(String) : [];
    return {
      res, tex, errEn, rtErr, ms, steps,
      timedOut: Number(get('ui_done')) !== 1,
      noticeZh, noticeEn, addedTerm, addedMath, addedLabels,
    };
  }

  function renderTex(tex) {
    set('ui_req_tex', tex);
    set('ui_req_x', -200);
    set('ui_req_y', 100);
    set('ui_req_size', 22);
    set('ui_req_style', 2);
    set('ui_req_maxw', 420);
    set('ui_req_maxh', 120);
    start('ui_erase_pen');
    for (let i = 0; i < 4; i++) rt._step();
    stamps.length = 0;
    start('ui_draw_formula');
    for (let i = 0; i < 45; i++) rt._step();
    const rtErr = String(getVar(printer, 'rt_err')?.value ?? '');
    const dbgVar = getVar(printer, 'restex_debug');
    const rec = dbgVar && Array.isArray(dbgVar.value) ? dbgVar.value.slice() : [];
    return { stamps: stamps.slice(), rtErr, rec };
  }

  function pressKey(key) {
    rt.startHats('event_whenkeypressed', { KEY_OPTION: key });
    for (let i = 0; i < 45; i++) rt._step();
  }

  function reboot() {
    vm.greenFlag();
    for (let i = 0; i < 300; i++) rt._step();
    if (uiMode && Number(uiMode.value) === 1) uiMode.value = 0;
  }

  return { vm, rt, stage, main, printer, getVar, get, ask, renderTex, pressKey, reboot };
}

(async () => {
  let passed = 0;
  let failed = 0;
  function check(id, cond, detail = '') {
    if (cond) {
      passed++;
    } else {
      failed++;
      out(`[FAIL] ${id}${detail ? ' -> ' + detail : ''}`);
    }
  }

  // =========================================================================
  // Wave 0: Size Budget, Schema, Static Tables & Init Hygiene
  // =========================================================================
  out('--- [Wave 0] Capacity, Schema, Table Alignment & VM Hygiene ---');
  {
    const sbBytes = fs.statSync(sb3Path).size;
    const pjBytes = Number(cp.execFileSync('python3', [
      '-c', 'import zipfile,sys; z=zipfile.ZipFile(sys.argv[1]); print(z.getinfo("project.json").file_size)',
      sb3Path,
    ], { encoding: 'utf8' }).trim());

    check('W0.01 symSC.sb3 <= 1,300,000 B', sbBytes <= 1300000, `${sbBytes} B`);
    check('W0.02 project.json <= 10,800,000 B', pjBytes <= 10800000, `${pjBytes} B`);

    let parserOk = false;
    let parserErr = '';
    try {
      await checkSb3Schema(sb3Path);
      parserOk = true;
    } catch (e) {
      parserErr = e.message;
    }
    check('W0.03 scratch-parser 0 errors & protos < defs < others', parserOk, parserErr);

    const mainGs = path.join(repoRoot, 'main.gs');
    const apiGs = path.join(repoRoot, 'lib', 'api.gs');
    const ez = parseGsList(mainGs, 'err_zh');
    const ee = parseGsList(mainGs, 'err_en');
    const ef = parseGsList(mainGs, 'err_fn');
    check('W0.04a err_zh/err_en/err_fn equal length', ez.length === ee.length && ee.length === ef.length && ez.length > 0,
      `zh=${ez.length} en=${ee.length} fn=${ef.length}`);

    const hn = parseGsList(apiGs, 'help_names');
    const hu = parseGsList(apiGs, 'help_usage');
    const hd = parseGsList(apiGs, 'help_desc');
    const apiSrc = fs.readFileSync(apiGs, 'utf8');
    const hasSummaryKeys = ['euler_gamma', 'rootOf', 'ans', 'assume', 'laplace', 'eigenvects'].every(k => apiSrc.includes(k));
    check('W0.04b help_names/help_usage/help_desc aligned & HELP_SUMMARY_TXT complete',
      hn.length === hu.length && hu.length === hd.length && hasSummaryKeys,
      `names=${hn.length} usage=${hu.length} desc=${hd.length}`);
  }

  const s = await createSession(sb3Path);

  function eq(id, expr, expected) {
    const r = s.ask(expr);
    check(id, !r.timedOut && r.res === expected && r.rtErr === '',
      `expr=${expr} got=${JSON.stringify(r.res)} expected=${JSON.stringify(expected)} rtErr=${JSON.stringify(r.rtErr)}`);
    return r;
  }

  function eqZero(id, diffExpr) {
    const r = s.ask(`simplify(${diffExpr})`);
    check(id, !r.timedOut && r.res === '0' && r.rtErr === '',
      `simplify(${diffExpr}) => ${JSON.stringify(r.res)}`);
    return r;
  }

  function expectErr(id, expr, zhSub, enExact) {
    const r = s.ask(expr);
    const ok = !r.timedOut && r.res.startsWith('错误：') && (!zhSub || r.res.includes(zhSub))
      && (!enExact || r.errEn === enExact) && r.errEn.length > 0 && !r.errEn.includes('?');
    check(id, ok, `expr=${expr} got=${JSON.stringify(r.res)} errEn=${JSON.stringify(r.errEn)}`);
    return r;
  }

  {
    // W0.05 Green-flag reboot clears defs, user funcs, assumptions & out_hist
    s.ask('leak_v = 999');
    s.ask('leak_f(x) = x^2 + 1');
    s.ask('assume(leak_a > 0)');
    s.reboot();
    expectErr('W0.05d reboot clears out_hist (ans() empty error)', 'ans()');
    eq('W0.05a reboot clears user var', 'leak_v + 1', 'leak_v + 1');
    eq('W0.05b reboot clears user func', 'leak_f(2)', 'leak_f(2)');
    eq('W0.05c reboot clears assumptions', 'assumptions()', '{}');

    // W0.06 VM hasx/same coverage on K.Vec/K.List/K.Psi
    eq('W0.06a diff on vector [x, x^2]', 'diff([x, x^2], x)', '[1, 2*x]');
    eq('W0.06b limit on vector [1/x + 1, 2/x + 3]', 'limit([1/x + 1, 2/x + 3], x, oo)', '[1, 3]');
    eq('W0.06c subst into Psi second arg nd_b', 'subst(Psi(x, n), n=2)', 'Psi(x, 2)');
    eq('W0.06d subst into Psi(1, n) reduces to -2*zeta(3)', 'subst(Psi(1, n), n=2)', '-2*zeta(3)');

    // W0.07 English error messages never fall back to '?'
    expectErr('W0.07a Psi(-1, 0) / Psi(1, -1) English error clean', 'Psi(1, -1)', 'Psi 的阶数', 'Psi order must be a non-negative integer');
    expectErr('W0.07b approx(zeta(1/2)) English error clean', 'approx(zeta(1/2))', 'zeta');
    eq('W0.07d zeta(-1) analytic continuation', 'zeta(-1)', '-1/12');
    expectErr('W0.07c charpoly var conflict English error clean', 'charpoly([[x, 1], [0, 2]])', 'charpoly 的变量与矩阵元素冲突', 'charpoly variable conflicts with matrix entries');
  }

  // =========================================================================
  // Wave 1: >4 Vars, >99 Exp, BigFrac, Q(sqrt(D)) Fast Pow & Core Fixes
  // =========================================================================
  out('--- [Wave 1] Multi-var/High-exp, BigFrac, Q(sqrt(D)) & Core Algebra ---');
  {
    eq('W1.01 M15-01b 5-var linear solve', 'solve({x1+x2+x3+x4+x5=15, x1-x2=1, x2-x3=1, x3-x4=1, x4-x5=1}, {x1,x2,x3,x4,x5})', '{5, 4, 3, 2, 1}');
    eq('W1.02 6-var linear solve', 'solve({x1+x2=3, x2+x3=5, x3+x4=7, x4+x5=9, x5+x6=11, x1+2*x6=13}, {x1,x2,x3,x4,x5,x6})', '{1, 2, 3, 4, 5, 6}');
    const gb6 = s.ask('groebner({x1-x2, x2-x3, x3-x4, x4-x5, x5-x6, x6-1}, {x1,x2,x3,x4,x5,x6})');
    check('W1.03 6-var groebner supported & accurate', !gb6.res.startsWith('错误：') && gb6.res.includes('x6 - 1') && gb6.res.includes('x1 - 1'), gb6.res);

    eq('W1.04 high-exp polynomial monomial & diff x^500', '[x^150 * x^200, diff(x^500, x)]', '[x^350, 500*x^499]');
    const e70 = s.ask('expand((x + 1)^70)');
    check('W1.05 expand((x+1)^70) succeeds beyond old MAX_EXP=64', !e70.res.startsWith('错误：') && e70.res.includes('x^70') && e70.res.includes('70*x^69'), e70.res.slice(0, 80));

    eq('W1.06 BigFrac Gamma(41/2) single fraction', 'Gamma(41/2)', '319830986772877770815625/1048576*sqrt(pi)');
    const gSum = s.ask('Gamma(41/2) + Gamma(39/2)');
    check('W1.07 BigFrac like-term sum merges single fraction',
      gSum.res === '336232575838153553934375/1048576*sqrt(pi)', gSum.res);
    eq('W1.08 BigFrac negative power reciprocal', '1/((10^20 + 1)/3)^2', '9/10000000000000000000200000000000000000001');

    s.ask('x = solve(1/x + x = 3)[1]');
    const rx40 = s.ask('x^40');
    check('W1.09 x=solve(1/x+x=3)[1]; x^40 exact & < 600ms',
      rx40.ms < 600 && rx40.res === '-23416728348467685/2*sqrt(5) + 52361396397820127/2',
      `ms=${rx40.ms.toFixed(1)} res=${rx40.res}`);
    s.ask('purge(x)');

    eq('W1.10 Q(sqrt(5)) pow 10 sum', '((3 - sqrt(5))/2)^10 + 1/(((3 - sqrt(5))/2)^10)', '15127');
    eq('W1.11 Q(sqrt(5)) pow 50 sum', '((3 - sqrt(5))/2)^50 + 1/(((3 - sqrt(5))/2)^50)', '792070839848372253127');
    const r100 = s.ask('((3 - sqrt(5))/2)^100 + 1/(((3 - sqrt(5))/2)^100)');
    check('W1.12 Q(sqrt(5)) pow 100 exact integer & < 2500ms',
      r100.ms < 2500 && r100.res === '627376215338105766356982006981782561278127',
      `ms=${r100.ms.toFixed(1)} res=${r100.res}`);

    const flE40 = s.ask('floor(e^40)');
    check('W1.13 T3-01 floor(e^40) no reentrancy crash', !flE40.timedOut && !flE40.res.startsWith('错误：'), flE40.res);
    const clPi30 = s.ask('ceil(pi^30)');
    check('W1.14 T3-01 ceil(pi^30) no reentrancy crash', !clPi30.timedOut && !clPi30.res.startsWith('错误：'), clPi30.res);
    eq('W1.15 T3-01 floor(10^15/3)', 'floor(10^15/3)', '333333333333333');

    s.ask('f_w1(a) = diff(a*x^2)');
    const rf = s.ask('f_w1(x)');
    check('W1.16 ENG-03/F-04 f(a)=diff(a*x^2); f(x) no __bv leak', rf.res === '2*x^2' && !rf.res.includes('__bv'), rf.res);
    s.ask('purge(f_w1)');

    s.ask('v_w1 = [3, 4]');
    eq('W1.17 M18-01 [1, 2]*v_w1 vector dot without bogus broadcast', '[1, 2]*v_w1', '11');
    s.ask('purge(v_w1)');

    const rM24 = s.ask('[2^x * 2^x]');
    check('W1.18 MATH-24 [2^x * 2^x] container simplified', rM24.res === '[2^(2*x)]' || rM24.res === '[4^x]', rM24.res);
  }

  // =========================================================================
  // Wave 2: assume Linkage, Inequality/Solve Fixes & halftan/integrate Loop
  // =========================================================================
  out('--- [Wave 2] Assume Linkage, Solve/Ineq & Halftan Integration ---');
  {
    // W2.01 F-05 apply_defs skips assume
    s.ask('forget()');
    s.ask('a_f05 = 2');
    const rAsBound = s.ask('assume(a_f05 > 0)');
    check('W2.01 F-05 assume(a_f05 > 0) not swallowed to {}', rAsBound.res !== '{}', rAsBound.res);
    s.ask('purge(a_f05)');
    s.ask('forget()');

    // W2.02 assume + reassignment auto-purge & terminal notice, cas_result clean
    s.ask('assume(x, integer)');
    eq('W2.02a assume(x, integer) registered', 'assumptions()', '{integer(x)}');
    const rAsg = s.ask('x = 7/2');
    const hasNotice = rAsg.noticeEn.includes('x') || rAsg.noticeZh.includes('x') ||
      rAsg.addedTerm.some(l => l.includes('prior assumptions') || l.includes('不再适用'));
    check('W2.02b x=7/2 keeps cas_result clean & emits notice', rAsg.res === 'x = 7/2' && hasNotice,
      `res=${JSON.stringify(rAsg.res)} noticeEn=${JSON.stringify(rAsg.noticeEn)} noticeZh=${JSON.stringify(rAsg.noticeZh)}`);
    eq('W2.02c x=7/2 auto-clears assumption on x', 'assumptions()', '{}');
    s.ask('purge(x)');

    // W2.03 purge(x) returns removed assumptions
    s.ask('assume(x > 0, y < 0)');
    eq('W2.03a purge(x) returns {x > 0}', 'purge(x)', '{x > 0}');
    eq('W2.03b assumptions() keeps {y < 0}', 'assumptions()', '{y < 0}');
    eq('W2.03c second purge(x) returns nil', 'purge(x)', 'nil');
    s.ask('forget()');

    // W2.04 F-08 exact offset sign & >1e14 / 10^400 bounds
    s.ask('assume(a > 1 + 1/10^12)');
    eq('W2.04a F-08 sgn(a - 1) under a > 1 + 1e-12', 'sgn(a - 1)', '1');
    eq('W2.04b F-08 sgn(a - (1 + 1e-11)) stays symbolic', 'sgn(a - (1 + 1/10^11))', 'sgn(a - 100000000001/100000000000)');
    s.ask('forget()');
    s.ask('assume(x > 10^400)');
    eq('W2.04c F-08 huge bound 10^400 sgn(x) == 1', 'sgn(x)', '1');
    s.ask('forget()');

    // W2.05 M17 parity implication & contradiction rejection
    s.ask('assume(k, even)');
    eq('W2.05a even implies integer & parity', '[sin(k*pi), cos(k*pi), (-1)^k, floor(k)]', '[0, 1, 1, k]');
    expectErr('W2.05b even + odd contradiction rejected', 'assume(k, odd)', '假设条件矛盾', 'Contradictory assumption');
    s.ask('forget()');
    s.ask('assume(n, integer)');
    expectErr('W2.05c integer in (0, 1) contradiction rejected', 'assume(n > 0, n < 1)', '假设条件矛盾', 'Contradictory assumption');
    s.ask('forget()');

    // W2.06 F-01 bound_push isolates solve/csolve from global assume
    s.ask('assume(x > 0)');
    eq('W2.06a F-01 solve(abs(x) = -1, x) -> {}', 'solve(abs(x) = -1, x)', '{}');
    const rAbsIneq = s.ask('solve(abs(x) < 2, x)');
    check('W2.06b F-01 solve(abs(x) < 2, x) includes (-2, 0] too', rAbsIneq.res === '{-2 < x < 2}', rAbsIneq.res);
    eq('W2.06c F-01 solve(x^2 = 4, x) keeps -2', 'solve(x^2 = 4, x)', '{-2, 2}');
    eq('W2.06d F-01 outer assume(x > 0) preserved', 'abs(x)', 'x');
    s.ask('forget()');

    // W2.07 F-03 higher-degree non-strict inequality keeps closed endpoints
    const rIneq3 = s.ask('solve(x^3 - 3*x + 1 >= 0, x)');
    check('W2.07a F-03 cubic >= 0 preserves <=/>= endpoints',
      !rIneq3.res.startsWith('错误：') && rIneq3.res.includes('<=') && rIneq3.res.includes('>=') && rIneq3.res.includes('rootOf('),
      rIneq3.res);
    eq('W2.07b F-03 quintic x^5 - x - 1 >= 0', 'solve(x^5 - x - 1 >= 0, x)', '{x >= rootOf([-1, -1, 0, 0, 0, 1], 1)}');

    // W2.08 M15-01a complex-coeff real solve
    eq('W2.08a M15-01a solve(i*x = i, x) -> {1}', 'solve(i*x = i, x)', '{1}');
    eq('W2.08b M15-01a solve((1 + i)*x = 2 + 2*i, x) -> {2}', 'solve((1 + i)*x = 2 + 2*i, x)', '{2}');
    eq('W2.08c M15-01a solve(i*x = 1, x) -> {}', 'solve(i*x = 1, x)', '{}');

    // W2.09 M19-04 radical extraneous root rejection
    eq('W2.09 M19-04 solve(sqrt(x + 1) = -1, x) -> {}', 'solve(sqrt(x + 1) = -1, x)', '{}');

    // W2.10 NEW-12 simplify(halftan(...))
    const rHt = s.ask('simplify(halftan(1/(1 + n^2*sin(x)^2)))');
    check('W2.10 NEW-12 simplify(halftan(1/(1+n^2*sin(x)^2))) fully combined',
      rHt.res === '(tan(1/2*x)^2 + 1)^2/(tan(1/2*x)^4 + (4*n^2 + 2)*tan(1/2*x)^2 + 1)' ||
      s.ask(`simplify((${rHt.res}) - (tan(1/2*x)^2 + 1)^2/(tan(1/2*x)^4 + (4*n^2 + 2)*tan(1/2*x)^2 + 1))`).res === '0',
      rHt.res);

    // W2.11 NEW-14 soft unevaluated does not leak simplify/halftan literal names
    const rSoft = s.ask('integrate(simplify(sin(x^2)), x)');
    check('W2.11 NEW-14 soft fallback uses evaluated inner arg',
      rSoft.res === 'integrate(sin(x^2), x)' && !rSoft.res.includes('simplify('), rSoft.res);

    // W2.12 NEW-13 Bioche trig rational integration + derivative back-check
    const rBio = s.ask('integrate(1/(1 + n^2*sin(x)^2), x)');
    const rBioChk = !rBio.res.includes('integrate(')
      ? Number(s.ask(`approx(subst(diff(${rBio.res}, x), n=2, x=0.4))`).res)
      : NaN;
    const bioTarget = 1 / (1 + 4 * Math.sin(0.4) ** 2);
    check('W2.12 NEW-13 integrate(1/(1+n^2*sin(x)^2), x) exact & deriv verified',
      !rBio.res.startsWith('错误：') && !rBio.res.includes('integrate(') && Number.isFinite(rBioChk) && Math.abs(rBioChk - bioTarget) < 1e-8,
      `res=${rBio.res} deriv@0.4=${rBioChk} target=${bioTarget}`);

    // W2.13 M15-03 half-angle biquadratic integration + derivative back-check
    const rHtInt = s.ask('integrate(simplify(halftan(1/(1 + n^2*sin(x)^2))), x)');
    const rHtChk = !rHtInt.res.includes('integrate(')
      ? Number(s.ask(`approx(subst(diff(${rHtInt.res}, x), n=2, x=0.4))`).res)
      : NaN;
    check('W2.13 M15-03 integrate(simplify(halftan(...)), x) exact & deriv verified',
      !rHtInt.res.startsWith('错误：') && !rHtInt.res.includes('integrate(') && !rHtInt.res.includes('halftan(') &&
      !rHtInt.res.includes('simplify(') && Number.isFinite(rHtChk) && Math.abs(rHtChk - bioTarget) < 1e-8,
      `res=${rHtInt.res} deriv@0.4=${rHtChk} target=${bioTarget}`);
  }

  // =========================================================================
  // Wave 3: rootOf Exact Algebraic Numbers & All Math/Engine Vuln Fixes
  // =========================================================================
  out('--- [Wave 3] rootOf & Calculus/Specfunc/Laplace/Linalg Fixes ---');
  {
    // W3.1 rootOf system
    eq('W3.01 rootOf primitive positive normalization', 'rootOf([-2, -2, 0, -2], 1)', 'rootOf([1, 1, 0, 1], 1)');
    eq('W3.02a rootOf linear reduction', 'rootOf([-6, 3], 1)', '2');
    eq('W3.02b rootOf quadratic real roots ordered ascending', '[rootOf([-2, 0, 1], 1), rootOf([-2, 0, 1], 2)]', '[-sqrt(2), sqrt(2)]');
    eq('W3.03 reducible cubic auto-reduces to factor root', 'rootOf([0, -1, 0, 1], 1)', '-1');
    eq('W3.04 solve(x^5 - x - 1 = 0, x) -> rootOf', 'solve(x^5 - x - 1 = 0, x)', '{rootOf([-1, -1, 0, 0, 0, 1], 1)}');

    const cs5 = s.ask('csolve(x^5 - x - 1 = 0, x)');
    check('W3.05 csolve(x^5 - x - 1 = 0, x) returns all 5 deterministic roots',
      cs5.res.includes('rootOf([-1, -1, 0, 0, 0, 1], 1)') && cs5.res.includes('rootOf([-1, -1, 0, 0, 0, 1], 5)') &&
      s.ask('length(csolve(x^5 - x - 1 = 0, x))').res === '5', cs5.res);

    s.ask('r_ro = rootOf([-1, -1, 0, 0, 0, 1], 1)');
    eqZero('W3.06 Q[alpha]/(P) r^5 - r - 1 == 0', 'r_ro^5 - r_ro - 1');
    eqZero('W3.07 Q[alpha]/(P) r^10 mod reduction', 'r_ro^10 - (r_ro^2 + 2*r_ro + 1)');
    eqZero('W3.08 Q[alpha]/(P) 1/r xgcd rationalization', '1/r_ro - (r_ro^4 - 1)');
    const invRm1 = s.ask('simplify(1/(r_ro - 1))');
    check('W3.09 Q[alpha]/(P) 1/(r - 1) rationalized & inverse identity',
      !invRm1.res.includes('/') || (s.ask('simplify((r_ro - 1)*(1/(r_ro - 1)) - 1)').res === '0' && !invRm1.res.includes('1/(r_ro - 1)')),
      invRm1.res);

    const apRo = Number(s.ask('approx(r_ro)').res);
    check('W3.10 approx(rootOf) 15-digit accuracy',
      Number.isFinite(apRo) && Math.abs(apRo ** 5 - apRo - 1) < 1e-11 && Math.abs(apRo - 1.1673039782614187) < 1e-11,
      String(apRo));
    eq('W3.11 Sturm exact comparison sgn(r - 1) & sgn(r - 2)', '[sgn(r_ro - 1), sgn(r_ro - 2)]', '[1, -1]');
    s.ask('purge(r_ro)');

    // W3.2 special functions & complex branch cuts
    eq('W3.12a Gamma/Psi/zeta poles -> undef', '[gamma(0), gamma(-1), gamma(-2.0), Psi(0), Psi(-2e0), zeta(1)]', '[undef, undef, undef, undef, undef, undef]');
    eq('W3.12b 0*gamma(-2e0) -> undef (not 0)', '0 * gamma(-2e0)', 'undef');

    const gi = parseComplexFloat(s.ask('approx(gamma(i))').res);
    check('W3.13a approx(gamma(i)) complex accurate',
      gi !== null && Math.abs(gi.re - (-0.15494982830181068)) < 1e-8 && Math.abs(gi.im - (-0.49801566811835604)) < 1e-8,
      JSON.stringify(gi));
    const psii = parseComplexFloat(s.ask('approx(Psi(i))').res);
    check('W3.13b approx(Psi(i)) complex accurate',
      psii !== null && Math.abs(psii.re - 0.09465032062247625) < 1e-8 && Math.abs(psii.im - 2.076674047468581) < 1e-8,
      JSON.stringify(psii));

    const gTiny = Number(s.ask('approx(gamma(1e-16))').res);
    check('W3.14 approx(gamma(1e-16)) no spurious error', Number.isFinite(gTiny) && Math.abs(gTiny - 1e16) / 1e16 < 1e-6, String(gTiny));

    const acoshCosh = s.ask('acosh(cosh(2*pi*i))');
    check('W3.15 S2-01 acosh(cosh(2*pi*i)) does not collapse to 2*pi*i', acoshCosh.res !== '2*pi*i', acoshCosh.res);
    eq('W3.16a M5-03 im(acosh(0)) & im(atanh(2))', '[im(acosh(0)), im(atanh(2))]', '[1/2*pi, -1/2*pi]');
    expectErr('W3.16b M5-03 non-real assume(x > atanh(e)) rejected', 'assume(x > atanh(e))', 'assume 参数无效');

    // W3.2 limits, integrals & series
    eq('W3.17 M5-01 Gruntz log-ratio limits', '[limit(asinh(x)/ln(x), x, oo), limit(acosh(x)/ln(x), x, oo), limit(ln(x^2 + 1)/ln(x), x, oo)]', '[1, 1, 2]');
    const lfl0 = s.ask('limit(floor(x), x, 0)');
    const lcl2 = s.ask('limit(ceil(x), x, 2)');
    check('W3.18a M5-02 step limits at integers undef/error',
      (lfl0.res === 'undef' || lfl0.res.startsWith('错误：')) && (lcl2.res === 'undef' || lcl2.res.startsWith('错误：')),
      `floor@0=${lfl0.res} ceil@2=${lcl2.res}`);
    eq('W3.18b M5-02 floor limit at non-integer 1/2', 'limit(floor(x), x, 1/2)', '0');

    s.ask('assume(n, integer)');
    const rS202 = s.ask('integrate(cos(n*x), x, 0, 2*pi)');
    check('W3.19 S2-02 integrate(cos(n*x),x,0,2*pi) under n integer guards n=0', rS202.res !== '0', rS202.res);
    s.ask('forget()');

    s.ask('assume(-1 < a, a < 0)');
    eq('W3.20 M16-01b integrate(x^a, x, 0, 1) under -1 < a < 0', 'integrate(x^a, x, 0, 1)', '1/(a + 1)');
    s.ask('forget()');

    eqZero('W3.21a MATH-52 diff(integrate(csc(x), x), x) - csc(x)', 'diff(integrate(csc(x), x), x) - csc(x)');
    eqZero('W3.21b MATH-52 diff(integrate(sec(x), x), x) - sec(x)', 'diff(integrate(sec(x), x), x) - sec(x)');

    // W3.2 laplace & linalg
    const rF02 = s.ask('ilaplace(1/((s - 1)*(s - a)), s, t)');
    check('W3.22 F-02 ilaplace parametric quadratic free of sqrt(-...) & valid at a=2',
      !rF02.res.startsWith('错误：') && !/sqrt\(-/.test(rF02.res) &&
      s.ask(`simplify(subst(${rF02.res}, a=2) - (e^(2*t) - e^t))`).res === '0',
      rF02.res);
    eqZero('W3.23a F-07 laplace(sqrt(t^3), t, s)', 'laplace(sqrt(t^3), t, s) - 3/4*sqrt(pi)/s^(5/2)');
    eqZero('W3.23b S2-06b laplace(sin(t)^2, t, s)', 'laplace(sin(t)^2, t, s) - 2/(s^3 + 4*s)');
    expectErr('W3.24a S2-03 laplace kernel variable collision', 'laplace(sin(s*t), t, s)', 'laplace 的变量无效', 'Invalid laplace variable');
    expectErr('W3.24b S2-03 ilaplace kernel variable collision', 'ilaplace(1/(s + t), s, t)', 'ilaplace 的变量无效', 'Invalid ilaplace variable');
    expectErr('W3.25 F-06 charpoly variable collision', 'charpoly([[x, 1], [0, 2]])', 'charpoly 的变量与矩阵元素冲突', 'charpoly variable conflicts with matrix entries');

    // W3.26 S2-04 numeric float eigenvects
    s.ask('MC_W3 = [[0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [1.0, 1.0, 0.0]]');
    const evC = s.ask('EVC_W3 = eigenvects(MC_W3)');
    const evCnt = Number(s.ask('length(EVC_W3)').res);
    let evOk = evCnt === 3;
    for (let i = 1; i <= evCnt; i++) {
      const vc = Number(s.ask(`length(EVC_W3[${i}][3])`).res);
      if (vc < 1) { evOk = false; continue; }
      s.ask(`EV_L = EVC_W3[${i}][1]`);
      s.ask(`EV_V = EVC_W3[${i}][3][1]`);
      const rv = s.ask('simplify(MC_W3*EV_V - EV_L*EV_V)');
      if (rv.res !== '[0, 0, 0]' && rv.res !== '[0.0, 0.0, 0.0]') {
        const ap1 = parseComplexFloat(s.ask('approx(EV_V[2] - EV_L*EV_V[1])').res);
        if (!ap1 || Math.hypot(ap1.re, ap1.im) > 1e-5) evOk = false;
      }
    }
    check('W3.26 S2-04 float 3x3 companion eigenvects non-empty & valid', evOk, evC.res);
    s.ask('purge(MC_W3)'); s.ask('purge(EVC_W3)'); s.ask('purge(EV_L)'); s.ask('purge(EV_V)');
  }

  // =========================================================================
  // Wave 4: Calligraphic \int, I1:/O1: Centered Layout, ans()/O1, 2D Greek/Sci
  // =========================================================================
  out('--- [Wave 4] Calligraphic Integral, I1/O1 History & 2D Greek/Sci ---');
  {
    const dInt = s.renderTex('\\int_{0}^{1} x^2 \\, dx = \\frac{1}{3}');
    check('W4.01 calligraphic big_int renders with 0 rt_err',
      dInt.rtErr === '' && dInt.stamps.length > 0 && (dInt.rec.includes('big_int') || dInt.stamps.some(st => st.c === 'big_int')),
      `rtErr=${JSON.stringify(dInt.rtErr)} stamps=${dInt.stamps.length}`);

    // Fresh session via 'c' key clear to test I1:/O1: and ans()/O1
    s.pressKey('c');
    expectErr('W4.02a empty history ans() rejected', 'ans()');

    const rI1 = s.ask('10 + 5');
    check('W4.02b I1: 10 + 5 & O1: terminal lines present',
      rI1.res === '15' && rI1.addedTerm.some(l => l.includes('I1: 10 + 5')) &&
      (rI1.addedLabels.includes('O1:') || rI1.addedTerm.some(l => l.includes('O1:'))) &&
      (rI1.addedTerm.some(l => l.includes('15')) || rI1.addedMath.length > 0),
      JSON.stringify({ term: rI1.addedTerm, labels: rI1.addedLabels, math: rI1.addedMath }));

    const rI2 = s.ask('x^2 + 1');
    check('W4.02c I2: x^2 + 1 & O2: terminal lines present',
      rI2.res === 'x^2 + 1' && rI2.addedTerm.some(l => l.includes('I2: x^2 + 1')) &&
      (rI2.addedLabels.includes('O2:') || rI2.addedTerm.some(l => l.includes('O2:'))),
      JSON.stringify({ term: rI2.addedTerm, labels: rI2.addedLabels }));

    // Error input does not advance O<k>
    s.ask('mod(1)');
    eq('W4.03a ans() + 1 reuses O2', 'ans() + 1', 'x^2 + 2');
    eq('W4.03b ans + 1 bare ans reuses O3', 'ans + 1', 'x^2 + 3');
    eq('W4.03c ans(1) * 2 absolute history index', 'ans(1) * 2', '30');
    eq('W4.03d ans(-2) relative backward index', 'ans(-2)', 'x^2 + 3');
    eq('W4.03e diff(O2, x) direct O2 reference', 'diff(O2, x)', '2*x');
    eq('W4.03f O1 + O5 arithmetic combination', 'O1 + O5', '45');
    expectErr('W4.03g ans(999) out-of-range error', 'ans(999)');

    s.ask('O1 = 999');
    eq('W4.03h explicit user O1=999 overrides history alias', 'O1', '999');
    s.ask('purge(O1)');
    eq('W4.03i purge(O1) restores history reference & keeps out_hist', 'O1', '15');

    s.pressKey('c');
    expectErr('W4.03j key c clears out_hist', 'ans()');

    // W4.04 2D LaTeX Greek special funcs, rootOf & BigFloat scientific notation
    const texChecks = [
      ['W4.04a gamma(x) -> \\Gamma', 'gamma(x)', /\\Gamma/],
      ['W4.04b Psi(x, 2) -> \\Psi^{(2)}', 'Psi(x, 2)', /\\Psi\^\{\(2\)\}/],
      ['W4.04c zeta(3) -> \\zeta', 'zeta(3)', /\\zeta/],
      ['W4.04d euler_gamma -> \\gamma', 'euler_gamma', /\\gamma/],
      ['W4.04e rootOf -> \\operatorname{rootOf}', 'rootOf([1, 1, 0, 1], 1)', /\\operatorname\{rootOf\}/],
      ['W4.04f approx(sinh(1000)) -> \\times 10^{433}', 'approx(sinh(1000))', /\\times\s*10\^\{433\}/],
    ];
    for (const [id, expr, re] of texChecks) {
      const r = s.ask(expr);
      const d = r.tex ? s.renderTex(r.tex) : { rtErr: 'empty', stamps: [] };
      check(id, re.test(r.tex) && d.rtErr === '' && d.stamps.length > 0,
        `tex=${JSON.stringify(r.tex)} rtErr=${JSON.stringify(d.rtErr)} stamps=${d.stamps.length}`);
    }
  }

  const total = passed + failed;
  out('================================================================');
  out(`Summary: ${passed} passed, ${failed} failed (total ${total})`);
  if (total < 80) {
    out(`[FAIL] Assertion count ${total} < 80 minimum!`);
    process.exit(1);
  }
  if (failed > 0) {
    process.exit(1);
  }
  out('VERIFY_MASTER_92766334_ALL_PASS');
  process.exit(0);
})().catch(e => {
  out('FATAL: ' + (e && e.stack ? e.stack : e));
  process.exit(1);
});
