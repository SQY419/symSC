// Independent acceptance verification for symSC's Psi(x, n) (polygamma) support.
//
// Scope (shared task-2):
//   * Psi(x, n) = d^n/dx^n digamma(x), n >= 0 integer or symbolic; Psi(x) == Psi(x, 0)
//   * diff(gamma(x), x) = gamma(x) * Psi(x, 0) and no longer errors
//   * diff(Psi(x, n), x) = Psi(x, n + 1)
//   * approx(Psi(x, n)) matches independent high-precision reference values
//   * non-integer / negative orders produce a clear error
//   * symbolic order survives printing, subst, user functions and differentiation
//   * gamma / factorial existing behaviour is not broken
//
// Usage:
//   node tests/verify_psi.js [symSC.sb3]
//   (The default sb3 is ../symSC.sb3 resolved relative to this file.  scratch-vm is
//    resolved from tests/node_modules; if that directory is absent, set NODE_PATH.)
//
// Exit status: 0 if all hard checks pass (format warnings may still be printed),
// 1 if any hard check fails or the project cannot be loaded.
//
// ---------------------------------------------------------------------------
// Reference values and tolerances
// ---------------------------------------------------------------------------
// All reference values were computed independently with mpmath 1.4.1 at 60 decimal
// digits (mp.polygamma / mp.gamma / mp.euler / mp.zeta) and are reproduced by
// tests/psi_oracle.py, a self-contained Decimal/Fraction implementation using the
// Bernoulli recurrence + asymptotic expansion.  Observed agreement between the two
// implementations is < 3e-29; closed-form residuals are < 3e-26.  Run
// `python3 tests/psi_oracle.py` for the full 50-digit table and self-test.
//
// Closed forms / methods for the values asserted below:
//   Psi(1, 0)      = -gamma                 = -0.5772156649015328606...
//   Psi(1/2, 0)    = -gamma - 2*ln(2)       = -1.9635100260214234794...
//   Psi(2, 0)      = 1 - gamma              =  0.4227843350984671394...
//   Psi(-1/2, 0)   = 2 - gamma - 2*ln(2)    =  0.0364899739785765206...
//   Psi(1, 1)      = pi^2/6                 =  1.6449340668482264365...
//   Psi(1/2, 1)    = pi^2/2                 =  4.9348022005446793094...
//   Psi(1, 2)      = -2*zeta(3)             = -2.4041138063191885708...
//   Psi(1, 3)      = pi^4/15                =  6.4939394022668291491...
//   Psi(1/2, 3)    = pi^4                   = 97.4090910340024372364...
//   Psi(2, 1)      = pi^2/6 - 1             =  0.6449340668482264365...
//   Psi(2, 2)      = -2*(zeta(3) - 1)       = -0.4041138063191885708...
//   Psi(1, 4)      = -24*zeta(5)            = -24.886266123440878232...
//   Psi(1/2, 4)    = -744*zeta(5)           = -771.47424982666722519...
//   Psi(-1/2, 1)   = pi^2/2 + 4             =  8.9348022005446793094...
//   Psi(1e6, 0)    ~ ln(x) - 1/(2x) - 1/(12x^2) + ...       = 13.81551005796419077...
//   Psi(1e6, 1)    ~ 1/x + 1/(2x^2) + 1/(6x^3) - ...        = 1.0000005000001667e-6
// Derived values (gamma derivatives etc.) are built from the same Psi references:
//   gamma'(2)      = Psi(2, 0)                                   = 0.4227843350984671394...
//   gamma'(1/2)    = sqrt(pi)*Psi(1/2, 0)                        = -3.480230906913262027...
//   gamma''(2)     = Psi(2,0)^2 + Psi(2,1)                       = 0.8236806608528793896...
//   gamma''(1/2)   = sqrt(pi)*(Psi(1/2,0)^2 + Psi(1/2,1))        = 15.58017744240625278...
//   d/dx 1/gamma   (x=1/2) = -Psi(1/2,0)/sqrt(pi)                = 1.107791903872871023...
//   d/dx x*Psi(x,0)(x=2)   = Psi(2,0) + 2*Psi(2,1)               = 1.712652468794920012...
//   d/dx e^Psi(x,0)(x=1)   = e^Psi(1,0) * Psi(1,1)               = 0.9235638316741813823...
//
// Tolerances:
//   * approx(Psi(...)) / approx(derivative expressions):
//         |got - ref| <= 1e-9 + 1e-9 * |ref|
//     fmt_dec prints at most 13 decimal places and the existing approx(gamma(1/3))
//     carries ~4.8e-11 error; 1e-9 leaves ~20x headroom while still catching wrong
//     signs, wrong orders, or missing factorial factors.
//   * finite-difference cross-check of diff(gamma(x), x) at x=2:
//         |central difference - diff value| <= 5e-5, step h = 1e-4
//     (observed error with the current gamma approx is < 3e-7).
//   * gamma(1/3) regression: absolute tolerance 1e-10 (same as the existing suite).
//
// Canonical output formats (asserted where the task specification pins them down):
//   diff(gamma(x), x)  -> "gamma(x)*Psi(x, 0)"
//   diff(Psi(x, 0),x)  -> "Psi(x, 1)"
//   Psi(x, 0)          -> "Psi(x, 0)"   (comma + space)
// Other derivative formats are checked semantically/numerically; if a visible form
// differs from the expected canonical string a non-fatal [WARN] is printed so the
// format can be reviewed without hiding the mathematical checks.
//
// Pole handling: Psi has poles at x = 0, -1, -2, ... .  Both an explicit error and
// "undef" are accepted.  If the expression is left unevaluated and only
// approx(...) reports undef/error/non-finite, that is also accepted, with a warning
// (see domainCheck).  Non-integer or negative constant orders must be errors (not
// undef), but the exact Chinese wording is not hard-coded.

'use strict';

const fs = require('fs');
const path = require('path');
const VM = require('scratch-vm');

// Keep scratch-vm / project chatter out of the report; all output goes through out().
console.log = () => {};
console.warn = () => {};
console.error = () => {};

const out = s => process.stdout.write(s + '\n');
const sb3Path = process.argv[2]
  ? path.resolve(process.cwd(), process.argv[2])
  : path.resolve(__dirname, '..', 'symSC.sb3');

// ---------------------------------------------------------------------------
// High-precision references (nearest double; see the provenance block above)
// ---------------------------------------------------------------------------
const REF = Object.freeze({
  psi_1_0: -0.5772156649015329,
  psi_half_0: -1.9635100260214235,
  psi_2_0: 0.42278433509846713,
  psi_neg_half_0: 0.03648997397857652,
  psi_1_1: 1.6449340668482264,
  psi_half_1: 4.934802200544679,
  psi_1_2: -2.4041138063191885,
  psi_1_3: 6.493939402266829,
  psi_half_3: 97.40909103400244,
  psi_1e6_0: 13.815510057964191,
  psi_1e6_1: 1.0000005000001667e-6,
  psi_2_1: 0.6449340668482264,
  psi_2_2: -0.4041138063191886,
  psi_1_4: -24.88626612344088,
  psi_half_4: -771.4742498266672,
  psi_neg_half_1: 8.934802200544679,

  gamma_prime_2: 0.42278433509846713,
  gamma_prime_half: -3.480230906913262,
  gamma_second_2: 0.8236806608528794,
  gamma_second_half: 15.580177442406253,
  d_inv_gamma_half: 1.107791903872871,
  d_x_psi_2: 1.71265246879492,
  d_exp_psi_1: 0.9235638316741814,
  gamma_1_3: 2.6789385347077476,
  exp_neg_gamma: 0.5614594835668851,
});

const APPROX_ABS = 1e-9;
const APPROX_REL = 1e-9;
const FD_ABS = 5e-5;
const FD_STEP = 1e-4;
const GAMMA_1_3_TOL = 1e-10;

// ---------------------------------------------------------------------------
// scratch-vm session wrapper (same driver pattern as tests/verify_gemini_245.js)
// ---------------------------------------------------------------------------
async function createSession(filePath) {
  let buf;
  try {
    buf = fs.readFileSync(filePath);
  } catch (e) {
    throw new Error(`cannot read sb3 at ${filePath}: ${e.message}`);
  }
  const vm = new VM();
  try {
    await vm.loadProject(buf);
  } catch (e) {
    throw new Error(`cannot load sb3 at ${filePath} (is it a complete, valid zip?): ${e.message || e}`);
  }
  const rt = vm.runtime;
  vm.setTurboMode(true);
  vm.start();
  clearInterval(rt._steppingInterval);
  rt._steppingInterval = null;

  const stage = rt.getTargetForStage();
  const main = rt.targets.find(t => t.getName() === 'main') || stage;
  const printer = rt.targets.find(t => t.getName() === 'printer');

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
    const errEn = String(get('ui_error_en') ?? '');
    const rtErr = String(getVar(printer, 'rt_err')?.value ?? '');
    return { res, errEn, rtErr, timedOut: Number(get('ui_done')) !== 1, steps };
  }

  return { ask };
}

// ---------------------------------------------------------------------------
// Reporting and assertion helpers
// ---------------------------------------------------------------------------
let s;                          // assigned once the scratch-vm session is ready
const stats = { passed: 0, failed: 0, warnings: 0 };

function check(label, ok, detail = '') {
  if (ok) {
    stats.passed++;
  } else {
    stats.failed++;
    out(`[FAIL] ${label}${detail ? ' -> ' + detail : ''}`);
  }
}

function warn(label, detail = '') {
  stats.warnings++;
  out(`[WARN] ${label}${detail ? ' -> ' + detail : ''}`);
}

function resultOk(r) {
  return !r.timedOut && r.errEn === '' && r.rtErr === '' && !r.res.startsWith('错误') && !r.res.includes('错误：');
}

function isErrorResult(r) {
  return !r.timedOut && (r.res.startsWith('错误') || r.res.includes('错误：') || r.errEn.trim() !== '');
}

function isNonFiniteMarker(s) {
  return /^(?:undef|oo|-oo|zoo|inf|-inf|nan|NaN)$/i.test(String(s).trim());
}

function detailOf(r) {
  return `got=${JSON.stringify(r.res)}${r.errEn ? ', errEn=' + JSON.stringify(r.errEn) : ''}${r.rtErr ? ', rtErr=' + JSON.stringify(r.rtErr) : ''}${r.timedOut ? ', TIMED_OUT' : ''}`;
}

function approxCheck(label, expr, ref, opts = {}) {
  const tolAbs = opts.tolAbs ?? APPROX_ABS;
  const tolRel = opts.tolRel ?? APPROX_REL;
  const r = s.ask(expr);
  const got = Number(r.res);
  const finite = Number.isFinite(got);
  const allowed = tolAbs + tolRel * Math.abs(ref);
  const err = finite ? Math.abs(got - ref) : null;
  const ok = resultOk(r) && finite && err <= allowed;
  check(label, ok, `expr=${expr}, ${detailOf(r)}, ref=${ref}, absErr=${finite ? err.toExponential(2) : 'n/a'}, tol=${allowed.toExponential(2)}`);
  return r;
}

function simplifyZero(label, expr) {
  const r = s.ask(`simplify(${expr})`);
  check(label, resultOk(r) && r.res === '0', `simplify(${expr}) => ${detailOf(r)}`);
  return r;
}

function expectExact(label, expr, expected) {
  const r = s.ask(expr);
  check(label, resultOk(r) && r.res === expected, `expr=${expr}, ${detailOf(r)}, expected=${JSON.stringify(expected)}`);
  return r;
}

function checkParse(label, expr, regex, canonical) {
  const r = s.ask(expr);
  const ok = resultOk(r) && regex.test(r.res);
  check(label, ok, `expr=${expr}, ${detailOf(r)}`);
  if (ok && canonical && r.res !== canonical) {
    warn(`${label} (canonical formatting)`, `got=${JSON.stringify(r.res)}, expected=${JSON.stringify(canonical)}`);
  }
  return r;
}

function checkAlias(label, expr, baseExpr, baseRes) {
  const r = s.ask(expr);
  if (!resultOk(r)) {
    check(label, false, `expr=${expr}, ${detailOf(r)}`);
    return r;
  }
  if (r.res === baseRes) {
    check(label, true);
    return r;
  }
  // Different visible form: accept only if it is semantically equivalent.
  const sem = s.ask(`simplify((${expr}) - (${baseExpr}))`);
  const ok = resultOk(sem) && sem.res === '0';
  check(label, ok, `expr=${expr}, got=${JSON.stringify(r.res)}, ${baseExpr}=${JSON.stringify(baseRes)}, simplify difference => ${detailOf(sem)}`);
  if (ok) {
    warn(`${label} (visible form)`, `differs from ${JSON.stringify(baseRes)} but simplifies to 0`);
  }
  return r;
}

function expectError(label, expr, hint) {
  const r = s.ask(expr);
  const ok = isErrorResult(r);
  check(label, ok, `expr=${expr}, ${detailOf(r)}`);
  if (ok) {
    if (hint && !hint.test(r.res + ' ' + r.errEn)) {
      warn(`${label} (message clarity)`, `error text does not mention order/integer: ${detailOf(r)}`);
    }
    if (r.errEn === 'Invalid expression') {
      warn(`${label} (English error mapping)`, 'errEn is the generic "Invalid expression"; check main.gs err_zh/err_en for the Psi order error');
    }
  }
  return r;
}

// Poles at x = 0, -1, -2, ... may reasonably be reported as `undef` or as an error.
// If the implementation leaves the expression unevaluated and only approx() reports
// undef/error/non-finite, accept it with a warning (the task explicitly allows a
// tolerant check here).  A finite numeric value is always a failure.
function domainCheck(label, expr) {
  const r = s.ask(expr);
  if (r.timedOut) {
    check(label, false, `expr=${expr}, TIMED_OUT`);
    return r;
  }
  if (isErrorResult(r)) {
    check(label, true);
    return r;
  }
  const direct = r.res.trim();
  if (direct === 'undef') {
    check(label, true);
    return r;
  }
  if (isNonFiniteMarker(direct)) {
    check(label, true);
    warn(`${label} (representation)`, `got ${JSON.stringify(r.res)}; accepted as a non-finite pole value (undef or error preferred)`);
    return r;
  }
  // Fallback: maybe symbolic evaluation is deferred; numeric evaluation must fail.
  const a = s.ask(`approx(${expr})`);
  const nonFinite = isErrorResult(a) || isNonFiniteMarker(a.res);
  check(label, nonFinite, `expr=${expr}, direct=${JSON.stringify(r.res)}, approx => ${detailOf(a)}`);
  if (nonFinite) {
    warn(`${label} (deferred pole)`, `expression was not directly reduced to undef/error; approx(...) => ${JSON.stringify(a.res)}`);
  }
  return r;
}

// ---------------------------------------------------------------------------
// Main suite
// ---------------------------------------------------------------------------
(async () => {
  out('Psi(x,n) acceptance verification (independent references; see tests/psi_oracle.py)');
  out(`SB3: ${sb3Path}`);
  s = await createSession(sb3Path);

  // =========================================================================
  // 1. Parsing, aliases, symbolic order retention, printing
  // =========================================================================
  out('--- [1/8] Parsing, aliases and printing ---');
  {
    const rPsi0 = checkParse('P1.01 Psi(x,0) parses and prints Psi(x, 0)', 'Psi(x, 0)', /^Psi\(x,\s*0\)$/, 'Psi(x, 0)');
    checkAlias('P1.02 psi(x,0) is accepted and aliases Psi(x,0)', 'psi(x, 0)', 'Psi(x, 0)', rPsi0.res);
    checkAlias('P1.03 Psi(x) is equivalent to Psi(x,0)', 'Psi(x)', 'Psi(x, 0)', rPsi0.res);
    checkAlias('P1.04 psi(x) is accepted and equivalent to Psi(x,0)', 'psi(x)', 'Psi(x, 0)', rPsi0.res);
    approxCheck('P1.05 approx(subst(Psi(x), x=1/2)) = Psi(1/2,0)', 'approx(subst(Psi(x), x=1/2))', REF.psi_half_0);
    simplifyZero('P1.06 simplify(Psi(x) - Psi(x,0)) = 0', 'Psi(x) - Psi(x, 0)');

    const rPn = checkParse('P1.07 Psi(x,n) parses and retains symbolic order n', 'Psi(x, n)', /^Psi\(x,\s*n\)$/, 'Psi(x, n)');
    checkAlias('P1.08 psi(x,n) is accepted and aliases Psi(x,n)', 'psi(x, n)', 'Psi(x, n)', rPn.res);
    checkParse('P1.09 Psi(x,n+1) retains the symbolic order expression', 'Psi(x, n+1)', /^Psi\(x,\s*(?:n\s*\+\s*1|1\s*\+\s*n)\)$/, 'Psi(x, n + 1)');
    checkParse('P1.10 Psi(x,2) retains a numeric order', 'Psi(x, 2)', /^Psi\(x,\s*2\)$/, 'Psi(x, 2)');

    approxCheck('P1.11 Psi nested in arithmetic (Psi(x,0)+2 at x=1)', 'approx(subst(Psi(x, 0) + 2, x=1))', REF.psi_1_0 + 2);
    approxCheck('P1.12 Psi nested in exp: approx(exp(Psi(x,0)) at x=1) = exp(-gamma)', 'approx(subst(exp(Psi(x, 0)), x=1))', REF.exp_neg_gamma);
    simplifyZero('P1.13 Psi(x,0) combines in a nested expression', 'Psi(x, 0) + Psi(x, 0) - 2*Psi(x, 0)');
  }

  // =========================================================================
  // 2. Symbolic order with subst / approx
  // =========================================================================
  out('--- [2/8] Symbolic order substitution ---');
  {
    const rSubN = checkParse('P2.01 subst(Psi(x,n), n=2) yields Psi(x, 2)', 'subst(Psi(x, n), n=2)', /^Psi\(x,\s*2\)$/, 'Psi(x, 2)');
    void rSubN;
    approxCheck('P2.02 approx(subst(Psi(x,n), n=2, x=1)) = Psi(1,2)', 'approx(subst(Psi(x, n), n=2, x=1))', REF.psi_1_2);
    // Exact reduction now applies once x is a concrete integer: Psi(2,0) = 1 - euler_gamma,
    // printed in the CAS canonical order "-euler_gamma + 1".  Also accept the symbolic form.
    checkParse('P2.03 subst(Psi(x,0), x=2) yields exact 1 - euler_gamma', 'subst(Psi(x, 0), x=2)', /^(?:-euler_gamma \+ 1|1 - euler_gamma|Psi\(2,\s*0\))$/, '-euler_gamma + 1');
    approxCheck('P2.04 approx(subst(Psi(x,0), x=2)) = Psi(2,0)', 'approx(subst(Psi(x, 0), x=2))', REF.psi_2_0);
    approxCheck('P2.05 approx(subst(Psi(x,0), x=1/2)) = Psi(1/2,0)', 'approx(subst(Psi(x, 0), x=1/2))', REF.psi_half_0);
    approxCheck('P2.06 approx(subst(Psi(x,n+1), n=2, x=1/2)) = Psi(1/2,3)', 'approx(subst(Psi(x, n+1), n=2, x=1/2))', REF.psi_half_3);
    approxCheck('P2.07 approx(subst(Psi(x,n), n=0, x=1/2)) = Psi(1/2,0)', 'approx(subst(Psi(x, n), n=0, x=1/2))', REF.psi_half_0);
  }

  // =========================================================================
  // 3. gamma / Psi derivatives, chain rule, finite differences
  // =========================================================================
  out('--- [3/8] gamma / Psi derivatives and finite-difference check ---');
  {
    // diff(gamma(x), x)
    const rDG = s.ask('diff(gamma(x), x)');
    check('P3.01 diff(gamma(x),x) returns gamma(x)*Psi(x, 0)', resultOk(rDG) && rDG.res === 'gamma(x)*Psi(x, 0)', `expr=diff(gamma(x), x), ${detailOf(rDG)}, expected="gamma(x)*Psi(x, 0)"`);
    simplifyZero('P3.02 diff(gamma(x),x) - gamma(x)*Psi(x,0) simplifies to 0', 'diff(gamma(x), x) - gamma(x)*Psi(x, 0)');
    approxCheck('P3.03 approx(diff(gamma(x),x) at x=1/2) = gamma derivative at 1/2', 'approx(subst(diff(gamma(x), x), x=1/2))', REF.gamma_prime_half);
    const rDGAt2 = approxCheck('P3.04 approx(diff(gamma(x),x) at x=2) = gamma derivative at 2', 'approx(subst(diff(gamma(x), x), x=2))', REF.gamma_prime_2);

    // Independent numerical central difference of gamma at x=2, h = 1e-4.
    const gPlusRes = s.ask(`approx(subst(gamma(x), x=${2 + FD_STEP}))`);
    const gMinusRes = s.ask(`approx(subst(gamma(x), x=${2 - FD_STEP}))`);
    const gPlus = Number(gPlusRes.res);
    const gMinus = Number(gMinusRes.res);
    const diffAt2 = Number(rDGAt2.res);
    const fd = (gPlus - gMinus) / (2 * FD_STEP);
    const fdOk = resultOk(gPlusRes) && resultOk(gMinusRes) && Number.isFinite(gPlus) && Number.isFinite(gMinus)
      && Number.isFinite(diffAt2) && Math.abs(fd - diffAt2) <= FD_ABS && Math.abs(fd - REF.gamma_prime_2) <= FD_ABS;
    check('P3.05 central difference of approx(gamma) matches diff(gamma(x),x) at x=2', fdOk,
      `gamma+=${detailOf(gPlusRes)}, gamma-=${detailOf(gMinusRes)}, fd=${fd}, diffValue=${diffAt2}, ref=${REF.gamma_prime_2}, tol=${FD_ABS}`);

    // diff(gamma(x), x, 2)
    const rDG2nd = s.ask('diff(gamma(x), x, 2)');
    const DG2_FORMS = [
      'gamma(x)*Psi(x, 0)^2 + gamma(x)*Psi(x, 1)',
      'gamma(x)*(Psi(x, 0)^2 + Psi(x, 1))',
    ];
    check('P3.06 diff(gamma(x),x,2) evaluates without error', resultOk(rDG2nd), `expr=diff(gamma(x), x, 2), ${detailOf(rDG2nd)}`);
    if (resultOk(rDG2nd) && !DG2_FORMS.includes(rDG2nd.res)) {
      warn('P3.06 diff(gamma(x),x,2) canonical form', `got=${JSON.stringify(rDG2nd.res)}, expected e.g. ${JSON.stringify(DG2_FORMS[0])}`);
    }
    approxCheck('P3.07 approx(diff(gamma(x),x,2) at x=2) = gamma second derivative at 2', 'approx(subst(diff(gamma(x), x, 2), x=2))', REF.gamma_second_2);
    approxCheck('P3.08 approx(diff(gamma(x),x,2) at x=1/2) = gamma second derivative at 1/2', 'approx(subst(diff(gamma(x), x, 2), x=1/2))', REF.gamma_second_half);
    approxCheck('P3.09 diff(gamma(x),x,2) matches gamma(x)*(Psi(x,0)^2+Psi(x,1)) at x=2',
      'approx(subst(diff(gamma(x), x, 2) - gamma(x)*(Psi(x, 0)^2 + Psi(x, 1)), x=2))', 0, { tolAbs: 1e-8, tolRel: 0 });

    // diff(ln(gamma(x)), x)
    const rDLn = s.ask('diff(ln(gamma(x)), x)');
    check('P3.10 diff(ln(gamma(x)),x) evaluates without error', resultOk(rDLn), `expr=diff(ln(gamma(x)), x), ${detailOf(rDLn)}`);
    if (resultOk(rDLn) && rDLn.res !== 'Psi(x, 0)') {
      warn('P3.10 diff(ln(gamma(x)),x) canonical form', `got=${JSON.stringify(rDLn.res)}, expected="Psi(x, 0)"`);
    }
    simplifyZero('P3.11 diff(ln(gamma(x)),x) - Psi(x,0) simplifies to 0', 'diff(ln(gamma(x)), x) - Psi(x, 0)');
    approxCheck('P3.12 approx(diff(ln(gamma(x)),x) at x=1/2) = Psi(1/2,0)', 'approx(subst(diff(ln(gamma(x)), x), x=1/2))', REF.psi_half_0);

    // diff(1/gamma(x), x)
    const rDInv = s.ask('diff(1/gamma(x), x)');
    check('P3.13 diff(1/gamma(x),x) evaluates without error', resultOk(rDInv), `expr=diff(1/gamma(x), x), ${detailOf(rDInv)}`);
    if (resultOk(rDInv) && rDInv.res !== '-Psi(x, 0)/gamma(x)') {
      warn('P3.13 diff(1/gamma(x),x) canonical form', `got=${JSON.stringify(rDInv.res)}, expected="-Psi(x, 0)/gamma(x)"`);
    }
    simplifyZero('P3.14 diff(1/gamma(x),x) + Psi(x,0)/gamma(x) simplifies to 0', 'diff(1/gamma(x), x) + Psi(x, 0)/gamma(x)');
    approxCheck('P3.15 approx(diff(1/gamma(x),x) at x=1/2) = -Psi(1/2,0)/sqrt(pi)', 'approx(subst(diff(1/gamma(x), x), x=1/2))', REF.d_inv_gamma_half);

    // diff(Psi(x,0), x)
    const rDPsi0 = s.ask('diff(Psi(x, 0), x)');
    check('P3.16 diff(Psi(x,0),x) returns Psi(x, 1)', resultOk(rDPsi0) && rDPsi0.res === 'Psi(x, 1)', `expr=diff(Psi(x, 0), x), ${detailOf(rDPsi0)}, expected="Psi(x, 1)"`);
    simplifyZero('P3.17 diff(Psi(x,0),x) - Psi(x,1) simplifies to 0', 'diff(Psi(x, 0), x) - Psi(x, 1)');
    approxCheck('P3.18 approx(diff(Psi(x,0),x) at x=1/2) = pi^2/2', 'approx(subst(diff(Psi(x, 0), x), x=1/2))', REF.psi_half_1);

    // diff(Psi(x,n), x), symbolic order
    const rDPsiN = s.ask('diff(Psi(x, n), x)');
    check('P3.19 diff(Psi(x,n),x) increments order to n+1 and retains n', resultOk(rDPsiN) && /^Psi\(x,\s*(?:n\s*\+\s*1|1\s*\+\s*n)\)$/.test(rDPsiN.res), `expr=diff(Psi(x, n), x), ${detailOf(rDPsiN)}`);
    if (resultOk(rDPsiN) && rDPsiN.res !== 'Psi(x, n + 1)') {
      warn('P3.19 diff(Psi(x,n),x) canonical form', `got=${JSON.stringify(rDPsiN.res)}, expected="Psi(x, n + 1)"`);
    }
    simplifyZero('P3.20 diff(Psi(x,n),x) - Psi(x,n+1) simplifies to 0', 'diff(Psi(x, n), x) - Psi(x, n + 1)');
    approxCheck('P3.21 approx(subst(diff(Psi(x,n),x), n=2, x=1)) = Psi(1,3)', 'approx(subst(diff(Psi(x, n), x), n=2, x=1))', REF.psi_1_3);

    // diff(Psi(x,2), x), numeric order
    const rDPsi2 = s.ask('diff(Psi(x, 2), x)');
    check('P3.22 diff(Psi(x,2),x) returns Psi(x, 3)', resultOk(rDPsi2) && /^Psi\(x,\s*3\)$/.test(rDPsi2.res), `expr=diff(Psi(x, 2), x), ${detailOf(rDPsi2)}`);
    if (resultOk(rDPsi2) && rDPsi2.res !== 'Psi(x, 3)') {
      warn('P3.22 diff(Psi(x,2),x) canonical form', `got=${JSON.stringify(rDPsi2.res)}, expected="Psi(x, 3)"`);
    }
    simplifyZero('P3.23 diff(Psi(x,2),x) - Psi(x,3) simplifies to 0', 'diff(Psi(x, 2), x) - Psi(x, 3)');
    approxCheck('P3.24 approx(diff(Psi(x,2),x) at x=1/2) = pi^4', 'approx(subst(diff(Psi(x, 2), x), x=1/2))', REF.psi_half_3);

    // diff(gamma(x), x=1)
    const rDGAt1 = s.ask('diff(gamma(x), x=1)');
    check('P3.25 diff(gamma(x),x=1) evaluates without error', resultOk(rDGAt1), `expr=diff(gamma(x), x=1), ${detailOf(rDGAt1)}`);
    if (resultOk(rDGAt1) && rDGAt1.res !== '-euler_gamma' && rDGAt1.res !== 'Psi(1, 0)') {
      warn('P3.25 diff(gamma(x),x=1) canonical form', `got=${JSON.stringify(rDGAt1.res)}, expected="-euler_gamma" (exact) or "Psi(1, 0)"`);
    }
    approxCheck('P3.26 approx(diff(gamma(x),x=1)) = -gamma', 'approx(diff(gamma(x), x=1))', REF.psi_1_0);

    // Product rule with Psi
    const rDXPsi = s.ask('diff(x*Psi(x, 0), x)');
    check('P3.27 diff(x*Psi(x,0),x) evaluates without error', resultOk(rDXPsi), `expr=diff(x*Psi(x, 0), x), ${detailOf(rDXPsi)}`);
    // NOTE: `simplify` currently does not distribute a unary minus over a
    // parenthesized non-polynomial sum, so use `expand` here; the general
    // simplify limitation is reproducible without Psi, e.g.
    //   simplify(diff(x*sin(x), x) - (sin(x) + x*cos(x)))
    // returns cos(x)*x - (cos(x)*x + sin(x)) + sin(x) instead of 0.
    const rDXPsiDiff = s.ask('expand(diff(x*Psi(x, 0), x) - (Psi(x, 0) + x*Psi(x, 1)))');
    check('P3.28 diff(x*Psi(x,0),x) matches Psi(x,0) + x*Psi(x,1) (expand)', resultOk(rDXPsiDiff) && rDXPsiDiff.res === '0', `expand(...) => ${detailOf(rDXPsiDiff)}`);
    approxCheck('P3.29 approx(diff(x*Psi(x,0),x) at x=2) = Psi(2,0) + 2*Psi(2,1)', 'approx(subst(diff(x*Psi(x, 0), x), x=2))', REF.d_x_psi_2);

    // Chain rule with Psi
    const rDExpPsi = s.ask('diff(exp(Psi(x, 0)), x)');
    check('P3.30 diff(exp(Psi(x,0)),x) evaluates without error', resultOk(rDExpPsi), `expr=diff(exp(Psi(x, 0)), x), ${detailOf(rDExpPsi)}`);
    simplifyZero('P3.31 diff(exp(Psi(x,0)),x) matches exp(Psi(x,0))*Psi(x,1)', 'diff(exp(Psi(x, 0)), x) - exp(Psi(x, 0))*Psi(x, 1)');
    approxCheck('P3.32 approx(diff(exp(Psi(x,0)),x) at x=1) = exp(-gamma)*pi^2/6', 'approx(subst(diff(exp(Psi(x, 0)), x), x=1))', REF.d_exp_psi_1);
  }

  // =========================================================================
  // 4. Numeric precision of approx(Psi(x, n))
  // =========================================================================
  out('--- [4/8] approx(Psi(x,n)) precision against independent references ---');
  {
    const PSI_TABLE = [
      ['1', 0, REF.psi_1_0, '-gamma'],
      ['1/2', 0, REF.psi_half_0, '-gamma - 2*ln(2)'],
      ['2', 0, REF.psi_2_0, '1 - gamma'],
      ['-1/2', 0, REF.psi_neg_half_0, '2 - gamma - 2*ln(2)'],
      ['1', 1, REF.psi_1_1, 'pi^2/6'],
      ['1/2', 1, REF.psi_half_1, 'pi^2/2'],
      ['1', 2, REF.psi_1_2, '-2*zeta(3)'],
      ['1', 3, REF.psi_1_3, 'pi^4/15'],
      ['1/2', 3, REF.psi_half_3, 'pi^4'],
      ['1000000', 0, REF.psi_1e6_0, 'asymptotic: ln(x) - 1/(2x) - 1/(12x^2) + ...'],
      ['1000000', 1, REF.psi_1e6_1, 'asymptotic: 1/x + 1/(2x^2) + 1/(6x^3) - ...'],
      ['2', 1, REF.psi_2_1, 'pi^2/6 - 1'],
      ['2', 2, REF.psi_2_2, '-2*(zeta(3) - 1)'],
      ['1', 4, REF.psi_1_4, '-24*zeta(5)'],
      ['1/2', 4, REF.psi_half_4, '-744*zeta(5)'],
      ['-1/2', 1, REF.psi_neg_half_1, 'pi^2/2 + 4'],
    ];
    PSI_TABLE.forEach(([x, n, ref, form], i) => {
      const id = `P4.${String(i + 1).padStart(2, '0')}`;
      approxCheck(`${id} approx(Psi(${x}, ${n})) = ${form}`, `approx(Psi(${x}, ${n}))`, ref);
    });
  }

  // =========================================================================
  // 5. Nested expressions and user-defined functions
  // =========================================================================
  out('--- [5/8] Nested expressions and user-defined functions ---');
  {
    const rPfDef = s.ask('pf(x) = Psi(x, 0)');
    check('P5.01 define pf(x) = Psi(x,0)', resultOk(rPfDef), `got=${JSON.stringify(rPfDef.res)} ...`);
    approxCheck('P5.02 approx(pf(2)) = Psi(2,0)', 'approx(pf(2))', REF.psi_2_0);
    const rPfDiff = s.ask('diff(pf(x), x)');
    check('P5.03 diff(pf(x),x) evaluates without error', resultOk(rPfDiff), `expr=diff(pf(x), x), ${detailOf(rPfDiff)}`);
    if (resultOk(rPfDiff) && rPfDiff.res !== 'Psi(x, 1)') {
      warn('P5.03 diff(pf(x),x) canonical form', `got=${JSON.stringify(rPfDiff.res)}, expected="Psi(x, 1)"`);
    }
    simplifyZero('P5.04 diff(pf(x),x) - Psi(x,1) simplifies to 0', 'diff(pf(x), x) - Psi(x, 1)');
    approxCheck('P5.05 approx(subst(diff(pf(x),x), x=1)) = pi^2/6', 'approx(subst(diff(pf(x), x), x=1))', REF.psi_1_1);

    const rPhDef = s.ask('ph(x,n) = Psi(x, n)');
    check('P5.06 define ph(x,n) = Psi(x,n)', resultOk(rPhDef), `got=${JSON.stringify(rPhDef.res)} ...`);
    approxCheck('P5.07 approx(ph(1,2)) = Psi(1,2)', 'approx(ph(1, 2))', REF.psi_1_2);
    const rPhDiff = s.ask('diff(ph(x, n), x)');
    check('P5.08 diff(ph(x,n),x) evaluates without error', resultOk(rPhDiff), `expr=diff(ph(x, n), x), ${detailOf(rPhDiff)}`);
    if (resultOk(rPhDiff) && rPhDiff.res !== 'Psi(x, n + 1)') {
      warn('P5.08 diff(ph(x,n),x) canonical form', `got=${JSON.stringify(rPhDiff.res)}, expected="Psi(x, n + 1)"`);
    }
    simplifyZero('P5.09 diff(ph(x,n),x) - Psi(x,n+1) simplifies to 0', 'diff(ph(x, n), x) - Psi(x, n + 1)');
    approxCheck('P5.10 approx(subst(diff(ph(x,n),x), n=2, x=1)) = Psi(1,3)', 'approx(subst(diff(ph(x, n), x), n=2, x=1))', REF.psi_1_3);

    const rPgDef = s.ask('pg(x) = gamma(x)*Psi(x, 0)');
    check('P5.11 define pg(x) = gamma(x)*Psi(x,0)', resultOk(rPgDef), `got=${JSON.stringify(rPgDef.res)} ...`);
    approxCheck('P5.12 approx(pg(2)) = Psi(2,0)', 'approx(pg(2))', REF.psi_2_0);
    const rPgDiff = s.ask('diff(pg(x), x)');
    check('P5.13 diff(pg(x),x) evaluates without error', resultOk(rPgDiff), `expr=diff(pg(x), x), ${detailOf(rPgDiff)}`);
    approxCheck('P5.14 approx(subst(diff(pg(x),x), x=2)) = gamma second derivative at 2', 'approx(subst(diff(pg(x), x), x=2))', REF.gamma_second_2);
  }

  // =========================================================================
  // 6. Invalid orders and poles
  // =========================================================================
  out('--- [6/8] Invalid orders and pole behaviour ---');
  {
    const ORDER_HINT = /阶数|整数|非负|order|integer/i;
    expectError('P6.01 non-integer order Psi(1,1/2) is rejected with an error', 'Psi(1, 1/2)', ORDER_HINT);
    expectError('P6.02 non-integer order Psi(x,1/2) is rejected with an error', 'Psi(x, 1/2)', ORDER_HINT);
    expectError('P6.03 negative order Psi(1,-1) is rejected with an error', 'Psi(1, -1)', ORDER_HINT);
    expectError('P6.04 negative order Psi(x,-2) is rejected with an error', 'Psi(x, -2)', ORDER_HINT);

    // Both undef and an explicit error are acceptable for poles (see comment above).
    domainCheck('P6.05 pole Psi(0,0) yields undef or error', 'Psi(0, 0)');
    domainCheck('P6.06 pole Psi(-2,0) yields undef or error', 'Psi(-2, 0)');
  }

  // =========================================================================
  // 7. gamma / factorial regression checks
  // =========================================================================
  out('--- [7/8] gamma / factorial regression checks ---');
  {
    expectExact('P7.01 gamma exact integers and half-integers unchanged', '[gamma(6), gamma(1/2), gamma(5/2), gamma(-1/2)]', '[120, sqrt(pi), 3/4*sqrt(pi), -2*sqrt(pi)]');
    approxCheck('P7.02 approx(gamma(1/3)) unchanged', 'approx(gamma(1/3))', REF.gamma_1_3, { tolAbs: GAMMA_1_3_TOL, tolRel: 0 });
    domainCheck('P7.03 gamma(0) pole unchanged (undef or error)', 'gamma(0)');
    domainCheck('P7.04 gamma(-3) pole unchanged (undef or error)', 'gamma(-3)');
    expectExact('P7.05 20! unchanged', '20!', '2432902008176640000');
    expectError('P7.06 (-1)! still rejected', '(-1)!');
    expectError('P7.07 (1/2)! still rejected', '(1/2)!');
    const rG200 = s.ask('approx(gamma(200))');
    check('P7.08 approx(gamma(200)) still returns the e372 BigFloat', resultOk(rG200) && rG200.res.includes('e372'), `got=${detailOf(rG200)}`);
    checkParse('P7.09 gamma(x) symbolic printing unchanged', 'gamma(x)', /^gamma\(x\)$/, 'gamma(x)');
  }

  // =========================================================================
  // 8. Exact values, euler_gamma and reserved zeta
  // =========================================================================
  out('--- [8/8] Exact values, euler_gamma and reserved zeta ---');
  {
    expectExact('E1 Psi(1,0) = -euler_gamma', 'Psi(1, 0)', '-euler_gamma');
    expectExact('E2 Psi(1,1) = pi^2/6', 'Psi(1, 1)', '1/6*pi^2');
    expectExact('E3 Psi(1,2) = -2*zeta(3)', 'Psi(1, 2)', '-2*zeta(3)');
    expectExact('E4 Psi(1,3) = pi^4/15', 'Psi(1, 3)', '1/15*pi^4');
    expectExact('E5 Psi(1/2,0) = -gamma - 2*ln(2)', 'Psi(1/2, 0)', '-2*ln(2) - euler_gamma');
    expectExact('E6 Psi(1/2,1) = pi^2/2', 'Psi(1/2, 1)', '1/2*pi^2');
    expectExact('E7 Psi(2,0) = 1 - gamma', 'Psi(2, 0)', '-euler_gamma + 1');
    expectExact('E8 Psi(2,2) = 2 - 2*zeta(3)', 'Psi(2, 2)', '-2*zeta(3) + 2');
    expectExact('E9 Psi(-1/2,0) = 2 - gamma - 2*ln(2)', 'Psi(-1/2, 0)', '-2*ln(2) - euler_gamma + 2');
    expectExact('E10 Psi(1,4) = -24*zeta(5)', 'Psi(1, 4)', '-24*zeta(5)');
    expectExact('E11 Psi(1/2,4) = -744*zeta(5)', 'Psi(1/2, 4)', '-744*zeta(5)');
    expectExact('E12 zeta(2) exact', 'zeta(2)', '1/6*pi^2');
    expectExact('E13 zeta(3) remains reserved/symbolic', 'zeta(3)', 'zeta(3)');
    expectExact('E14 euler_gamma prints as a constant', 'euler_gamma', 'euler_gamma');
    expectExact('E15 diff(euler_gamma,x) = 0', 'diff(euler_gamma, x)', '0');
    expectExact('E16 diff(Psi(1,1),x) = 0', 'diff(Psi(1, 1), x)', '0');
    expectExact('E17 diff(gamma(x),x=1) = -euler_gamma', 'diff(gamma(x), x=1)', '-euler_gamma');
    approxCheck('E18 approx(euler_gamma)', 'approx(euler_gamma)', 0.5772156649015329);
    approxCheck('E19 approx(zeta(3))', 'approx(zeta(3))', 1.2020569031595942);
    approxCheck('E20 approx(zeta(5))', 'approx(zeta(5))', 1.0369277551433699);
    const rPoleSin = s.ask('approx(Psi(sin(0), 0))');
    check('E21 approx(Psi(sin(0),0)) = undef', resultOk(rPoleSin) && rPoleSin.res === 'undef', `got=${JSON.stringify(rPoleSin.res)}`);
    const rPoleFloat = s.ask('approx(Psi(0.0, 0))');
    check('E22 approx(Psi(0.0,0)) = undef', resultOk(rPoleFloat) && rPoleFloat.res === 'undef', `got=${JSON.stringify(rPoleFloat.res)}`);
  }

  // =========================================================================
  // Summary
  // =========================================================================
  out('================================================================');
  out(`Summary: ${stats.passed} passed, ${stats.failed} failed, ${stats.warnings} warning(s)`);
  if (stats.failed > 0) {
    process.exit(1);
  }
  out('VERIFY_PSI_ALL_PASS');
})().catch(e => {
  out('FATAL: ' + (e && e.stack ? e.stack : e));
  process.exit(1);
});
