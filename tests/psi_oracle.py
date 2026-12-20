#!/usr/bin/env python3
"""Independent high-precision oracle for symSC's Psi(x, n) acceptance tests.

Psi(x, n) is the n-th derivative of the digamma function psi(x):
    Psi(x, 0) = psi(x),  Psi(x, n) = d^n/dx^n psi(x),  n = 0, 1, 2, ...
For n >= 1:
    Psi(x, n) = (-1)^(n+1) * n! * sum_{k=0..inf} 1/(x + k)^(n+1)

This file intentionally does not depend on mpmath/scipy.  It is a self-contained
`decimal`/`fractions` implementation used to cross-check the reference values in
tests/verify_psi.js.

Algorithm
---------
1. Bernoulli numbers B_{2k} are computed exactly as Fractions from
       B_0 = 1,  sum_{k=0..m} C(m+1, k) B_k = 0  (m >= 1).
2. For x > 0 (or any non-integer x) the recurrence
       psi(x)     = psi(x + 1) - 1/x
       Psi(x, n)  = Psi(x + 1, n) + (-1)^(n+1) * n! / x^(n+1)   (n >= 1)
   is iterated until X = x + m >= SHIFT (SHIFT = 20):
       psi(x)     = psi(X)     - sum_{j=0..m-1} 1/(x + j)
       Psi(x, n)  = Psi(X, n)  + (-1)^(n+1) n! sum_{j=0..m-1} 1/(x + j)^(n+1)
3. At X >= SHIFT the asymptotic (Euler-Maclaurin) expansion is used with
   M = 12 Bernoulli terms:
       psi(X)    ~ ln X - 1/(2X) - sum_{k=1..M} B_{2k} / (2k X^(2k))
       Psi(X, n) ~ (-1)^(n+1) [ (n-1)!/X^n + n!/(2 X^(n+1))
                    + sum_{k=1..M} B_{2k} (2k+n-1)! / ((2k)! X^(2k+n)) ]
   At X = 20, M = 12 the truncation error is below 1e-28.
4. x may be any rational non-integer, including negatives such as -1/2;
   non-positive integer x are poles and raise PoleError.
   (Only moderate negative shifts are practical; the table only needs -1/2.)

Precision / accuracy
--------------------
All Decimal arithmetic uses 80 significant digits.  Constants used only for
closed-form cross-checks are also computed here:
  * pi        via Machin's formula 16*atan(1/5) - 4*atan(1/239)
  * ln(2)     via Decimal.ln()
  * gamma     via Euler-Maclaurin at N=300, 16 Bernoulli terms
  * zeta(3), zeta(5) via Euler-Maclaurin at N=50, 16 Bernoulli terms
Observed agreement with mpmath 1.4.1 at 60 decimal digits is < 1e-28 for the
whole reference table.  The self-test tolerance below is 1e-24.

Reference-value provenance
--------------------------
The high-precision strings in REFERENCE were generated with mpmath 1.4.1
(mp.polygamma / mp.gamma / mp.zeta / mp.euler at 70 dps) and are independently
reproduced by this Decimal implementation.  Every value has a closed form or
an explicit asymptotic justification, recorded in the table.

Tolerances used by tests/verify_psi.js
--------------------------------------
* approx(Psi(...)) checks:  |got - ref| <= 1e-9 + 1e-9 * |ref|.
  symSC's fmt_dec prints at most 13 decimal places and its existing
  approx(gamma(1/3)) has ~4.8e-11 error; 1e-9 leaves ~20x headroom while still
  catching a wrong sign, wrong order, or wrong factorial factor.
* finite-difference cross-check of diff(gamma(x),x): absolute tolerance 1e-5
  using step h = 1e-4 (observed errors < 3e-7 with the current gamma approx).

Usage
-----
    python3 tests/psi_oracle.py            # self-test + reference table
    python3 tests/psi_oracle.py --json     # machine-readable reference data
    python3 tests/psi_oracle.py --mpmath   # require mpmath cross-check

If mpmath happens to be importable, the self-test also compares against
mp.polygamma automatically; otherwise that optional step is skipped.
"""

from __future__ import annotations

import json
import math
import sys
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache

DEC_PREC = 80
SHIFT = 20          # shift x into [SHIFT, ...) before the asymptotic expansion
M_BERNOULLI = 12    # number of Bernoulli pairs B_2..B_24 in the expansion
SELF_TOL = Decimal("1e-24")

# ---------------------------------------------------------------------------
# Exact Bernoulli numbers
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
def _bernoulli(max_n: int):
    """Return (B_0, ..., B_max_n) as exact Fractions (B_1 = -1/2)."""
    b = [Fraction(0)] * (max_n + 1)
    b[0] = Fraction(1)
    for m in range(1, max_n + 1):
        total = Fraction(0)
        for k in range(m):
            total += math.comb(m + 1, k) * b[k]
        b[m] = -total / (m + 1)
    return tuple(b)


def _bernoulli_dec(index: int) -> Decimal:
    b = _bernoulli(max(index, 2 * M_BERNOULLI))[index]
    return Decimal(b.numerator) / Decimal(b.denominator)


# ---------------------------------------------------------------------------
# Polygamma
# ---------------------------------------------------------------------------

class PoleError(ValueError):
    """Psi has a pole at non-positive integers x = 0, -1, -2, ..."""


def _to_fraction(x) -> Fraction:
    if isinstance(x, Fraction):
        return x
    if isinstance(x, Decimal):
        return Fraction(x)
    if isinstance(x, int) and not isinstance(x, bool):
        return Fraction(x)
    if isinstance(x, str):
        return Fraction(x.strip())
    raise TypeError(f"unsupported x type: {type(x)!r}")


def _asymptotic(x: Decimal, n: int) -> Decimal:
    """Asymptotic expansion for real x >= SHIFT (Decimal), n >= 0."""
    if n == 0:
        res = x.ln() - Decimal(1) / (2 * x)
        for k in range(1, M_BERNOULLI + 1):
            res -= _bernoulli_dec(2 * k) / (2 * k * (x ** (2 * k)))
        return res

    sign = 1 if n % 2 == 1 else -1          # (-1)^(n+1)
    inner = Decimal(math.factorial(n - 1)) / (x ** n)
    inner += Decimal(math.factorial(n)) / (2 * (x ** (n + 1)))
    for k in range(1, M_BERNOULLI + 1):
        factor = math.factorial(2 * k + n - 1) // math.factorial(2 * k)
        inner += _bernoulli_dec(2 * k) * Decimal(factor) / (x ** (2 * k + n))
    return Decimal(sign) * inner


def _polygamma_dec(x: Decimal, n: int) -> Decimal:
    if x >= SHIFT:
        return _asymptotic(x, n)

    # Shift upward with the recurrence until X = x + m >= SHIFT.
    xm = x
    if n == 0:
        recurrence = Decimal(0)
        while xm < SHIFT:
            recurrence += Decimal(1) / xm
            xm += 1
        return _asymptotic(xm, 0) - recurrence

    sign = 1 if n % 2 == 1 else -1          # (-1)^(n+1)
    fact_n = Decimal(math.factorial(n))
    recurrence = Decimal(0)
    while xm < SHIFT:
        recurrence += Decimal(1) / (xm ** (n + 1))
        xm += 1
    return _asymptotic(xm, n) + Decimal(sign) * fact_n * recurrence


def polygamma(x, n: int) -> Decimal:
    """Return Psi(x, n) for rational x and integer n >= 0 (80-digit Decimal)."""
    if isinstance(n, bool) or not isinstance(n, int) or n < 0:
        raise ValueError("order n must be a non-negative integer")
    xf = _to_fraction(x)
    if xf.denominator == 1 and xf.numerator <= 0:
        raise PoleError(f"Psi has a pole at x = {xf}")
    with localcontext() as ctx:
        ctx.prec = DEC_PREC
        xd = Decimal(xf.numerator) / Decimal(xf.denominator)
        return _polygamma_dec(xd, n)


def digamma(x) -> Decimal:
    return polygamma(x, 0)


# ---------------------------------------------------------------------------
# Constants used only for independent closed-form checks
# ---------------------------------------------------------------------------

def _pi_dec() -> Decimal:
    def atan_inv(m: int) -> Decimal:
        m = Decimal(m)
        term = Decimal(1) / m
        total = term
        k = 1
        m2 = m * m
        while True:
            term = -term / m2
            part = term / (2 * k + 1)
            if part == 0:
                break
            total += part
            k += 1
        return total

    return 16 * atan_inv(5) - 4 * atan_inv(239)


def _euler_gamma_dec() -> Decimal:
    # H_N - ln N - 1/(2N) + sum B_2k/(2k N^2k), N=300, 16 terms.
    n = 300
    mm = 16
    nd = Decimal(n)
    harmonic = sum((Decimal(1) / Decimal(k) for k in range(1, n + 1)), Decimal(0))
    res = harmonic - nd.ln() - Decimal(1) / (2 * nd)
    for k in range(1, mm + 1):
        res += _bernoulli_dec(2 * k) / (2 * k * (nd ** (2 * k)))
    return res


def _zeta_dec(s: int, n: int = 50, mm: int = 16) -> Decimal:
    # Euler-Maclaurin:
    # zeta(s) = sum_{k=1..N} k^-s + N^(1-s)/(s-1) - 1/(2 N^s)
    #           + sum_{k=1..M} B_2k/(2k)! * (s)_{2k-1} / N^(s+2k-1)
    sd = Decimal(s)
    nd = Decimal(n)
    total = sum((Decimal(1) / (Decimal(k) ** sd) for k in range(1, n + 1)), Decimal(0))
    total += (nd ** (1 - sd)) / (sd - 1) - Decimal(1) / (2 * (nd ** sd))
    for k in range(1, mm + 1):
        rising = Decimal(1)
        for j in range(2 * k - 1):
            rising *= sd + j
        total += _bernoulli_dec(2 * k) * rising / (Decimal(math.factorial(2 * k)) * (nd ** (sd + 2 * k - 1)))
    return total


@lru_cache(maxsize=None)
def constants():
    with localcontext() as ctx:
        ctx.prec = DEC_PREC
        pi = _pi_dec()
        ln2 = Decimal(2).ln()
        euler = _euler_gamma_dec()
        zeta3 = _zeta_dec(3)
        zeta5 = _zeta_dec(5)
    return {"pi": pi, "ln2": ln2, "euler": euler, "zeta3": zeta3, "zeta5": zeta5}


# ---------------------------------------------------------------------------
# Reference table (mpmath 1.4.1, 50 printed digits; reproduced by this oracle)
# ---------------------------------------------------------------------------

# (x as Fraction string, order n) -> (50-digit value, closed form / method)
REFERENCE = {
    ("1", 0): ("-0.57721566490153286060651209008240243104215933593992", "-gamma"),
    ("1/2", 0): ("-1.9635100260214234794409763329987555671931596046604", "-gamma - 2*ln(2)"),
    ("2", 0): ("0.42278433509846713939348790991759756895784066406008", "1 - gamma"),
    ("-1/2", 0): ("0.036489973978576520559023667001244432806840395339566", "2 - gamma - 2*ln(2)"),
    ("1", 1): ("1.6449340668482264364724151666460251892189499012068", "pi^2/6"),
    ("1/2", 1): ("4.9348022005446793094172454999380755676568497036204", "pi^2/2"),
    ("1", 2): ("-2.4041138063191885707994763230228999815299725846810", "-2*zeta(3)"),
    ("1", 3): ("6.4939394022668291490960221792470074166485057115124", "pi^4/15"),
    ("1/2", 3): ("97.409091034002437236440332688705111249727585672685", "pi^4"),
    ("1000000", 0): ("13.815510057964190770774615403106185245602640677804",
                     "asymptotic: ln(1e6) - 1/(2e6) - 1/(12e12) + ..."),
    ("1000000", 1): ("0.0000010000005000001666666666666333333333333571428571428",
                     "asymptotic: 1/x + 1/(2x^2) + 1/(6x^3) - ..."),
    ("2", 1): ("0.64493406684822643647241516664602518921894990120680", "pi^2/6 - 1"),
    ("2", 2): ("-0.40411380631918857079947632302289998152997258468100", "-2*(zeta(3)-1)"),
    ("1/2", 2): ("-16.828796644234319995596334261160299870709808092767", "-14*zeta(3)"),
    ("1", 4): ("-24.886266123440878231952771674968820033369942068046", "-24*zeta(5)"),
    ("1/2", 4): ("-771.47424982666722519053592192403342103446820410942", "-744*zeta(5)"),
    ("2", 3): ("0.49393940226682914909602217924700741664850571151236", "pi^4/15 - 6"),
    ("3", 0): ("0.92278433509846713939348790991759756895784066406008", "3/2 - gamma"),
    # Not required by the task, available as an extra reflection/recurrence check:
    ("-1/2", 1): ("8.9348022005446793094172454999380755676568497036204", "pi^2/2 + 4"),
}

# Derived constants used by verify_psi.js for derivative / regression checks.
DERIVED = {
    "sqrt_pi": ("1.7724538509055160272981674833411451827975494561224", "sqrt(pi)"),
    "gamma_prime_2": ("0.42278433509846713939348790991759756895784066406008", "Psi(2,0) = 1-gamma"),
    "gamma_prime_half": ("-3.4802309069132620269385951981443497500324293345038", "sqrt(pi)*Psi(1/2,0)"),
    "gamma_second_2": ("0.82368066085287938957776712283646455379404836957658", "Psi(2,0)^2+Psi(2,1)"),
    "gamma_second_half": ("15.580177442406252780674531285022824371525357191497", "sqrt(pi)*(Psi(1/2,0)^2+Psi(1/2,1))"),
    "d_inv_gamma_2": ("-0.42278433509846713939348790991759756895784066406008", "-Psi(2,0)"),
    "d_inv_gamma_half": ("1.1077919038728710231710353005636930766005982017098", "-Psi(1/2,0)/sqrt(pi)"),
    "d_ln_gamma_2": ("0.42278433509846713939348790991759756895784066406008", "Psi(2,0)"),
    "d_ln_gamma_half": ("-1.9635100260214234794409763329987555671931596046604", "Psi(1/2,0)"),
    "d_x_psi_2": ("1.7126524687949200123383182432096479473957404664737", "Psi(2,0)+2*Psi(2,1)"),
    "d_exp_psi_1": ("0.92356383167418138232350995398770391684693196326112", "exp(Psi(1,0))*Psi(1,1)"),
    "gamma_1_3": ("2.6789385347077476336556929409746776441286893779573", "gamma(1/3)"),
    "exp_neg_gamma": ("0.56145948356688516982414321479088078676571038692515", "exp(-gamma)"),
}


# ---------------------------------------------------------------------------
# Self-tests
# ---------------------------------------------------------------------------

def _closed_form_checks(c):
    """Return list of (name, oracle_value, closed_form_value)."""
    pi = c["pi"]
    ln2 = c["ln2"]
    gam = c["euler"]
    z3 = c["zeta3"]
    z5 = c["zeta5"]
    return [
        ("Psi(1,0) = -gamma", digamma("1"), -gam),
        ("Psi(1/2,0) = -gamma-2ln2", digamma("1/2"), -gam - 2 * ln2),
        ("Psi(2,0) = 1-gamma", digamma("2"), Decimal(1) - gam),
        ("Psi(-1/2,0) = 2-gamma-2ln2", digamma("-1/2"), Decimal(2) - gam - 2 * ln2),
        ("Psi(3,0) = 3/2-gamma", digamma("3"), Decimal(3) / 2 - gam),
        ("Psi(1,1) = pi^2/6", polygamma("1", 1), pi * pi / 6),
        ("Psi(1/2,1) = pi^2/2", polygamma("1/2", 1), pi * pi / 2),
        ("Psi(2,1) = pi^2/6-1", polygamma("2", 1), pi * pi / 6 - 1),
        ("Psi(1,2) = -2*zeta(3)", polygamma("1", 2), -2 * z3),
        ("Psi(2,2) = -2*(zeta(3)-1)", polygamma("2", 2), -2 * (z3 - 1)),
        ("Psi(1/2,2) = -14*zeta(3)", polygamma("1/2", 2), -14 * z3),
        ("Psi(1,3) = pi^4/15", polygamma("1", 3), pi ** 4 / 15),
        ("Psi(1/2,3) = pi^4", polygamma("1/2", 3), pi ** 4),
        ("Psi(2,3) = pi^4/15-6", polygamma("2", 3), pi ** 4 / 15 - 6),
        ("Psi(1,4) = -24*zeta(5)", polygamma("1", 4), -24 * z5),
        ("Psi(1/2,4) = -744*zeta(5)", polygamma("1/2", 4), -744 * z5),
        ("Psi(-1/2,1) = pi^2/2+4", polygamma("-1/2", 1), pi * pi / 2 + 4),
    ]


def _self_test(use_mpmath=None):
    """Run oracle-vs-reference and closed-form checks; return (ok, info)."""
    c = constants()
    problems = []
    max_ref_residual = Decimal(0)
    for (xs, n), (ref_s, form) in REFERENCE.items():
        got = polygamma(xs, n)
        residual = abs(got - Decimal(ref_s))
        max_ref_residual = max(max_ref_residual, residual)
        if residual > SELF_TOL:
            problems.append(f"REFERENCE mismatch Psi({xs},{n}) [{form}]: residual {residual:.3e}")

    max_closed_residual = Decimal(0)
    closed_lines = []
    for name, got, expected in _closed_form_checks(c):
        residual = abs(got - expected)
        max_closed_residual = max(max_closed_residual, residual)
        closed_lines.append((name, residual))
        if residual > SELF_TOL:
            problems.append(f"closed-form mismatch {name}: residual {residual:.3e}")

    # Pole / invalid-order behavior of the oracle itself.
    for xs, n in [(0, 0), (-2, 0), (0, 1), (-1, 3)]:
        try:
            polygamma(xs, n)
        except PoleError:
            pass
        else:
            problems.append(f"pole not detected for Psi({xs},{n})")
    try:
        polygamma("1", -1)
    except ValueError:
        pass
    else:
        problems.append("negative order not rejected")

    # Optional independent cross-check with mpmath.
    mpmath_info = None
    if use_mpmath is not False:
        try:
            import mpmath as mp  # type: ignore
        except ImportError:
            mpmath_info = "mpmath not installed; optional independent cross-check skipped"
        else:
            mp.mp.dps = 60
            max_mp_residual = Decimal(0)
            for (xs, n), _ in REFERENCE.items():
                if "/" in xs:
                    a, b = xs.split("/")
                    xv = mp.mpf(a) / mp.mpf(b)
                else:
                    xv = mp.mpf(xs)
                mv = mp.polygamma(n, xv)
                residual = abs(polygamma(xs, n) - Decimal(mp.nstr(mv, 60)))
                max_mp_residual = max(max_mp_residual, residual)
            if max_mp_residual > Decimal("1e-25"):
                problems.append(f"mpmath cross-check residual {max_mp_residual:.3e} > 1e-25")
            mpmath_info = f"mpmath {mp.__version__} cross-check: max residual {max_mp_residual:.3e}"

    info = {
        "max_reference_residual": max_ref_residual,
        "max_closed_form_residual": max_closed_residual,
        "closed_form": closed_lines,
        "mpmath": mpmath_info,
        "problems": problems,
    }
    return not problems, info


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def _json_payload():
    return {
        "description": "High-precision Psi(x,n) reference values for symSC; see tests/psi_oracle.py docstring for provenance and tolerances.",
        "reference": [
            {"x": xs, "n": n, "value": ref_s, "closed_form": form}
            for (xs, n), (ref_s, form) in REFERENCE.items()
        ],
        "derived": {k: {"value": v, "description": form} for k, (v, form) in DERIVED.items()},
    }


def main(argv=None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    if "--help" in argv or "-h" in argv:
        print(__doc__)
        return 0
    if "--json" in argv:
        print(json.dumps(_json_payload(), indent=2))
        return 0

    force_mpmath = "--mpmath" in argv
    ok, info = _self_test(use_mpmath=True if force_mpmath else None)

    if force_mpmath and info["mpmath"] and "not installed" in info["mpmath"]:
        print("ERROR: --mpmath requested but mpmath is not importable", file=sys.stderr)
        return 2

    print("=" * 78)
    print("Psi(x,n) reference table (mpmath 1.4.1 at 60 dps; oracle: Decimal recurrence+asymptotic)")
    print("=" * 78)
    print(f"{'Psi(x, n)':<22} {'value (30 significant digits)':<40} closed form / method")
    for (xs, n), (ref_s, form) in REFERENCE.items():
        shown = str(polygamma(xs, n))[:32]
        print(f"{'Psi(' + xs + ', ' + str(n) + ')':<22} {shown:<40} {form}")
    print()
    print("=" * 78)
    print("Self-test")
    print("=" * 78)
    print(f"max |oracle - recorded 50-digit reference| = {info['max_reference_residual']:.3e}")
    print(f"max |oracle - independent closed form|     = {info['max_closed_form_residual']:.3e}")
    print(f"self-test tolerance                        = {SELF_TOL:.0e}")
    if info["mpmath"]:
        print(info["mpmath"])
    if info["problems"]:
        for p in info["problems"]:
            print("PROBLEM:", p)
        print("ORACLE_SELF_TEST_FAILED")
        return 1
    print("ORACLE_SELF_TEST_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
