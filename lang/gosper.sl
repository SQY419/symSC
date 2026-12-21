# Gosper summation for rational hypergeometric terms.
#
# The control flow is deliberately kept in the DSL.  Polynomial arithmetic,
# gcd/extended gcd && the small rational linear systems use the same
# upoly/risch bridge as apart && integrate (see lib/risch.gs); no new
# native mathematical kernel is required.
#
# For a summand t(k), let
#       r(k) = t(k+1)/t(k) = p(k)/q(k).
# Gosper's normal form writes
#       r(k) = A(k)/B(k) * C(k+1)/C(k)
# with gcd(A(k), B(k+h)) = 1 for every h >= 0.  Solving
#       A(k)*x(k+1) - B(k-1)*x(k) = C(k)
# for a polynomial x gives
#       F(k) = t(k) * B(k-1)*x(k)/C(k),  F(k+1)-F(k) = t(k).
# The finite sum is then F(upper+1)-F(lower), written as
# t(upper)*(g(upper)+1)-t(lower)*g(lower).

native nk(e);
native nnum(e);
native nden(e);
native iszero(a);
native mknum(n, d);
native mkvar(v);
native mkadd(a, b);
native mkmul(a, b);
native mkpow(a, b);
native mkneg(a);
native sym_simp(e);
native solve_simp(e);
native integ_div(a, b);
native integ_clear_err();
native sys_subst(e, name, repl);
native isinf(e);
native risch_op(op, a, b, c);
native alg_op(op, a, b, c);
native hasx(e);

# Build a dense Q-polynomial from the numerator (which=1) || denominator
# (which=2) already loaded by risch_op(5, ...).  Symbolic coefficients are
# rejected for now: the linear algebra below works over Q.
fn gos_ir_upoly(which) {
    let d = risch_op(6, which, -1, 0);
    if (d < 0) { d = 0; }
    let id = risch_op(26, 2, d + 1, 0);
    let k = 0;
    while (k <= d) {
        let c = risch_op(6, which, k, 0);
        if (nk(c) != K_NUM) { return 0; }
        risch_op(28, 6, c, 0);
        risch_op(28, 7, id, k);
        k = k + 1;
    }
    risch_op(26, 4, id, 0);
    return id;
}

fn gos_const(c) {
    let id = risch_op(26, 2, 1, 0);
    risch_op(28, 6, c, 0);
    risch_op(28, 7, id, 0);
    risch_op(26, 4, id, 0);
    return id;
}

# p(k+s) for an upoly id.  Horner's rule; s must be a rational number.
fn gos_shift(p, s) {
    let d = risch_op(10, p, -1, 0);
    let lin = risch_op(27, 11, s, 0);
    let acc = gos_const(mknum(0, 1));
    let k = d;
    while (k >= 0) {
        acc = risch_op(26, 6, acc, lin);
        if (acc == 0) { return 0; }
        let c = risch_op(10, p, k, 0);
        let cp = gos_const(c);
        if (cp == 0) { return 0; }
        acc = risch_op(26, 7, acc, cp);
        if (acc == 0) { return 0; }
        k = k - 1;
    }
    return acc;
}

# p/q for the shifted summand, simplified far enough that the special
# factors which are common in hypergeometric terms (r^x, factorials) cancel.
fn gos_ratio(e, v) {
    let next = mkadd(mkvar(v), mknum(1, 1));
    let shifted = sys_subst(e, v, next);
    if (shifted == 0) { return 0; }
    let r = integ_div(shifted, e);
    if (r == 0) { return 0; }
    integ_clear_err();
    let full = alg_op(66, r, 0, 0);
    if (full != 0) { r = full; }
    return r;
}

fn gos_deg(p) {
    return risch_op(10, p, -1, 0);
}

fn gos_coef(p, k) {
    return risch_op(10, p, k, 0);
}

fn gos_mul(a, b) {
    if (a == 0 || b == 0) { return 0; }
    let r = risch_op(26, 6, a, b);
    if (r == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
    return r;
}

fn gos_quot(a, b) {
    if (a == 0 || b == 0) { return 0; }
    let r = risch_op(26, 10, a, b);
    if (r == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
    return r;
}

fn gos_gcd(a, b) {
    if (a == 0 || b == 0) { return 0; }
    let r = risch_op(26, 9, a, b);
    if (r == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
    return r;
}

fn gos_zero(p) {
    if (p == 0) { return 1; }
    return risch_op(10, p, -2, 0);
}

# Substitute a bound into an antidifference.  A simplified F(k) can develop
# a removable pole at a boundary (for example k/k! -> 1/(k-1)! at k=0), so
# the caller keeps the unsimplified product as a fallback.
fn gos_subst_ok(F, v, arg) {
    let r = sys_subst(F, v, arg);
    if (r == 0) { return 0; }
    if (nk(r) == K_UN) { return 0; }
    if (isinf(r) == 1) { return 0; }
    return r;
}

fn gos_eval_F(Fsimp, Fraw, v, arg) {
    let r = gos_subst_ok(Fsimp, v, arg);
    if (r != 0) { return r; }
    return gos_subst_ok(Fraw, v, arg);
}

# Try to find a rational antidifference.  Returns an expression (or 0 when
# this term is outside the implemented class).
fn gosper_try(e, b, en, v) {
    if (isinf(b) == 1 || isinf(en) == 1) { return 0; }

    # 1. r(k) = t(k+1)/t(k), then its numerator/denominator in Q[k].
    let ratio = gos_ratio(e, v);
    if (ratio == 0) { return 0; }
    if (sl_irf_collect(ratio) == 0) { return 0; }
    let num_ast = risch_op(33, 15, 1, 0);
    let den_ast = risch_op(33, 15, 2, 0);
    if (risch_op(5, num_ast, v, 1) == 0) { return 0; }
    if (risch_op(5, den_ast, v, 2) == 0) { return 0; }
    let p = gos_ir_upoly(1);
    let q = gos_ir_upoly(2);
    if (p == 0 || q == 0) { return gosper_const_try(e, b, en, v); }
    if (gos_zero(q) == 1) { return 0; }

    # 2. Reduce p/q && make q monic.
    let g0 = gos_gcd(p, q);
    if (g0 == 0) { return 0; }
    p = gos_quot(p, g0);
    q = gos_quot(q, g0);
    if (p == 0 || q == 0) { return 0; }
    let qd = gos_deg(q);
    let ql = gos_coef(q, qd);
    if (iszero(ql)) { return 0; }
    let inv = sl_qdiv(mknum(1, 1), ql);
    if (inv == 0) { return 0; }
    let A = risch_op(26, 16, p, inv);
    let B = risch_op(26, 16, q, inv);
    if (A == 0 || B == 0) { return 0; }
    let C = gos_const(mknum(1, 1));
    if (C == 0) { return 0; }

    # 3. Gosper normal form.  Candidate shifts only need to be inspected
    # as long as a common factor is found; the bounded scan keeps the
    # Scratch VM cost predictable.  A missed shift later makes the equation
    # fail its exact verification, so no incorrect answer is returned.
    let done = 0;
    let rounds = 0;
    while (done == 0 && rounds < 32) {
        rounds = rounds + 1;
        let h = 1;
        let found = 0;
        while (h <= 32 && found == 0) {
            let bh = gos_shift(B, h);
            if (bh == 0) { return 0; }
            let g = gos_gcd(A, bh);
            if (g == 0) { return 0; }
            if (gos_deg(g) > 0) { found = h; }
            h = h + 1;
        }
        if (found == 0) {
            done = 1;
        } else {
            let bh = gos_shift(B, found);
            if (bh == 0) { return 0; }
            let g = gos_gcd(A, bh);
            if (g == 0) { return 0; }
            A = gos_quot(A, g);
            let gm = gos_shift(g, 0 - found);
            if (gm == 0) { return 0; }
            B = gos_quot(B, gm);
            if (A == 0 || B == 0) { return 0; }
            let j = 1;
            while (j <= found) {
                let gj = gos_shift(g, 0 - j);
                if (gj == 0) { return 0; }
                C = gos_mul(C, gj);
                if (C == 0) { return 0; }
                j = j + 1;
            }
            if (gos_deg(C) > 64) { return 0; }
        }
    }
    if (done == 0) { return 0; }

    # 4. Shift B down by one for A*x(k+1)-B*x(k)=C.
    let Bm = gos_shift(B, -1);
    if (Bm == 0) { return 0; }
    let nA = gos_deg(A);
    let nB = gos_deg(Bm);
    let nC = gos_deg(C);
    let lcA = gos_coef(A, nA);
    let lcB = gos_coef(Bm, nB);
    if (iszero(lcA) || iszero(lcB)) { return 0; }

    # 5. Degree bound from the leading coefficients.
    let d = 0;
    let lcdiff = sl_qsub(lcA, lcB);
    if (nA != nB || iszero(lcdiff) == 0) {
        d = nC - nA;
        if (nB > nA) { d = nC - nB; }
    } else {
        if (nA == 0) {
            d = nC + 1;
        } else {
            let d1 = nC - nA + 1;
            let bn = gos_coef(Bm, nA - 1);
            let an = gos_coef(A, nA - 1);
            let d2 = sl_qdiv(sl_qsub(bn, an), lcA);
            let d2i = -1;
            if (iszero(d2)) {
                d2i = 0;
            } else {
                if (nk(d2) == K_NUM && nden(d2) == 1) {
                    d2i = nnum(d2);
                }
            }
            d = d1;
            if (d2i > d) { d = d2i; }
        }
    }
    if (d < 0 || d > 24) { return 0; }

    # 6. Coefficient-matching linear system for
    #    sum_j x_j [A(k)(k+1)^j - B(k)k^j] = C(k).
    let rows = nA + d;
    if (nB + d > rows) { rows = nB + d; }
    if (nC > rows) { rows = nC; }
    rows = rows + 1;
    let cols = d + 1;
    if (risch_op(28, 1, rows, cols) == 0) { return 0; }
    let kk = 0;
    while (kk <= nC) {
        let cc = gos_coef(C, kk);
        risch_op(28, 3, kk + 1, cc);
        kk = kk + 1;
    }
    let one = gos_const(mknum(1, 1));
    let pw1 = one;
    let pw0 = one;
    let xp1 = risch_op(27, 11, 1, 0);
    let xp0 = risch_op(27, 11, 0, 0);
    let j = 0;
    while (j <= d) {
        let t1 = gos_mul(A, pw1);
        let t2 = gos_mul(Bm, pw0);
        if (t1 == 0 || t2 == 0) { return 0; }
        let col = risch_op(26, 8, t1, t2);
        if (col == 0) { return 0; }
        let dc = gos_deg(col);
        let k2 = 0;
        while (k2 <= dc) {
            let cv = gos_coef(col, k2);
            risch_op(28, 2, k2 * cols + (j + 1), cv);
            k2 = k2 + 1;
        }
        if (j < d) {
            pw1 = gos_mul(pw1, xp1);
            pw0 = gos_mul(pw0, xp0);
            if (pw1 == 0 || pw0 == 0) { return 0; }
        }
        j = j + 1;
    }
    let gs = risch_op(28, 5, rows, cols);
    if (gs != 1) { return 0; }

    # 7. Read the polynomial solution && verify the difference equation
    # exactly.  This also catches a prematurely truncated normal form.
    let x = risch_op(26, 2, cols, 0);
    let j2 = 0;
    while (j2 <= d) {
        let sol = risch_op(19, 5, j2 + 1, 0);
        if (sol != 0) {
            risch_op(28, 6, sol, 0);
            risch_op(28, 7, x, j2);
        }
        j2 = j2 + 1;
    }
    risch_op(26, 4, x, 0);
    if (gos_zero(x) == 1) { return 0; }

    let xs = gos_shift(x, 1);
    if (xs == 0) { return 0; }
    let va = gos_mul(A, xs);
    let vb = gos_mul(Bm, x);
    if (va == 0 || vb == 0) { return 0; }
    let eq = risch_op(26, 8, va, vb);
    if (eq == 0) { return 0; }
    eq = risch_op(26, 8, eq, C);
    if (eq == 0 || gos_zero(eq) != 1) { return 0; }

    # 8. g(k)=B(k-1)*x(k)/C(k), reduced && monic-normalized.
    let gnum = gos_mul(Bm, x);
    if (gnum == 0) { return 0; }
    let gg = gos_gcd(gnum, C);
    if (gg == 0) { return 0; }
    gnum = gos_quot(gnum, gg);
    let gden = gos_quot(C, gg);
    if (gnum == 0 || gden == 0) { return 0; }
    let gd = gos_deg(gden);
    let glc = gos_coef(gden, gd);
    if (iszero(glc)) { return 0; }
    let gi = sl_qdiv(mknum(1, 1), glc);
    if (gi == 0) { return 0; }
    gnum = risch_op(26, 16, gnum, gi);
    gden = risch_op(26, 16, gden, gi);
    if (gnum == 0 || gden == 0) { return 0; }

    let gnum_ast = sl_irr_ast_from_upoly(gnum, v);
    let gden_ast = sl_irr_ast_from_upoly(gden, v);
    if (gnum_ast == 0 || gden_ast == 0) { return 0; }
    let gnode = mkmul(gnum_ast, mkpow(gden_ast, -1));
    if (gnode == 0) { return 0; }

    # 9. F(k)=t(k)*g(k) is the antidifference.  Simplify it before
    # substituting the bounds so removable poles (for example t(k)=k^3*2^k
    # with g(k) containing 1/k^3) cancel at k=0.
    if (gos_has_int_pole(e, gden_ast, b, en, v) == 1) {
        return alg_op(5, 0, 0, 0);
    }
    let Fraw = mkmul(e, gnode);
    if (Fraw == 0) { return 0; }
    let Fnode = Fraw;
    let Fs = alg_op(66, Fraw, 0, 0);
    if (Fs != 0) { Fnode = Fs; }
    let upper_arg = mkadd(en, mknum(1, 1));
    let Fu = gos_eval_F(Fnode, Fraw, v, upper_arg);
    let Fl = gos_eval_F(Fnode, Fraw, v, b);
    if (Fu == 0 || Fl == 0) { return 0; }
    let result = mkadd(Fu, mkneg(Fl));
    if (result == 0) { return 0; }
    let simplified = alg_op(66, result, 0, 0);
    if (simplified != 0) { result = simplified; }
    return result;
}

# Constant-x fallback: works when the ratio p(k)/q(k) has symbolic
# coefficients (the dense Q-polynomial bridge above rejects those).  Taking
# x(k) = 1/D with D = p(k) - q(k-1) constant gives
#       g(k) = q(k-1)/D,   F(k) = t(k)*g(k),
# and then r(k)*g(k+1) - g(k) = (p(k)-q(k-1))/D = 1 by construction.
fn gosper_const_try(e, b, en, v) {
    let ratio = gos_ratio(e, v);
    if (ratio == 0) { return 0; }
    if (sl_irf_collect(ratio) == 0) { return 0; }
    let P = risch_op(33, 15, 1, 0);
    let Q = risch_op(33, 15, 2, 0);
    if (P == 0 || Q == 0) { return 0; }
    let km1 = mkadd(mkvar(v), mknum(-1, 1));
    let Qm = sys_subst(Q, v, km1);
    if (Qm == 0) { return 0; }
    let D = mkadd(P, mkneg(Qm));
    let Ds = alg_op(66, D, 0, 0);
    if (Ds != 0) { D = Ds; }
    if (D == 0) { return 0; }
    if (hasx(D) != 0) { return 0; }
    if (iszero(D) == 1) { return 0; }
    let g = mkmul(Qm, mkpow(D, -1));
    if (g == 0) { return 0; }
    if (gos_has_int_pole(e, 0, b, en, v) == 1) {
        return alg_op(5, 0, 0, 0);
    }
    let Fraw = mkmul(e, g);
    if (Fraw == 0) { return 0; }
    let Fnode = Fraw;
    let Fs = alg_op(66, Fraw, 0, 0);
    if (Fs != 0) { Fnode = Fs; }
    let upper_arg = mkadd(en, mknum(1, 1));
    let Fu = gos_eval_F(Fnode, Fraw, v, upper_arg);
    let Fl = gos_eval_F(Fnode, Fraw, v, b);
    if (Fu == 0 || Fl == 0) { return 0; }
    let result = mkadd(Fu, mkneg(Fl));
    if (result == 0) { return 0; }
    let simplified = alg_op(66, result, 0, 0);
    if (simplified != 0) { result = simplified; }
    return result;
}

fn gos_term_is_pole(e, eden, v, kn) {
    if (eden != 0 && hasx(eden) == 1) {
        let dv = sys_subst(eden, v, kn);
        if (dv == 0 || nk(dv) == K_UN || is_zero_strong(dv) == 1) {
            return 1;
        }
    }
    let tv = sys_subst(e, v, kn);
    if (tv == 0 || nk(tv) == K_UN) { return 1; }
    let tvs = alg_op(66, tv, 0, 0);
    if (tvs != 0 && nk(tvs) == K_UN) { return 1; }
    return 0;
}

fn gos_check_poly_int_poles(poly, e, eden, lo, hi, v) {
    if (poly == 0 || hasx(poly) == 0) { return 0; }
    let rlist = solve_univariate(poly, v);
    integ_clear_err();
    if (rlist == 0 || nk(rlist) != K_LIST) { return 0; }
    let rcnt = la_op(15, 4, rlist, 0);
    let i = 1;
    while (i <= rcnt) {
        let rn = la_op(15, 5, rlist, i);
        if (nk(rn) == K_NUM && nden(rn) == 1) {
            let rv = nnum(rn);
            if (rv >= lo && rv <= hi) {
                if (gos_term_is_pole(e, eden, v, rn) == 1) { return 1; }
            }
        }
        i = i + 1;
    }
    return 0;
}

fn gos_has_int_pole(e, gden_ast, b, en, v) {
    if (nk(b) != K_NUM || nden(b) != 1 || nk(en) != K_NUM || nden(en) != 1) {
        return 0;
    }
    let lo = nnum(b);
    let hi = nnum(en);
    if (hi < lo) { return 0; }
    let eden = 0;
    if (sl_irf_collect(e) != 0) {
        eden = risch_op(33, 15, 2, 0);
    }
    integ_clear_err();
    if (hi - lo <= 1500) {
        let kv = lo;
        while (kv <= hi) {
            let kn = mknum(kv, 1);
            if (gos_term_is_pole(e, eden, v, kn) == 1) {
                integ_clear_err();
                return 1;
            }
            kv = kv + 1;
        }
        integ_clear_err();
        return 0;
    }
    if (gos_check_poly_int_poles(eden, e, eden, lo, hi, v) == 1) { return 1; }
    if (gos_check_poly_int_poles(gden_ast, e, eden, lo, hi, v) == 1) { return 1; }
    return 0;
}

# Public entry: keep native error state clean for the fallback numeric loop.
fn gosper_sum(e, b, en, v) {
    integ_clear_err();
    let r = gosper_try(e, b, en, v);
    integ_clear_err();
    return r;
}
