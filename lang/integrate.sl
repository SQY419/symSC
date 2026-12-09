# Simple symbolic integration for symSC.
#
# Basic table, linear substitution, log-derivative pattern and logarithmic
# substitution.  The constant of integration is omitted.

native nk(e);
native na(e);
native nb(e);
native nnum(e);
native nden(e);
native hasx(e);
native hasexplog(e);
native isvar(e, v);
native same(a, b);
native simp(e);
native mknum(n, d);
native mkvar(v);
native mkadd(a, b);
native mkmul(a, b);
native mkpow(a, b);
native mkpowexpr(a, b);
native mkneg(a);
native integ_lin_prep(e, v);
native integ_a();
native integ_monomial(e, v);
native integ_monocoef();
native integ_b();
native integ_func(k, e);
native integ_abs(e);
native integ_simp(e);
native integ_expand(e);
native integ_diff(e, v);
native integ_div(a, b);
native integ_rational_partial(e, v);
native integ_log_deriv_ext(e, v);
native integ_exp_rat(e, v);
native integ_subst(e, name, repl);
native integ_abs_to_var(e, name);
native integ_getvar();
native integ_setvar(name);
native integ_depth_get();
native integ_depth_inc();
native integ_depth_dec();
native integ_has_sqrt(e, name);
native integ_has_exp(e);
native integ_has_ln(e);
native integ_rules(e);
native integ_clear_err();
native integ_combine(e);
native integ_asin_form(e, v);
native integ_sqrt_quad(e, v);
native integ_atan_form(e, v);
native integ_x_over_sqrt(e, v);
native iszero(a);

fn i_pow(u, pn, pd, v) {
    if (integ_lin_prep(u, v) == 0) {
        return 0;
    }
    let a = integ_a();
    if (pn == -1 && pd == 1) {
        let l = integ_func(K_LN, integ_abs(u));
        return integ_simp(mkmul(l, mkpow(a, -1)));
    }
    let npn = pn + pd;
    let pw = mkpowexpr(u, mknum(npn, pd));
    let den = mkmul(a, mknum(npn, pd));
    return integ_simp(mkmul(pw, mkpow(den, -1)));
}

fn i_trig(kind, u, v) {
    if (integ_lin_prep(u, v) == 0) {
        return 0;
    }
    let a = integ_a();
    let f = 0;
    if (kind == K_SIN) {
        f = mkmul(mknum(-1, 1), integ_func(K_COS, u));
    }
    if (kind == K_COS) {
        f = integ_func(K_SIN, u);
    }
    if (kind == K_EXP) {
        f = integ_func(K_EXP, u);
    }
    if (kind == K_TAN) {
        f = mkmul(mknum(-1, 1), integ_func(K_LN, integ_abs(integ_func(K_COS, u))));
    }
    if (f == 0) {
        return 0;
    }
    return integ_simp(mkmul(f, mkpow(a, -1)));
}

fn i_ln(u, v) {
    if (integ_lin_prep(u, v) == 1) {
        let a = integ_a();
        let lg = integ_func(K_LN, u);
        let f = mkadd(mkmul(u, lg), mkneg(u));
        return integ_simp(mkmul(f, mkpow(a, -1)));
    }
    # Integration by parts for ln(g(x)): x*ln(g) - integral x*g'/g.
    let du = integ_diff(u, v);
    if (du == 0) {
        return 0;
    }
    let x = mkvar(v);
    let inner = integ_div(mkmul(x, du), u);
    if (inner == 0) {
        return 0;
    }
    let r = i(inner, v);
    if (r == 0) {
        return 0;
    }
    let uv = mkmul(x, integ_func(K_LN, u));
    return integ_simp(mkadd(uv, mkneg(r)));
}

fn i_atan(u, v) {
    if (integ_lin_prep(u, v) == 1) {
        let a = integ_a();
        let x = mkvar(v);
        let at = integ_func(K_ATAN, u);
        let den = mkadd(mknum(1, 1), mkpow(u, 2));
        let lg = integ_func(K_LN, den);
        let f = mkadd(mkmul(u, at), mkneg(mkmul(mknum(1, 2), lg)));
        return integ_simp(mkmul(f, mkpow(a, -1)));
    }
    let du = integ_diff(u, v);
    if (du == 0) {
        return 0;
    }
    let x = mkvar(v);
    let den = mkadd(mknum(1, 1), mkpow(u, 2));
    let inner = integ_div(mkmul(x, du), den);
    if (inner == 0) {
        return 0;
    }
    let r = i(inner, v);
    if (r == 0) {
        return 0;
    }
    let uv = mkmul(x, integ_func(K_ATAN, u));
    return integ_simp(mkadd(uv, mkneg(r)));
}

fn i_invtrig(kind, u, v) {
    if (integ_lin_prep(u, v) == 0) {
        return 0;
    }
    let a = integ_a();
    if (iszero(a) == 1) {
        return 0;
    }
    let one = mknum(1, 1);
    let rad = mkadd(one, mkneg(mkpow(u, 2)));
    let sq = integ_func(K_SQRT, rad);
    let term = mkmul(u, integ_func(kind, u));
    let f = 0;
    if (kind == K_ASIN) {
        f = mkadd(term, sq);
    }
    if (kind == K_ACOS) {
        f = mkadd(term, mkneg(sq));
    }
    if (f == 0) {
        return 0;
    }
    return integ_simp(mkmul(f, mkpow(a, -1)));
}

fn lin_slope(e, v) {
    if (nk(e) == K_VAR && isvar(e, v) == 1) {
        return mknum(1, 1);
    }
    if (nk(e) == K_MUL) {
        let a = na(e);
        let b = nb(e);
        if (hasx(a) == 0 && isvar(b, v) == 1) {
            return a;
        }
        if (hasx(b) == 0 && isvar(a, v) == 1) {
            return b;
        }
    }
    return 0;
}

fn is_simple_poly(e, v) {
    if (nk(e) == K_VAR && isvar(e, v) == 1) {
        return 1;
    }
    if (nk(e) == K_POW && nden(e) == 1 && nnum(e) >= 1 && isvar(na(e), v) == 1) {
        return 1;
    }
    if (nk(e) == K_MUL) {
        let a = na(e);
        let b = nb(e);
        if (hasx(a) == 0 && is_simple_poly(b, v) == 1) {
            return 1;
        }
        if (hasx(b) == 0 && is_simple_poly(a, v) == 1) {
            return 1;
        }
    }
    return 0;
}

fn is_elem_dv(e, v) {
    let k = nk(e);
    if (k == K_SIN || k == K_COS || k == K_EXP || k == K_POWE) {
        return 1;
    }
    if (k == K_POW && nden(e) == 1 && (nk(na(e)) == K_SIN || nk(na(e)) == K_COS)) {
        return 1;
    }
    return 0;
}

fn i_parts_try(u, dv, v) {
    if (is_simple_poly(u, v) == 0 || is_elem_dv(dv, v) == 0) {
        return 0;
    }
    let du = integ_diff(u, v);
    if (du == 0) {
        return 0;
    }
    let vp = i(dv, v);
    if (vp == 0) {
        return 0;
    }
    let inner = integ_simp(mkmul(vp, du));
    if (inner == 0) {
        return 0;
    }
    let rem = i(inner, v);
    if (rem == 0) {
        return 0;
    }
    return integ_simp(mkadd(mkmul(u, vp), mkneg(rem)));
}

fn i_parts(e, v) {
    if (nk(e) != K_MUL) {
        return 0;
    }
    let a = na(e);
    let b = nb(e);
    if (hasx(a) == 0) {
        let r = i_parts(b, v);
        if (r != 0) {
            return mkmul(a, r);
        }
    }
    if (hasx(b) == 0) {
        let r = i_parts(a, v);
        if (r != 0) {
            return mkmul(b, r);
        }
    }
    # Peel a numeric factor that mk_mul may have nested on either side.
    if (nk(a) == K_MUL) {
        let a1 = na(a);
        let a2 = nb(a);
        if (hasx(a1) == 0) {
            let r = i_parts(mkmul(a2, b), v);
            if (r != 0) {
                return mkmul(a1, r);
            }
        }
        if (hasx(a2) == 0) {
            let r = i_parts(mkmul(a1, b), v);
            if (r != 0) {
                return mkmul(a2, r);
            }
        }
    }
    if (nk(b) == K_MUL) {
        let b1 = na(b);
        let b2 = nb(b);
        if (hasx(b1) == 0) {
            let r = i_parts(mkmul(a, b2), v);
            if (r != 0) {
                return mkmul(b1, r);
            }
        }
        if (hasx(b2) == 0) {
            let r = i_parts(mkmul(a, b1), v);
            if (r != 0) {
                return mkmul(b2, r);
            }
        }
    }
    let r = i_parts_try(a, b, v);
    if (r != 0) {
        return r;
    }
    r = i_parts_try(b, a, v);
    if (r != 0) {
        return r;
    }
    r = i_parts_inv_try(a, b, v);
    if (r != 0) {
        return r;
    }
    return i_parts_inv_try(b, a, v);
}

fn i_exp_trig_try(ex, tr, v) {
    if (nk(tr) != K_SIN && nk(tr) != K_COS) {
        return 0;
    }
    let exp_arg = 0;
    if (nk(ex) == K_POWE && nk(na(ex)) == K_E) {
        exp_arg = nb(ex);
    }
    if (nk(ex) == K_EXP) {
        exp_arg = na(ex);
    }
    if (exp_arg == 0) {
        return 0;
    }
    let aa = lin_slope(exp_arg, v);
    if (iszero(aa) == 1) {
        return 0;
    }
    let bb = lin_slope(na(tr), v);
    if (iszero(bb) == 1) {
        return 0;
    }
    let st = integ_func(K_SIN, na(tr));
    let ct = integ_func(K_COS, na(tr));
    let den = integ_simp(mkadd(mkpow(aa, 2), mkpow(bb, 2)));
    if (den == 0) {
        return 0;
    }
    let num = 0;
    if (nk(tr) == K_COS) {
        num = integ_simp(mkadd(mkmul(aa, ct), mkmul(bb, st)));
    } else {
        num = integ_simp(mkadd(mkmul(aa, st), mkneg(mkmul(bb, ct))));
    }
    return integ_simp(integ_div(mkmul(ex, num), den));
}

fn i_exp_trig(e, v) {
    if (nk(e) != K_MUL) {
        return 0;
    }
    let a = na(e);
    let b = nb(e);
    let r = i_exp_trig_try(a, b, v);
    if (r != 0) {
        return r;
    }
    return i_exp_trig_try(b, a, v);
}

fn i_trig_sq(base, v) {
    let u = na(base);
    if (integ_lin_prep(u, v) == 0) {
        return 0;
    }
    let a = integ_a();
    if (iszero(a) == 1) {
        return 0;
    }
    let x = mkvar(v);
    let half = mkmul(mknum(1, 2), x);
    let s = integ_func(K_SIN, mkmul(mknum(2, 1), u));
    let den = mkmul(mknum(4, 1), a);
    let term = integ_div(s, den);
    if (term == 0) {
        return 0;
    }
    if (nk(base) == K_SIN) {
        return integ_simp(mkadd(half, mkneg(term)));
    }
    return integ_simp(mkadd(half, term));
}

fn is_atan_form(u, v) {
    let x = mkvar(v);
    let x2 = mkpow(x, 2);
    let one = mknum(1, 1);
    if (same(u, mkadd(one, x2)) == 1) {
        return 1;
    }
    if (same(u, mkadd(x2, one)) == 1) {
        return 1;
    }
    return 0;
}


fn log_deriv(e, v) {
    if (nk(e) != K_MUL) {
        return 0;
    }
    let a = na(e);
    let b = nb(e);
    let num = 0;
    let den = 0;
    if (nk(b) == K_POW && nnum(b) == -1 && nden(b) == 1) {
        den = na(b);
        num = a;
    }
    if (nk(a) == K_POW && nnum(a) == -1 && nden(a) == 1) {
        den = na(a);
        num = b;
    }
    if (den == 0) {
        return 0;
    }
    let df = integ_diff(den, v);
    if (df == 0) {
        return 0;
    }
    let c = 0;
    let dz = integ_simp(mkadd(num, mkneg(df)));
    if (same(num, simp(df)) == 1 || iszero(dz) == 1) {
        c = mknum(1, 1);
    } else {
        c = integ_div(num, df);
    }
    if (c == 0 || hasx(c) == 1) {
        return 0;
    }
    return mkmul(c, integ_func(K_LN, integ_abs(den)));
}

fn ln_subst(e, v) {
    if (nk(e) != K_MUL) {
        return 0;
    }
    let a = na(e);
    let b = nb(e);
    let g = 0;
    let h = 0;
    if (nk(a) == K_LN) {
        g = na(a);
        h = b;
    }
    if (nk(b) == K_LN) {
        g = na(b);
        h = a;
    }
    if (g == 0) {
        return 0;
    }
    let dg = integ_diff(g, v);
    if (dg == 0) {
        return 0;
    }
    let c = integ_div(h, dg);
    if (c == 0 || hasx(c) == 1) {
        return 0;
    }
    let lg = integ_func(K_LN, g);
    let f = mkadd(mkmul(g, lg), mkneg(g));
    return mkmul(c, f);
}

fn is_trig_node(e) {
    return nk(e) == K_SIN || nk(e) == K_COS;
}

fn i_trig_product_pair(a, b, v) {
    if (is_trig_node(a) == 0 || is_trig_node(b) == 0) {
        return 0;
    }
    let x = na(a);
    let y = na(b);
    let sum = mkadd(x, y);
    let diff = mkadd(x, mkneg(y));
    let half = mknum(1, 2);
    let one = 0;
    if (nk(a) == K_SIN && nk(b) == K_COS) {
        one = mkadd(integ_func(K_SIN, sum), integ_func(K_SIN, diff));
    }
    if (nk(a) == K_COS && nk(b) == K_SIN) {
        one = mkadd(integ_func(K_SIN, sum), integ_func(K_SIN, diff));
    }
    if (nk(a) == K_SIN && nk(b) == K_SIN) {
        one = mkadd(integ_func(K_COS, diff), mkneg(integ_func(K_COS, sum)));
    }
    if (nk(a) == K_COS && nk(b) == K_COS) {
        one = mkadd(integ_func(K_COS, diff), integ_func(K_COS, sum));
    }
    if (one == 0) {
        return 0;
    }
    return integ_simp(mkmul(half, one));
}

fn i_trig_product(e, v) {
    if (nk(e) != K_MUL) {
        return 0;
    }
    let a = na(e);
    let b = nb(e);
    if (hasx(a) == 0) {
        let r = i_trig_product(b, v);
        if (r != 0) {
            return mkmul(a, r);
        }
    }
    if (hasx(b) == 0) {
        let r = i_trig_product(a, v);
        if (r != 0) {
            return mkmul(b, r);
        }
    }
    let pair = i_trig_product_pair(a, b, v);
    if (pair != 0) {
        return pair;
    }
    if (nk(a) == K_MUL) {
        let r = i_trig_product(a, v);
        if (r != 0) {
            let t = integ_expand(mkmul(b, r));
            if (t != 0) {
                return t;
            }
        }
    }
    if (nk(b) == K_MUL) {
        let r = i_trig_product(b, v);
        if (r != 0) {
            let t = integ_expand(mkmul(a, r));
            if (t != 0) {
                return t;
            }
        }
    }
    return 0;
}

fn i_tan_pow(base, n, v) {
    let u = na(base);
    if (integ_lin_prep(u, v) == 0) {
        return 0;
    }
    let a = integ_a();
    if (iszero(a) == 1) {
        return 0;
    }
    let x = mkvar(v);
    let lg = integ_func(K_LN, integ_abs(integ_func(K_COS, u)));
    let p2 = x;
    let p1 = integ_simp(mkmul(mknum(-1, 1), integ_div(lg, a)));
    if (n == 1) {
        return p1;
    }
    let k = 2;
    while (k <= n) {
        let tp = mkpow(base, k - 1);
        let den = mkmul(a, mknum(k - 1, 1));
        let term = integ_div(tp, den);
        let cur = integ_simp(mkadd(term, mkneg(p2)));
        p2 = p1;
        p1 = cur;
        k = k + 1;
    }
    return p1;
}

fn i_sec_pow(base, n, v) {
    let u = na(base);
    if (integ_lin_prep(u, v) == 0) {
        return 0;
    }
    let a = integ_a();
    if (iszero(a) == 1) {
        return 0;
    }
    let sn = integ_func(K_SIN, u);
    let cs = integ_func(K_COS, u);
    let tn = integ_func(K_TAN, u);
    let ratio = integ_div(mkadd(mknum(1, 1), sn), cs);
    let i1 = integ_simp(integ_div(integ_func(K_LN, integ_abs(ratio)), a));
    if (n == 1) {
        return i1;
    }
    let i2 = integ_simp(integ_div(tn, a));
    if (n == 2) {
        return i2;
    }
    let p2 = i1;
    let p1 = i2;
    let k = 3;
    while (k <= n) {
        let sec = mkpow(base, 0 - (k - 2));
        let term1 = integ_div(mkmul(sec, tn), mkmul(a, mknum(k - 1, 1)));
        let coef = mknum(k - 2, k - 1);
        let term2 = integ_simp(mkmul(coef, p2));
        let cur = integ_simp(mkadd(term1, term2));
        p2 = p1;
        p1 = cur;
        k = k + 1;
    }
    return p1;
}

fn i_sin_cos_ratio_case(a, b, v) {
    if (nk(a) == K_POW && nnum(a) == 2 && nden(a) == 1 && nk(na(a)) == K_SIN
            && nk(b) == K_POW && nnum(b) == -3 && nden(b) == 1 && nk(na(b)) == K_COS) {
        if (same(na(na(a)), na(na(b))) == 1) {
            let c = na(b);
            let p3 = i_sec_pow(c, 3, v);
            let p1 = i_sec_pow(c, 1, v);
            if (p3 != 0 && p1 != 0) {
                return integ_simp(mkadd(p3, mkneg(p1)));
            }
        }
    }
    return 0;
}

fn i_sin_cos_ratio(e, v) {
    if (nk(e) != K_MUL) {
        return 0;
    }
    let a = na(e);
    let b = nb(e);
    let r = i_sin_cos_ratio_case(a, b, v);
    if (r != 0) {
        return r;
    }
    return i_sin_cos_ratio_case(b, a, v);
}

fn i_trig_sin3(e, v) {
    if (nk(e) != K_MUL) {
        return 0;
    }
    let a = na(e);
    let b = nb(e);
    let f1 = 0;
    let f2 = 0;
    let f3 = 0;
    if (nk(a) == K_MUL) {
        f1 = na(a);
        f2 = nb(a);
        f3 = b;
    } else {
        if (nk(b) == K_MUL) {
            f1 = a;
            f2 = na(b);
            f3 = nb(b);
        }
    }
    if (f1 == 0 || nk(f1) != K_SIN || nk(f2) != K_SIN || nk(f3) != K_SIN) {
        return 0;
    }
    let A = na(f1);
    let B = na(f2);
    let C = na(f3);
    let t1 = mkadd(C, mkadd(A, mkneg(B)));
    let t2 = mkadd(C, mkadd(mkneg(A), B));
    let t3 = mkadd(C, mkadd(A, B));
    let t4 = mkadd(C, mkadd(mkneg(A), mkneg(B)));
    let s1 = integ_func(K_SIN, t1);
    let s2 = integ_func(K_SIN, t2);
    let s3 = integ_func(K_SIN, t3);
    let s4 = integ_func(K_SIN, t4);
    let sum = mkadd(mkadd(s1, s2), mkneg(mkadd(s3, s4)));
    return integ_simp(mkmul(mknum(1, 4), sum));
}

fn i_parts_inv_try(u, dv, v) {
    let k = nk(u);
    if (k != K_ATAN && k != K_LN) {
        return 0;
    }
    if (is_simple_poly(dv, v) == 0) {
        return 0;
    }
    let du = integ_diff(u, v);
    if (du == 0) {
        return 0;
    }
    let vp = i(dv, v);
    if (vp == 0) {
        return 0;
    }
    let inner = integ_simp(mkmul(vp, du));
    if (inner == 0) {
        return 0;
    }
    let rem = i(inner, v);
    if (rem == 0) {
        return 0;
    }
    return integ_simp(mkadd(mkmul(u, vp), mkneg(rem)));
}

fn i_subst_sqrt(e, v) {
    if (integ_depth_get() >= 2) {
        return 0;
    }
    let k0 = nk(e);
    if (k0 != K_ATAN && k0 != K_ASIN && k0 != K_ACOS && k0 != K_SIN && k0 != K_COS && k0 != K_EXP) {
        if (k0 != K_MUL) {
            return 0;
        }
        if (nk(na(e)) != K_SIN && nk(na(e)) != K_COS && nk(nb(e)) != K_SIN && nk(nb(e)) != K_COS) {
            return 0;
        }
    }
    if (integ_has_sqrt(e, v) == 0) {
        return 0;
    }
    let t = mkvar("_t");
    let t2 = mkpow(t, 2);
    let ft = integ_subst(e, v, t2);
    if (ft == 0) {
        integ_clear_err();
        return 0;
    }
    ft = integ_abs_to_var(ft, "_t");
    if (ft == 0) {
        integ_clear_err();
        return 0;
    }
    ft = integ_simp(mkmul(ft, mkmul(mknum(2, 1), t)));
    let old = integ_getvar();
    integ_depth_inc();
    integ_setvar("_t");
    let rt = i(ft, "_t");
    integ_setvar(old);
    integ_depth_dec();
    if (rt == 0) {
        integ_clear_err();
        return 0;
    }
    let back = integ_subst(rt, "_t", integ_func(K_SQRT, mkvar(v)));
    if (back == 0) {
        integ_clear_err();
        return 0;
    }
    return integ_simp(back);
}

fn i_subst_exp(e, v) {
    if (integ_depth_get() >= 2) {
        return 0;
    }
    if (nk(e) != K_POW) {
        return 0;
    }
    if (integ_has_exp(e) == 0) {
        return 0;
    }
    let t = mkvar("_t");
    let lt = integ_func(K_LN, t);
    let ft = integ_subst(e, v, lt);
    if (ft == 0) {
        integ_clear_err();
        return 0;
    }
    let fr = integ_rules(ft);
    if (fr != 0) {
        ft = fr;
    }
    let fc = integ_combine(ft);
    if (fc != 0) {
        ft = fc;
    }
    ft = integ_simp(mkmul(ft, mkpow(t, -1)));
    let fcx = integ_combine(ft);
    if (fcx != 0) {
        ft = integ_simp(fcx);
    }
    let old = integ_getvar();
    integ_depth_inc();
    integ_setvar("_t");
    let rt = i(ft, "_t");
    integ_setvar(old);
    integ_depth_dec();
    if (rt == 0) {
        integ_clear_err();
        return 0;
    }
    let ev = mkpowexpr(mkvar("e"), mkvar(v));
    let back = integ_subst(rt, "_t", ev);
    if (back == 0) {
        integ_clear_err();
        return 0;
    }
    return integ_simp(back);
}

fn i(e, v) {
    if (hasx(e) == 0) {
        return mkmul(e, mkvar(v));
    }
    # These patterns must run before expansion: expand would split a
    # quotient such as (1+cos x)/(x+sin x) into two terms.
    let ld0 = log_deriv(e, v);
    if (ld0 != 0) {
        return ld0;
    }
    let ls0 = ln_subst(e, v);
    if (ls0 != 0) {
        return ls0;
    }
    let tp3 = i_trig_sin3(e, v);
    if (tp3 != 0) {
        return i(tp3, v);
    }
    let tp0 = i_trig_product(e, v);
    if (tp0 != 0) {
        return i(tp0, v);
    }
    let scr0 = i_sin_cos_ratio(e, v);
    if (scr0 != 0) {
        return scr0;
    }
    let et0 = i_exp_trig(e, v);
    if (et0 != 0) {
        return et0;
    }
    let sq0 = i_subst_sqrt(e, v);
    if (sq0 != 0) {
        return sq0;
    }
    let ex0 = i_subst_exp(e, v);
    if (ex0 != 0) {
        return ex0;
    }
    let pt0 = i_parts(e, v);
    if (pt0 != 0) {
        return pt0;
    }
    if (integ_has_ln(e) == 1) {
        let ldx0 = integ_log_deriv_ext(e, v);
        if (ldx0 != 0) {
            return ldx0;
        }
    }
    if (integ_has_exp(e) == 1) {
        let erx0 = integ_exp_rat(e, v);
        if (erx0 != 0) {
            return erx0;
        }
    }
    let ex = integ_expand(e);
    if (same(ex, e) == 0) {
        return i(ex, v);
    }
    let mono = integ_monomial(e, v);
    if (mono != 0) {
        let coef = integ_monocoef();
        let pw = i_pow(mkvar(v), nnum(mono), nden(mono), v);
        if (pw != 0) {
            return integ_simp(mkmul(coef, pw));
        }
    }
    let k = nk(e);
    if (k == K_ADD) {
        return mkadd(i(na(e), v), i(nb(e), v));
    }
    if (k == K_MUL) {
        let xs = integ_x_over_sqrt(e, v);
        if (xs != 0) {
            return xs;
        }
        if (hasx(na(e)) == 0) {
            return mkmul(na(e), i(nb(e), v));
        }
        if (hasx(nb(e)) == 0) {
            return mkmul(nb(e), i(na(e), v));
        }
        let ld = log_deriv(e, v);
        if (ld != 0) {
            return ld;
        }
        let ls = ln_subst(e, v);
        if (ls != 0) {
            return ls;
        }
        return integ_rational_partial(e, v);
    }
    if (k == K_VAR) {
        return i_pow(e, 1, 1, v);
    }
    if (k == K_POW) {
        if (hasx(na(e)) == 0) {
            return 0;
        }
        if (nnum(e) == 2 && nden(e) == 1 && (nk(na(e)) == K_SIN || nk(na(e)) == K_COS)) {
            let ts = i_trig_sq(na(e), v);
            if (ts != 0) {
                return ts;
            }
        }
        if (nk(na(e)) == K_TAN && nden(e) == 1 && nnum(e) >= 1) {
            let tp = i_tan_pow(na(e), nnum(e), v);
            if (tp != 0) {
                return tp;
            }
        }
        if (nk(na(e)) == K_COS && nden(e) == 1 && nnum(e) <= -1) {
            let sp = i_sec_pow(na(e), 0 - nnum(e), v);
            if (sp != 0) {
                return sp;
            }
        }
        if (nnum(e) == -1 && nden(e) == 1 && nk(na(e)) == K_SQRT) {
            let af = integ_asin_form(na(na(e)), v);
            if (af != 0) {
                return af;
            }
        }
        if (nnum(e) == -1 && nden(e) == 2) {
            let af2 = integ_asin_form(na(e), v);
            if (af2 != 0) {
                return af2;
            }
        }
        if (nnum(e) == 1 && nden(e) == 2) {
            let qf = integ_sqrt_quad(na(e), v);
            if (qf != 0) {
                return qf;
            }
        }
        if (nnum(e) == -1 && nden(e) == 1 && nk(na(e)) != K_SQRT) {
            let tf = integ_atan_form(na(e), v);
            if (tf != 0) {
                return tf;
            }
        }
        if (nnum(e) == -1 && nden(e) == 1 && is_atan_form(na(e), v) == 1) {
            return integ_func(K_ATAN, mkvar(v));
        }
        let ip = 0;
        if (nk(na(e)) == K_SQRT) {
            ip = i_pow(na(na(e)), nnum(e), nden(e) * 2, v);
        } else {
            ip = i_pow(na(e), nnum(e), nden(e), v);
        }
        if (ip != 0) {
            return ip;
        }
        return integ_rational_partial(e, v);
    }
    if (k == K_SQRT) {
        let u = na(e);
        let sqf = integ_sqrt_quad(u, v);
        if (sqf != 0) {
            return sqf;
        }
        if (nk(u) == K_POW) {
            let b = na(u);
            let pn = nnum(u);
            let pd = nden(u) * 2;
            return i_pow(b, pn, pd, v);
        }
        return i_pow(u, 1, 2, v);
    }
    if (k == K_POWE) {
        let ex2 = nb(e);
        if (nk(ex2) == K_NUM) {
            let b = na(e);
            let pn = nnum(ex2);
            let pd = nden(ex2);
            if (nk(b) == K_POW) {
                let bb = na(b);
                return i_pow(bb, nnum(b) * pn, nden(b) * pd, v);
            }
            return i_pow(b, pn, pd, v);
        }
        if (hasx(ex2) == 0) {
            let b = na(e);
            if (same(b, mkvar(v)) == 1) {
                if (nk(ex2) == K_NUM && nnum(ex2) == -1 && nden(ex2) == 1) {
                    return integ_func(K_LN, integ_abs(b));
                }
                let a1 = mkadd(ex2, mknum(1, 1));
                let pw = mkpowexpr(b, a1);
                return integ_simp(mkmul(pw, mkpow(a1, -1)));
            }
        }
        if (hasx(na(e)) == 0 && hasx(ex2) != 0) {
            if (integ_lin_prep(ex2, v) == 1) {
                let ca = integ_a();
                let b = na(e);
                let pw = mkpowexpr(b, ex2);
                let lnb = integ_func(K_LN, b);
                let den = mkmul(ca, lnb);
                return integ_simp(mkmul(pw, mkpow(den, -1)));
            }
        }
    }
    if (k == K_SIN || k == K_COS || k == K_TAN || k == K_EXP) {
        return i_trig(k, na(e), v);
    }
    if (k == K_LN) {
        return i_ln(na(e), v);
    }
    if (k == K_ATAN) {
        return i_atan(na(e), v);
    }
    if (k == K_ASIN || k == K_ACOS) {
        return i_invtrig(k, na(e), v);
    }
    return 0;
}

fn integrate(e, v) {
    let r = i(e, v);
    if (r == 0) {
        return 0;
    }
    return integ_simp(r);
}
