# Algebraic AST transforms compiled to VM bytecode:
#   op 1: pow2exp_rewrite(root)
#   op 2: tt_apply(root, mode)
#   op 3: tt_has_sym_den(root)
#   op 4: rationalize_expr(root)
#   op 5: apart_run(e, v)
#   op 6: sqt_sqrt_poly(root)

native nk(e);
native na(e);
native nb(e);
native nnum(e);
native nden(e);
native ntxt(e);
native iszero(a);
native isone(a);
native sign(a);
native eval_sgn(a);
native mknum(n, d);
native mkvar(v);
native mkadd(a, b);
native mkmul(a, b);
native mkpow(a, b);
native mkpowexpr(a, b);
native mkneg(a);
native integ_simp(e);
native integ_div(a, b);
native integ_combine(e);
native alg_op(op, a, b, c);
native nt_add(a, b);
native nt_sub(a, b);
native nt_mul(a, b);
native nt_div(a, b);
native nt_cmp(a, b);
native nt_abs(a);
native nt_len(a);
native nt_gcd(a, b);
native mkbig(t);

# ---- 1. pow2exp ---------------------------------------------------------

fn sl_p2e_walk(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_ADD) {
        return mkadd(sl_p2e_walk(na(n)), sl_p2e_walk(nb(n)));
    }
    if (k == K_MUL) {
        return mkmul(sl_p2e_walk(na(n)), sl_p2e_walk(nb(n)));
    }
    if (k == K_POW) {
        let b = sl_p2e_walk(na(n));
        if (b != 0 && iszero(b) == 0 && isone(b) == 0) {
            if (nnum(n) == 0) { return mknum(1, 1); }
            if (nnum(n) == 1 && nden(n) == 1) { return b; }
            let en = mknum(nnum(n), nden(n));
            let lb = alg_op(1, K_LN, b, 0);
            let ex = mkmul(en, lb);
            return alg_op(4, ex, 0, 0);
        }
        return n;
    }
    if (k == K_POWE) {
        let b2 = sl_p2e_walk(na(n));
        let e2 = sl_p2e_walk(nb(n));
        if (b2 == 0 || e2 == 0 || iszero(b2)) { return n; }
        if (nk(b2) == K_E) { return mkpowexpr(b2, e2); }
        if (isone(b2) || iszero(e2)) { return mknum(1, 1); }
        if (isone(e2)) { return b2; }
        let lb3 = alg_op(1, K_LN, b2, 0);
        let ex2 = mkmul(e2, lb3);
        return alg_op(4, ex2, 0, 0);
    }
    if (k == K_SQRT) {
        let b3 = sl_p2e_walk(na(n));
        if (b3 != 0 && iszero(b3) == 0 && isone(b3) == 0) {
            let half = mknum(1, 2);
            let lb4 = alg_op(1, K_LN, b3, 0);
            let ex3 = mkmul(half, lb4);
            return alg_op(4, ex3, 0, 0);
        }
        return n;
    }
    if (k == K_EXP || k == K_LN || k == K_ABS || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX) {
        return alg_op(1, k, sl_p2e_walk(na(n)), 0);
    }
    if (k == K_PSI) {
        return alg_op(68, sl_p2e_walk(na(n)), sl_p2e_walk(nb(n)), 0);
    }
    if (k == K_UNKNOWN) {
        let u = sl_p2e_walk(na(n));
        let nm = ntxt(n);
        if (nm == "sinh") {
            let eu = alg_op(4, u, 0, 0);
            let enu = alg_op(4, mkneg(u), 0, 0);
            return mkadd(mkmul(mknum(1, 2), eu), mkmul(mknum(-1, 2), enu));
        }
        if (nm == "cosh") {
            let eu = alg_op(4, u, 0, 0);
            let enu = alg_op(4, mkneg(u), 0, 0);
            return mkadd(mkmul(mknum(1, 2), eu), mkmul(mknum(1, 2), enu));
        }
        if (nm == "tanh") {
            let eu = alg_op(4, u, 0, 0);
            let enu = alg_op(4, mkneg(u), 0, 0);
            return mkmul(mkadd(eu, mkneg(enu)), mkpow(mkadd(eu, enu), -1));
        }
        if (nm == "asinh") {
            let rad = alg_op(1, K_SQRT, mkadd(mkpow(u, 2), mknum(1, 1)), 0);
            return alg_op(1, K_LN, mkadd(rad, u), 0);
        }
        if (nm == "acosh") {
            let rad = alg_op(1, K_SQRT, mkadd(mkpow(u, 2), mknum(-1, 1)), 0);
            return alg_op(1, K_LN, mkadd(rad, u), 0);
        }
        if (nm == "atanh") {
            let q = mkmul(mkadd(mknum(1, 1), u), mkpow(mkadd(mknum(1, 1), mkneg(u)), -1));
            return mkmul(mknum(1, 2), alg_op(1, K_LN, q, 0));
        }
        return alg_op(3, n, u, 0);
    }
    if (k == K_CMP) {
        return alg_op(9, sl_p2e_walk(na(n)), sl_p2e_walk(nb(n)), nnum(n));
    }
    if (k == K_VEC || k == K_LIST) {
        let cnt = nden(n);
        alg_op(8, 1, k, 0);
        let ci = 1;
        while (ci <= cnt) {
            alg_op(8, 2, sl_p2e_walk(alg_op(8, 4, n, ci)), 0);
            ci = ci + 1;
        }
        return alg_op(8, 3, 0, 0);
    }
    return n;
}

# ---- 2. trigtrans -------------------------------------------------------

fn sl_tt_sin(x) { return alg_op(1, K_SIN, x, 0); }
fn sl_tt_cos(x) { return alg_op(1, K_COS, x, 0); }
fn sl_tt_tan(x) { return alg_op(1, K_TAN, x, 0); }
fn sl_tt_neg(x) { return mkmul(mknum(-1, 1), x); }
fn sl_tt_div(a, b) { return mkmul(a, mkpow(b, -1)); }
fn sl_tt_half(x) { return mkmul(mknum(1, 2), x); }
fn sl_tt_double(x) { return mkmul(mknum(2, 1), x); }

fn sl_tt_one_minus_sq(f) {
    let sq = mkpow(f, 2);
    let nsq = sl_tt_neg(sq);
    return mkadd(mknum(1, 1), nsq);
}

fn sl_tt_has_sym_den(x) {
    if (x == 0) { return 0; }
    let k = nk(x);
    if (k == K_POW && nnum(x) < 0) {
        let b = na(x);
        let bk = nk(b);
        if (bk != K_NUM && bk != K_BIG && bk != K_FLOAT && bk != K_BIGFLOAT) {
            return 1;
        }
        return sl_tt_has_sym_den(b);
    }
    if (k == K_POWE) {
        let eb = nb(x);
        if (nk(eb) == K_NUM && nnum(eb) < 0) {
            let b = na(x);
            let bk = nk(b);
            if (bk != K_NUM && bk != K_BIG && bk != K_FLOAT && bk != K_BIGFLOAT) {
                return 1;
            }
        }
        if (sl_tt_has_sym_den(na(x)) == 1) { return 1; }
        return sl_tt_has_sym_den(eb);
    }
    if (k == K_ADD || k == K_MUL || k == K_CMP) {
        if (sl_tt_has_sym_den(na(x)) == 1) { return 1; }
        return sl_tt_has_sym_den(nb(x));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN) {
        return sl_tt_has_sym_den(na(x));
    }
    if (k == K_PSI) {
        if (sl_tt_has_sym_den(na(x)) == 1) { return 1; }
        return sl_tt_has_sym_den(nb(x));
    }
    return 0;
}

fn sl_tt_simple_var_rec(x) {
    if (x == 0) { return 0; }
    let k = nk(x);
    if (k == K_VAR) { return 2; }
    if (k == K_NUM || k == K_BIG) { return 1; }
    if (k == K_MUL) {
        let r1 = sl_tt_simple_var_rec(na(x));
        if (r1 == 0) { return 0; }
        let r2 = sl_tt_simple_var_rec(nb(x));
        if (r2 == 0) { return 0; }
        if (r1 == 2 || r2 == 2) { return 2; }
        return 1;
    }
    if (k == K_POW) {
        return sl_tt_simple_var_rec(na(x));
    }
    return 0;
}

fn sl_tt_is_simple_var_arg(x) {
    if (sl_tt_simple_var_rec(x) == 2) { return 1; }
    return 0;
}

# True when the argument has the shape u/2 (a numeric coefficient 1/2).
# This is the representation produced by the Risch trig normalizer.
fn sl_tt_is_half_arg(x) {
    if (nk(x) == K_MUL) {
        let a = na(x);
        let b = nb(x);
        if (nk(a) == K_NUM && nden(a) == 2 && (nnum(a) == 1 || nnum(a) == 0 - 1)) { return 1; }
        if (nk(b) == K_NUM && nden(b) == 2 && (nnum(b) == 1 || nnum(b) == 0 - 1)) { return 1; }
    }
    return 0;
}

fn sl_tt_multi_angle(kind, arg, m) {
    let su = sl_tt_sin(arg);
    let cu = sl_tt_cos(arg);
    let sk = su;
    let ck = cu;
    let j = 2;
    while (j <= m) {
        let ns = mkadd(mkmul(sk, cu), mkmul(ck, su));
        let nc = mkadd(mkmul(ck, cu), sl_tt_neg(mkmul(sk, su)));
        sk = ns;
        ck = nc;
        j = j + 1;
    }
    if (kind == K_SIN) { return sk; }
    return ck;
}

fn sl_tt_texpand_trig(kind, arg) {
    let ak = nk(arg);
    if (ak == K_ADD) {
        let a = na(arg);
        let b = nb(arg);
        if (kind == K_SIN) {
            return mkadd(mkmul(sl_tt_sin(a), sl_tt_cos(b)), mkmul(sl_tt_cos(a), sl_tt_sin(b)));
        }
        if (kind == K_COS) {
            return mkadd(mkmul(sl_tt_cos(a), sl_tt_cos(b)), sl_tt_neg(mkmul(sl_tt_sin(a), sl_tt_sin(b))));
        }
        if (kind == K_TAN) {
            let ta = sl_tt_tan(a);
            let tb = sl_tt_tan(b);
            let num = mkadd(ta, tb);
            let den = mkadd(mknum(1, 1), sl_tt_neg(mkmul(ta, tb)));
            return sl_tt_div(num, den);
        }
        return 0;
    }
    if (ak == K_MUL) {
        let a = na(arg);
        let b = nb(arg);
        let n = 0;
        let u = 0;
        if (nk(a) == K_NUM && nden(a) == 1 && (nnum(a) >= 2 || nnum(a) <= -2)) {
            n = nnum(a);
            u = b;
        } else {
            if (nk(b) == K_NUM && nden(b) == 1 && (nnum(b) >= 2 || nnum(b) <= -2)) {
                n = nnum(b);
                u = a;
            }
        }
        let m = n;
        if (m < 0) { m = 0 - m; }
        if (u != 0 && m <= alg_op(7, 8, 0, 0)) {
            if (kind == K_SIN || kind == K_COS) {
                let r = sl_tt_multi_angle(kind, u, m);
                if (n < 0 && kind == K_SIN) { r = sl_tt_neg(r); }
                return r;
            }
            if (kind == K_TAN) {
                let t1 = sl_tt_tan(u);
                let pn = mknum(0, 1);
                let qn = mknum(1, 1);
                let j = 1;
                while (j <= m) {
                    let np = mkadd(pn, mkmul(t1, qn));
                    let nq = mkadd(qn, sl_tt_neg(mkmul(t1, pn)));
                    pn = np;
                    qn = nq;
                    j = j + 1;
                }
                let ep = alg_op(7, 1, pn, 0);
                if (ep != 0) { pn = ep; }
                let eq = alg_op(7, 1, qn, 0);
                if (eq != 0) { qn = eq; }
                let tk = sl_tt_div(pn, qn);
                if (n < 0) { tk = sl_tt_neg(tk); }
                return tk;
            }
        }
    }
    return 0;
}

fn sl_tt_linear_pow(kind, arg) {
    let c2 = sl_tt_cos(sl_tt_double(arg));
    if (kind == K_SIN) {
        return mkmul(mknum(1, 2), mkadd(mknum(1, 1), sl_tt_neg(c2)));
    }
    if (kind == K_COS) {
        return mkmul(mknum(1, 2), mkadd(mknum(1, 1), c2));
    }
    return 0;
}

# Count trig factors in a Mul tree; return -1 if any non-Num/Sin/Cos or >2 trig factors.
fn sl_tt_mul_count(x) {
    let k = nk(x);
    if (k == K_MUL) {
        let c1 = sl_tt_mul_count(na(x));
        if (c1 < 0) { return -1; }
        let c2 = sl_tt_mul_count(nb(x));
        if (c2 < 0) { return -1; }
        if (c1 + c2 > 2) { return -1; }
        return c1 + c2;
    }
    if (k == K_NUM) { return 0; }
    if (k == K_SIN || k == K_COS) { return 1; }
    return -1;
}

fn sl_tt_mul_first(x) {
    let k = nk(x);
    if (k == K_MUL) {
        let r = sl_tt_mul_first(na(x));
        if (r != 0) { return r; }
        return sl_tt_mul_first(nb(x));
    }
    if (k == K_SIN || k == K_COS) { return x; }
    return 0;
}

fn sl_tt_mul_last(x) {
    let k = nk(x);
    if (k == K_MUL) {
        let r = sl_tt_mul_last(nb(x));
        if (r != 0) { return r; }
        return sl_tt_mul_last(na(x));
    }
    if (k == K_SIN || k == K_COS) { return x; }
    return 0;
}

fn sl_tt_mul_num(x, acc) {
    let k = nk(x);
    if (k == K_MUL) {
        let a1 = sl_tt_mul_num(na(x), acc);
        return sl_tt_mul_num(nb(x), a1);
    }
    if (k == K_NUM) {
        return alg_op(11, 1, acc, x);
    }
    return acc;
}

fn sl_tt_linear_mul(n) {
    if (sl_tt_mul_count(n) != 2) { return n; }
    let t1 = sl_tt_mul_first(n);
    let t2 = sl_tt_mul_last(n);
    let acc = sl_tt_mul_num(n, mknum(1, 1));
    let a1 = na(t1);
    let a2 = na(t2);
    let k1 = nk(t1);
    let k2 = nk(t2);
    let res = 0;
    if (k1 == K_SIN && k2 == K_SIN) {
        let d = mkadd(a1, sl_tt_neg(a2));
        let s = mkadd(a1, a2);
        res = mkmul(mknum(1, 2), mkadd(sl_tt_cos(d), sl_tt_neg(sl_tt_cos(s))));
    } else {
        if (k1 == K_COS && k2 == K_COS) {
            let d = mkadd(a1, sl_tt_neg(a2));
            let s = mkadd(a1, a2);
            res = mkmul(mknum(1, 2), mkadd(sl_tt_cos(d), sl_tt_cos(s)));
        } else {
            let s = mkadd(a1, a2);
            let d = mkadd(a1, sl_tt_neg(a2));
            res = mkmul(mknum(1, 2), mkadd(sl_tt_sin(s), sl_tt_sin(d)));
        }
    }
    if (nnum(acc) != nden(acc)) {
        res = mkmul(acc, res);
    }
    return res;
}

fn sl_tt_collect_mul(n) {
    if (sl_tt_mul_count(n) != 2) { return n; }
    let a = sl_tt_mul_first(n);
    let b = sl_tt_mul_last(n);
    let ka = nk(a);
    let kb = nk(b);
    if (!((ka == K_SIN && kb == K_COS) || (ka == K_COS && kb == K_SIN))) { return n; }
    if (alg_op(6, na(a), na(b), 0) == 0) { return n; }
    let acc = sl_tt_mul_num(n, mknum(1, 1));
    let s2 = sl_tt_sin(sl_tt_double(na(a)));
    let cn = nnum(acc);
    let cd = nden(acc);
    if (cn == 2 * cd) { return s2; }
    if (cn == cd) { return mkmul(mknum(1, 2), s2); }
    return mkmul(alg_op(11, 3, acc, 0), s2);
}

fn sl_tt_rewrite_pow(kind, arg, mode) {
    if (mode == 7) {
        if (kind == K_SIN) { return sl_tt_one_minus_sq(sl_tt_cos(arg)); }
        if (kind == K_TAN) {
            let c = sl_tt_cos(arg);
            return sl_tt_div(sl_tt_one_minus_sq(c), mkpow(c, 2));
        }
        return 0;
    }
    if (mode == 8) {
        if (kind == K_COS) { return sl_tt_one_minus_sq(sl_tt_sin(arg)); }
        if (kind == K_TAN) {
            let s = sl_tt_sin(arg);
            return sl_tt_div(mkpow(s, 2), sl_tt_one_minus_sq(s));
        }
        return 0;
    }
    if (mode == 9) {
        let sp = alg_op(7, 4, K_TAN, arg);
        if (sp != 0 && nk(sp) == K_UN) {
            let sp2 = alg_op(7, 4, kind, arg);
            if (sp2 != 0) { return mkpow(sp2, 2); }
        }
        if (kind == K_SIN) {
            let t2 = mkpow(sl_tt_tan(arg), 2);
            return sl_tt_div(t2, mkadd(mknum(1, 1), t2));
        }
        if (kind == K_COS) {
            let t2 = mkpow(sl_tt_tan(arg), 2);
            return sl_tt_div(mknum(1, 1), mkadd(mknum(1, 1), t2));
        }
    }
    return 0;
}

fn sl_tt_tp_count(x) {
    let k = nk(x);
    if (k == K_MUL) {
        return sl_tt_tp_count(na(x)) + sl_tt_tp_count(nb(x));
    }
    if (k == K_SIN || k == K_COS) { return 1; }
    return 0;
}

fn sl_tt_tp_trig(x) {
    let k = nk(x);
    if (k == K_MUL) {
        let r = sl_tt_tp_trig(na(x));
        if (r != 0) { return r; }
        return sl_tt_tp_trig(nb(x));
    }
    if (k == K_SIN || k == K_COS) { return x; }
    return 0;
}

fn sl_tt_tp_coeff(x) {
    let k = nk(x);
    if (k == K_SIN || k == K_COS) { return 0; }
    if (k == K_MUL) {
        let c1 = sl_tt_tp_coeff(na(x));
        let c2 = sl_tt_tp_coeff(nb(x));
        if (c1 == 0) { return c2; }
        if (c2 == 0) { return c1; }
        return mkmul(c1, c2);
    }
    return x;
}

fn sl_tt_collect_add(n) {
    if (nk(n) != K_ADD) { return n; }
    let t1 = na(n);
    let t2 = nb(n);
    if (nk(t1) == K_ADD || nk(t2) == K_ADD) { return n; }
    if (sl_tt_tp_count(t1) != 1 || sl_tt_tp_count(t2) != 1) { return n; }
    let tf1 = sl_tt_tp_trig(t1);
    let tf2 = sl_tt_tp_trig(t2);
    let k1 = nk(tf1);
    let k2 = nk(tf2);
    if (k1 == k2) { return n; }
    let a1 = na(tf1);
    let a2 = na(tf2);
    if (alg_op(6, a1, a2, 0) == 0) { return n; }
    let c1 = sl_tt_tp_coeff(t1);
    if (c1 == 0) { c1 = mknum(1, 1); }
    let c2 = sl_tt_tp_coeff(t2);
    if (c2 == 0) { c2 = mknum(1, 1); }
    let A = c1;
    let B = c2;
    if (k1 == K_COS) { A = c2; B = c1; }
    if (iszero(A) || iszero(B) || alg_op(7, 6, A, 0) == 1 || alg_op(7, 6, B, 0) == 1 || alg_op(7, 6, a1, 0) == 1) {
        return n;
    }
    let sa = alg_op(11, 2, A, 0);
    if (sa != 1 && sa != -1) { return n; }
    let amp = alg_op(1, K_SQRT, mkadd(mkpow(A, 2), mkpow(B, 2)), 0);
    let ph = alg_op(1, K_ATAN, mkmul(B, mkpow(A, -1)), 0);
    if (sa == -1) {
        let pin = alg_op(7, 10, 0, 0);
        ph = mkadd(ph, pin);
    }
    let sph = alg_op(7, 3, ph, 0);
    if (sph != 0) { ph = sph; }
    return mkmul(amp, sl_tt_sin(mkadd(a1, ph)));
}

fn sl_tt_walk(n, mode) {
    let k = nk(n);
    if (k == K_ADD) {
        let am = mkadd(sl_tt_walk(na(n), mode), sl_tt_walk(nb(n), mode));
        if (mode == 6) { am = sl_tt_collect_add(am); }
        return am;
    }
    if (k == K_MUL) {
        let m = mkmul(sl_tt_walk(na(n), mode), sl_tt_walk(nb(n), mode));
        if (mode == 2) { m = sl_tt_linear_mul(m); }
        if (mode == 6) { m = sl_tt_collect_mul(m); }
        return m;
    }
    if (k == K_POW) {
        let base = na(n);
        let bk = nk(base);
        let expn = nnum(n);
        let expd = nden(n);
        if (mode == 2 && expn == 2 && expd == 1 && (bk == K_SIN || bk == K_COS)) {
            return sl_tt_linear_pow(bk, sl_tt_walk(na(base), mode));
        }
        if (mode == 7 && expn >= 4 && expn % 2 == 0 && expd == 1 && (bk == K_SIN || bk == K_COS) && expn <= alg_op(7, 8, 0, 0)) {
            let earg = sl_tt_walk(na(base), mode);
            if (expn > 12 && sl_tt_is_simple_var_arg(earg) == 1) {
                let s0 = alg_op(7, 2, earg, 0);
                if (s0 != 0) { earg = s0; }
            }
            let ep = alg_op(10, bk, earg, expn);
            if (ep != 0) { return ep; }
            return mkpow(sl_tt_walk(base, mode), expn);
        }
        if (mode >= 7 && mode <= 9 && expn == 2 && expd == 1 && bk >= K_SIN && bk <= K_TAN) {
            let rp = sl_tt_rewrite_pow(bk, sl_tt_walk(na(base), mode), mode);
            if (rp != 0) { return rp; }
            return mkpow(sl_tt_walk(base, mode), expn);
        }
        return mkpow(sl_tt_walk(base, mode), expn);
    }
    if (k == K_POWE) {
        return mkpowexpr(sl_tt_walk(na(n), mode), sl_tt_walk(nb(n), mode));
    }
    if (k == K_SIN || k == K_COS || k == K_TAN) {
        let arg = sl_tt_walk(na(n), mode);
        if (mode == 10) {
            if (k == K_TAN && sl_tt_is_half_arg(arg) == 1) {
                let sn = sl_tt_sin(arg);
                let cs = sl_tt_cos(arg);
                return sl_tt_div(sn, cs);
            }
            return alg_op(2, k, arg, 0);
        }
        if (mode == 1) {
            let te = sl_tt_texpand_trig(k, arg);
            if (te != 0) { return te; }
            return alg_op(2, k, arg, 0);
        }
        if (mode == 3) {
            if (k == K_SIN) {
                let half = mkmul(mknum(1, 2), mkvar("pi"));
                return sl_tt_cos(mkadd(half, sl_tt_neg(arg)));
            }
            return alg_op(2, k, arg, 0);
        }
        if (mode == 4) {
            if (k == K_COS) {
                let half = mkmul(mknum(1, 2), mkvar("pi"));
                return sl_tt_sin(mkadd(half, arg));
            }
            return alg_op(2, k, arg, 0);
        }
        if (mode == 5) {
            let ha = sl_tt_half(arg);
            let sp = alg_op(7, 4, K_TAN, ha);
            if (sp != 0 && nk(sp) == K_UN) {
                let sp2 = alg_op(7, 4, k, arg);
                if (sp2 != 0) { return sp2; }
            }
            let t = sl_tt_tan(ha);
            let t2 = mkmul(t, t);
            let one = mknum(1, 1);
            if (k == K_SIN) {
                return sl_tt_div(mkmul(mknum(2, 1), t), mkadd(one, t2));
            }
            if (k == K_COS) {
                return sl_tt_div(mkadd(one, sl_tt_neg(t2)), mkadd(one, t2));
            }
            return sl_tt_div(mkmul(mknum(2, 1), t), mkadd(one, sl_tt_neg(t2)));
        }
        return alg_op(2, k, arg, 0);
    }
    if (k >= K_SIN && k <= K_ATAN) {
        return alg_op(2, k, sl_tt_walk(na(n), mode), 0);
    }
    if (k == K_PSI) {
        return alg_op(68, sl_tt_walk(na(n), mode), sl_tt_walk(nb(n), mode), 0);
    }
    if (k == K_UNKNOWN) {
        return alg_op(3, n, sl_tt_walk(na(n), mode), 0);
    }
    if (k == K_CMP) {
        return alg_op(9, sl_tt_walk(na(n), mode), sl_tt_walk(nb(n), mode), nnum(n));
    }
    if (k == K_VEC || k == K_LIST) {
        let cnt = nden(n);
        alg_op(8, 1, k, 0);
        let ci = 1;
        while (ci <= cnt) {
            alg_op(8, 2, sl_tt_walk(alg_op(8, 4, n, ci), mode), 0);
            ci = ci + 1;
        }
        return alg_op(8, 3, 0, 0);
    }
    return n;
}

fn sl_tt_apply(root, mode) {
    alg_op(7, 9, 0, 0);
    let out = sl_tt_walk(root, mode);
    if (out != 0 && mode == 7 && nk(root) == K_POW && nnum(root) > 12 && nnum(root) % 2 == 0 && nnum(root) <= alg_op(7, 8, 0, 0)) {
        let rb = na(root);
        let rbk = nk(rb);
        if (rbk == K_SIN || rbk == K_COS) {
            let ea = sl_tt_walk(na(rb), mode);
            if (sl_tt_is_simple_var_arg(ea) == 1) {
                alg_op(7, 9, 1, 0);
            }
        }
    }
    return out;
}

# ---- 3. rationalize -----------------------------------------------------

fn sl_ra_has_sqrt(n) {
    let k = nk(n);
    if (k == K_SQRT) { return 1; }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        if (sl_ra_has_sqrt(na(n)) == 1) { return 1; }
        return sl_ra_has_sqrt(nb(n));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN) {
        return sl_ra_has_sqrt(na(n));
    }
    if (k == K_PSI) {
        if (sl_ra_has_sqrt(na(n)) == 1) { return 1; }
        return sl_ra_has_sqrt(nb(n));
    }
    return 0;
}

fn sl_ra_sqrt_count(x) {
    let k = nk(x);
    if (k == K_MUL) {
        return sl_ra_sqrt_count(na(x)) + sl_ra_sqrt_count(nb(x));
    }
    if (k == K_SQRT) { return 1; }
    return 0;
}

fn sl_ra_get_sqrt(x) {
    let k = nk(x);
    if (k == K_MUL) {
        let r = sl_ra_get_sqrt(na(x));
        if (r != 0) { return r; }
        return sl_ra_get_sqrt(nb(x));
    }
    if (k == K_SQRT) { return x; }
    return 0;
}

fn sl_ra_get_coef(x) {
    let k = nk(x);
    if (k == K_SQRT) { return 0; }
    if (k == K_MUL) {
        let c1 = sl_ra_get_coef(na(x));
        let c2 = sl_ra_get_coef(nb(x));
        if (c1 == 0) { return c2; }
        if (c2 == 0) { return c1; }
        return mkmul(c1, c2);
    }
    return x;
}

fn sl_ra_den(den) {
    if (alg_op(7, 5, den, 0) == 1) { return 0; }
    if (sl_ra_has_sqrt(den) == 0) { return 0; }
    let k = nk(den);
    if (k == K_SQRT) {
        let u = na(den);
        if (alg_op(7, 6, den, 0) == 0 && nk(u) == K_ADD && sl_ra_has_sqrt(u) == 1) {
            let ua = na(u);
            let ub = nb(u);
            if (nk(ua) != K_ADD && nk(ub) != K_ADD) {
                let ud2 = mkadd(mkpow(ua, 2), mkneg(mkpow(ub, 2)));
                let eud = alg_op(7, 1, ud2, 0);
                if (eud != 0) { ud2 = eud; }
                let rud = alg_op(7, 2, ud2, 0);
                if (rud != 0) { ud2 = rud; }
                if (nk(ud2) == K_NUM && nnum(ud2) != 0) {
                    let cnum = mkadd(ua, mkneg(ub));
                    let p = nnum(ud2);
                    let q = nden(ud2);
                    if (p < 0) {
                        cnum = mkadd(ub, mkneg(ua));
                        p = 0 - p;
                    }
                    if (p <= 10000 && q <= 10000 && eval_sgn(u) == 1 && eval_sgn(cnum) == 1) {
                        let rad = mkmul(mknum(p * q, 1), cnum);
                        let erad = alg_op(7, 1, rad, 0);
                        if (erad != 0) { rad = erad; }
                        let rrad = alg_op(7, 2, rad, 0);
                        if (rrad != 0) { rad = rrad; }
                        let sq = alg_op(1, K_SQRT, rad, 0);
                        let rsq = alg_op(7, 2, sq, 0);
                        if (rsq != 0) { sq = rsq; }
                        if (p == 1) { return sq; }
                        return mkmul(mknum(1, p), sq);
                    }
                }
            }
        }
        return mkmul(den, mkpow(u, -1));
    }
    if (k == K_MUL) {
        if (sl_ra_sqrt_count(den) != 1) { return 0; }
        let sf = sl_ra_get_sqrt(den);
        let coef = sl_ra_get_coef(den);
        let u = na(sf);
        if (iszero(u)) { return alg_op(5, 0, 0, 0); }
        let den2 = u;
        if (coef != 0) { den2 = mkmul(coef, u); }
        return mkmul(sf, mkpow(den2, -1));
    }
    if (k == K_ADD) {
        let a = na(den);
        let b = nb(den);
        let direct = alg_op(20, a, b, 0);
        if (direct != 0) { return direct; }
        let num = mkadd(a, mkneg(b));
        let d2 = mkadd(mkpow(a, 2), mkneg(mkpow(b, 2)));
        let ed = alg_op(7, 1, d2, 0);
        if (ed != 0) { d2 = ed; }
        let rd = alg_op(7, 2, d2, 0);
        if (rd != 0) { d2 = rd; }
        if (iszero(d2)) {
            let base = b;
            if (nk(a) == K_SQRT && nk(b) != K_SQRT) { base = a; }
            let eq_zero = -1;
            let sum_s = den;
            let es = alg_op(7, 1, sum_s, 0);
            if (es != 0) { sum_s = es; }
            let rs = alg_op(7, 2, sum_s, 0);
            if (rs != 0) { sum_s = rs; }
            if (iszero(sum_s)) {
                eq_zero = 1;
            } else {
                let diff_s = num;
                let ef = alg_op(7, 1, diff_s, 0);
                if (ef != 0) { diff_s = ef; }
                let rf = alg_op(7, 2, diff_s, 0);
                if (rf != 0) { diff_s = rf; }
                if (iszero(diff_s)) { eq_zero = 0; }
            }
            if (eq_zero == -1) {
                eq_zero = alg_op(21, a, b, den);
            }
            if (eq_zero == 1) { return alg_op(5, 0, 0, 0); }
            if (eq_zero == 0) {
                if (nk(base) == K_SQRT) {
                    let u = na(base);
                    let den2 = mkmul(mknum(2, 1), u);
                    return mkmul(base, mkpow(den2, -1));
                }
                return mkmul(mknum(1, 2), mkpow(base, -1));
            }
            return 0;
        }
        if (nk(d2) == K_UN) { return 0; }
        return mkmul(num, mkpow(d2, -1));
    }
    return 0;
}

fn sl_ra_walk(n) {
    let k = nk(n);
    if (k == K_ADD) { return mkadd(sl_ra_walk(na(n)), sl_ra_walk(nb(n))); }
    if (k == K_MUL) { return mkmul(sl_ra_walk(na(n)), sl_ra_walk(nb(n))); }
    if (k == K_POW) {
        let bv = sl_ra_walk(na(n));
        if (nnum(n) == -1) {
            let rd = sl_ra_den(bv);
            if (rd != 0) { return rd; }
            return mkpow(bv, -1);
        }
        return mkpow(bv, nnum(n));
    }
    if (k == K_POWE) { return mkpowexpr(sl_ra_walk(na(n)), sl_ra_walk(nb(n))); }
    if (k == K_UNKNOWN) { return alg_op(3, n, sl_ra_walk(na(n)), 0); }
    if (k == K_PSI) { return alg_op(68, sl_ra_walk(na(n)), sl_ra_walk(nb(n)), 0); }
    if (k >= K_SIN && k <= K_ATAN) { return alg_op(1, k, sl_ra_walk(na(n)), 0); }
    return n;
}

# ---- 4. apart -----------------------------------------------------------

fn sl_ap_lead_neg(fi, kk) {
    let nsol = alg_op(31, 3, 0, 0);
    let lead = -1;
    let c = 1;
    while (c <= nsol) {
        if (alg_op(31, 4, c, 0) == fi && alg_op(31, 5, c, 0) == kk) {
            let cx = alg_op(31, 6, c, 0);
            if (cx > lead && iszero(alg_op(31, 7, c, 0)) == 0) {
                lead = cx;
            }
        }
        c = c + 1;
    }
    if (lead < 0) { return 0; }
    c = 1;
    while (c <= nsol) {
        if (alg_op(31, 4, c, 0) == fi && alg_op(31, 5, c, 0) == kk && alg_op(31, 6, c, 0) == lead) {
            if (sign(alg_op(31, 7, c, 0)) == -1) { return 1; }
        }
        c = c + 1;
    }
    return 0;
}

fn sl_ap_num_ast(fi, kk, v) {
    alg_op(31, 14, 0, 0);
    let nsol = alg_op(31, 3, 0, 0);
    let cn = alg_op(31, 1, 0, 0);
    let cd = alg_op(31, 2, 0, 0);
    let num = 0;
    let c = 1;
    while (c <= nsol) {
        if (alg_op(31, 4, c, 0) == fi && alg_op(31, 5, c, 0) == kk) {
            let coef = alg_op(31, 7, c, 0);
            if (iszero(coef) == 0) {
                if ((cn != 1 || cd != 1) && nk(coef) == K_NUM) {
                    coef = alg_op(34, coef, 0, 0);
                    if (coef == 0) { return 0; }
                }
                let shift = alg_op(31, 6, c, 0);
                let term = coef;
                if (shift > 0) {
                    let x = mkvar(v);
                    let xp = mkpow(x, shift);
                    if (x == 0 || xp == 0) { alg_op(35, 1, 0, 0); return 0; }
                    let mul_node = alg_op(37, 1, coef, xp);
                    if (mul_node == 0) { alg_op(35, 1, 0, 0); return 0; }
                    term = integ_simp(mul_node);
                    if (term == 0) { alg_op(35, 2, 0, 0); return 0; }
                }
                if (num == 0) {
                    num = term;
                } else {
                    let sum_node = alg_op(37, 2, num, term);
                    if (sum_node == 0) { alg_op(35, 3, 0, 0); return 0; }
                    num = integ_simp(sum_node);
                    if (num == 0) { alg_op(35, 2, 0, 0); return 0; }
                }
            }
        }
        c = c + 1;
    }
    if (num != 0) {
        if (sl_ap_lead_neg(fi, kk) == 1) {
            num = mkneg(num);
            if (num == 0) { alg_op(35, 1, 0, 0); return 0; }
            alg_op(31, 14, 1, 0);
        }
    }
    return num;
}

fn sl_ap_next_factor(nf, prev_fi) {
    let best = 0;
    let i = 1;
    while (i <= nf) {
        let ok = 1;
        if (prev_fi != 0) {
            if (alg_op(33, prev_fi, i, 0) == 0) { ok = 0; }
        }
        if (ok == 1) {
            if (best == 0 || alg_op(33, i, best, 0) == 1) {
                best = i;
            }
        }
        i = i + 1;
    }
    return best;
}

fn sl_ap_run(e, v) {
    let src_ap = alg_op(36, e, 0, 0);
    if (sl_irr_setup_partial(src_ap, v, 0) == 0) { return 0; }
    let out = alg_op(31, 12, 0, 0);
    let nf = alg_op(31, 8, 0, 0);
    let frac = 0;
    let prev_fi = 0;
    let oi = 1;
    while (oi <= nf) {
        let fi = sl_ap_next_factor(nf, prev_fi);
        if (fi == 0) { oi = nf + 1; } else {
            prev_fi = fi;
            let f = alg_op(31, 9, fi, 0);
            let fm = alg_op(31, 10, fi, 0);
            let k = 1;
            while (k <= fm) {
                alg_op(30, fi, k, 0);
                let num = sl_ap_num_ast(fi, k, v);
                let neg = alg_op(31, 13, 0, 0);
                if (num != 0) {
                    let den = f;
                    if (k > 1) {
                        den = mkpow(f, k);
                        if (den == 0) { alg_op(35, 1, 0, 0); return 0; }
                    }
                    let term = integ_div(num, den);
                    if (term == 0) { alg_op(35, 1, 0, 0); return 0; }
                    let cn = alg_op(31, 1, 0, 0);
                    let cd = alg_op(31, 2, 0, 0);
                    if (cn != 1 || cd != 1) {
                        let cf = mknum(cn, cd);
                        if (cf == 0) { alg_op(35, 1, 0, 0); return 0; }
                        term = mkmul(cf, term);
                        if (term == 0) { alg_op(35, 1, 0, 0); return 0; }
                    }
                    if (neg == 1) {
                        term = mkneg(term);
                        if (term == 0) { alg_op(35, 1, 0, 0); return 0; }
                    }
                    if (frac == 0) {
                        frac = term;
                    } else {
                        frac = alg_op(32, frac, term, 0);
                        if (frac == 0) { alg_op(35, 1, 0, 0); return 0; }
                    }
                }
                k = k + 1;
            }
            oi = oi + 1;
        }
    }
    if (frac != 0) {
        if (out == 0) {
            out = frac;
        } else {
            out = alg_op(32, out, frac, 0);
            if (out == 0) { alg_op(35, 1, 0, 0); return 0; }
        }
    }
    if (out == 0) { out = mknum(0, 1); }
    return out;
}

# ---- 5. sqrtpoly --------------------------------------------------------

fn sl_sqt_collect(n) {
    if (alg_op(43, 1, 0, 0) == 0) { return 0; }
    let k = nk(n);
    if (k == K_VAR) {
        return alg_op(41, ntxt(n), 0, 0);
    }
    if (k == K_ADD || k == K_MUL) {
        if (sl_sqt_collect(na(n)) == 0) { return 0; }
        return sl_sqt_collect(nb(n));
    }
    if (k == K_POW) {
        return sl_sqt_collect(na(n));
    }
    if (k == K_NUM) { return 1; }
    alg_op(43, 9, 0, 0);
    return 0;
}

fn sl_sqt_load_rec(n) {
    if (alg_op(43, 1, 0, 0) == 0) { return 0; }
    let k = nk(n);
    if (k == K_NUM) {
        return alg_op(44, 1, nnum(n), nden(n));
    }
    if (k == K_VAR) {
        let vi = alg_op(43, 4, ntxt(n), 0);
        if (vi == 0) { alg_op(43, 9, 0, 0); return 0; }
        return alg_op(44, 2, vi, 0);
    }
    if (k == K_ADD) {
        let p1 = sl_sqt_load_rec(na(n));
        if (alg_op(43, 1, 0, 0) == 0) { return 0; }
        let p2 = sl_sqt_load_rec(nb(n));
        if (alg_op(43, 1, 0, 0) == 0) { return 0; }
        return alg_op(44, 3, p1, p2);
    }
    if (k == K_MUL) {
        let p1 = sl_sqt_load_rec(na(n));
        if (alg_op(43, 1, 0, 0) == 0) { return 0; }
        let p2 = sl_sqt_load_rec(nb(n));
        if (alg_op(43, 1, 0, 0) == 0) { return 0; }
        return alg_op(44, 5, p1, p2);
    }
    if (k == K_POW) {
        if (nden(n) != 1 || nnum(n) < 0) { alg_op(43, 9, 0, 0); return 0; }
        let p1 = sl_sqt_load_rec(na(n));
        if (alg_op(43, 1, 0, 0) == 0) { return 0; }
        return alg_op(44, 6, p1, nnum(n));
    }
    alg_op(43, 9, 0, 0);
    return 0;
}

fn sl_sqt_build_ast(p) {
    let nv = alg_op(43, 2, 0, 0);
    let plen = alg_op(43, 3, p, 0);
    let sum = 0;
    let i = 1;
    while (i <= plen) {
        let cn = alg_op(45, 3, p, i);
        let cd = alg_op(45, 4, 0, 0);
        if (cn != 0) {
            let mono = 0;
            let v = 1;
            while (v <= nv) {
                let e = alg_op(45, 5, v, 0);
                if (e > 0) {
                    let vn = mkvar(alg_op(43, 8, v, 0));
                    let f = vn;
                    if (e > 1) { f = mkpow(vn, e); }
                    if (mono == 0) { mono = f; } else { mono = mkmul(mono, f); }
                }
                v = v + 1;
            }
            let term = 0;
            if (mono == 0) {
                term = mknum(cn, cd);
            } else {
                if (cn == 1 && cd == 1) { term = mono; }
                else {
                    if (cn == -1 && cd == 1) { term = mkneg(mono); }
                    else { term = mkmul(mknum(cn, cd), mono); }
                }
            }
            if (sum == 0) { sum = term; } else { sum = mkadd(sum, term); }
        }
        i = i + 1;
    }
    if (sum == 0) { sum = mknum(0, 1); }
    return sum;
}

fn sl_sqt_ast_mul(a, b) {
    if (a == 0) { return b; }
    if (b == 0) { return a; }
    return mkmul(a, b);
}

fn sl_sqt_perfect_root(p) {
    if (alg_op(43, 1, 0, 0) == 0 || p == 0 || alg_op(43, 5, p, 0) == 1) { return 0; }
    let lt = alg_op(43, 7, p, 0);
    if (lt == 0) { return 0; }
    alg_op(45, 9, p, lt);
    let nv = alg_op(43, 2, 0, 0);
    let v = 1;
    while (v <= nv) {
        let ev = alg_op(45, 8, v, 0);
        if (ev % 2 != 0) { return 0; }
        v = v + 1;
    }
    alg_op(45, 3, p, lt);
    if (alg_op(46, 1, 0, 0) == 0) { return 0; }
    v = 1;
    while (v <= nv) {
        let ev = alg_op(45, 8, v, 0);
        alg_op(45, 7, v, ev / 2);
        v = v + 1;
    }
    let q = alg_op(46, 2, 0, 0);
    if (alg_op(43, 1, 0, 0) == 0) { return 0; }
    let q2 = alg_op(44, 5, q, q);
    let r = alg_op(44, 4, p, q2);
    let steps = 0;
    let bad = 0;
    while (alg_op(43, 5, r, 0) == 0 && steps < 32 && alg_op(43, 1, 0, 0) == 1 && bad == 0) {
        let t = alg_op(46, 3, r, q);
        if (t == 0) {
            bad = 1;
        } else {
            let twoqt = alg_op(44, 7, alg_op(44, 5, q, t), 2);
            let qnew = alg_op(44, 3, q, t);
            let t2 = alg_op(44, 5, t, t);
            r = alg_op(44, 4, r, twoqt);
            r = alg_op(44, 4, r, t2);
            q = qnew;
        }
        steps = steps + 1;
    }
    if (alg_op(43, 1, 0, 0) == 0 || bad == 1 || alg_op(43, 5, r, 0) == 0) { return 0; }
    let check = alg_op(44, 4, p, alg_op(44, 5, q, q));
    if (alg_op(43, 5, check, 0) == 0) { return 0; }
    return q;
}

fn sl_sqt_sqrt_poly(root) {
    alg_op(40, 0, 0, 0);
    if (sl_sqt_collect(root) == 0) { return 0; }
    if (alg_op(42, 0, 0, 0) == 0) { return 0; }
    let p = sl_sqt_load_rec(root);
    if (alg_op(43, 1, 0, 0) == 0 || p == 0 || alg_op(43, 5, p, 0) == 1) { return 0; }
    let q = sl_sqt_perfect_root(p);
    if (q != 0) {
        return alg_op(1, K_ABS, sl_sqt_build_ast(q), 0);
    }
    if (alg_op(43, 1, 0, 0) == 0) { return 0; }
    # Monomial GCD extraction
    let nv = alg_op(43, 2, 0, 0);
    let plen = alg_op(43, 3, p, 0);
    alg_op(47, 1, 0, 0);
    let first = 1;
    let i = 1;
    while (i <= plen) {
        if (alg_op(45, 3, p, i) != 0) {
            let v = 1;
            if (first == 1) {
                while (v <= nv) {
                    alg_op(47, 2, v, alg_op(45, 5, v, 0));
                    v = v + 1;
                }
                first = 0;
            } else {
                while (v <= nv) {
                    let e = alg_op(45, 5, v, 0);
                    if (e < alg_op(47, 3, v, 0)) { alg_op(47, 2, v, e); }
                    v = v + 1;
                }
            }
        }
        i = i + 1;
    }
    if (first == 1) { return 0; }
    let nonzero = 0;
    let v = 1;
    while (v <= nv) {
        if (alg_op(47, 3, v, 0) > 0) { nonzero = 1; }
        v = v + 1;
    }
    if (nonzero == 0) { return 0; }
    alg_op(45, 6, 0, 0);
    v = 1;
    while (v <= nv) {
        let mv = alg_op(47, 3, v, 0);
        let e = (mv - (mv % 2)) / 2;
        if (e > 0) { alg_op(45, 7, v, e); }
        v = v + 1;
    }
    let qout = alg_op(44, 9, 1, 1);
    alg_op(45, 6, 0, 0);
    let hasr = 0;
    v = 1;
    while (v <= nv) {
        let e = alg_op(47, 3, v, 0) % 2;
        if (e > 0) { alg_op(45, 7, v, e); hasr = 1; }
        v = v + 1;
    }
    let rmon = 0;
    if (hasr == 1) { rmon = alg_op(44, 9, 1, 1); } else { rmon = alg_op(44, 1, 1, 1); }
    let prest = alg_op(44, 8, 0, 0);
    i = 1;
    while (i <= plen) {
        if (alg_op(45, 3, p, i) != 0) {
            v = 1;
            while (v <= nv) {
                alg_op(45, 7, v, alg_op(45, 5, v, 0) - alg_op(47, 3, v, 0));
                v = v + 1;
            }
            alg_op(47, 4, prest, 0);
        }
        i = i + 1;
    }
    if (alg_op(43, 1, 0, 0) == 0) { return 0; }
    let qrest = sl_sqt_perfect_root(prest);
    if (alg_op(43, 1, 0, 0) == 0) { return 0; }
    if (qrest != 0) {
        let base = sl_sqt_ast_mul(sl_sqt_build_ast(qout), sl_sqt_build_ast(qrest));
        let out1 = alg_op(1, K_ABS, base, 0);
        if (hasr == 1) {
            out1 = sl_sqt_ast_mul(out1, alg_op(1, K_SQRT, sl_sqt_build_ast(rmon), 0));
        }
        return out1;
    }
    if (alg_op(43, 6, qout, 0) == 0) {
        let out2 = alg_op(1, K_ABS, sl_sqt_build_ast(qout), 0);
        let rad = sl_sqt_build_ast(prest);
        if (hasr == 1) { rad = sl_sqt_ast_mul(sl_sqt_build_ast(rmon), rad); }
        return sl_sqt_ast_mul(out2, alg_op(1, K_SQRT, rad, 0));
    }
    return 0;
}

# ---- 6. complex pair algebra (cx_pair & cx_arg) -------------------------

fn sl_cx_ret(r, i) {
    alg_op(60, r, i, 0);
    return 1;
}

fn sl_cx_arg(ar, ai) {
    alg_op(62, 5, 0, 0);
    let sa = alg_op(62, 2, ar, 0);
    let sb = alg_op(62, 2, ai, 0);
    if (iszero(ai)) {
        if (iszero(ar)) { return 0; }
        if (sa == 1 || sa == 2) {
            alg_op(62, 5, 1, 0);
            return mknum(0, 1);
        }
        if (sa == -1 || sa == 3) {
            alg_op(62, 5, 1, 0);
            return mkvar("pi");
        }
        return 0;
    }
    if (iszero(ar)) {
        if (sb == 1 || sb == 2) {
            alg_op(62, 5, 1, 0);
            return mkmul(mkvar("pi"), mknum(1, 2));
        }
        if (sb == -1 || sb == 3) {
            alg_op(62, 5, 1, 0);
            return mkneg(mkmul(mkvar("pi"), mknum(1, 2)));
        }
        return 0;
    }
    let ratio = mkmul(ai, mkpow(ar, -1));
    let av = alg_op(62, 4, K_ATAN, ratio);
    if (sa == 1 || sa == 2) {
        alg_op(62, 5, 1, 0);
        return av;
    }
    if (sa == -1 || sa == 3) {
        let p = mkvar("pi");
        if (sb == 1 || sb == 2) {
            alg_op(62, 5, 1, 0);
            return mkadd(av, p);
        }
        if (sb == -1 || sb == 3) {
            alg_op(62, 5, 1, 0);
            return mkadd(av, mkneg(p));
        }
    }
    return 0;
}

fn sl_cx_mul(ar, ai, br, bi) {
    let re = mkadd(mkmul(ar, br), mkneg(mkmul(ai, bi)));
    let im = mkadd(mkmul(ar, bi), mkmul(ai, br));
    return sl_cx_ret(re, im);
}

fn sl_cx_inv(ar, ai) {
    let den = mkadd(mkpow(ar, 2), mkpow(ai, 2));
    if (iszero(den)) { return 0; }
    let inv = mkpow(den, -1);
    return sl_cx_ret(mkmul(ar, inv), mkneg(mkmul(ai, inv)));
}

fn sl_cx_pow(ar, ai, e) {
    let n = e;
    let br = ar;
    let bi = ai;
    if (n < 0) {
        if (sl_cx_inv(br, bi) == 0) { return 0; }
        br = alg_op(61, 1, 0, 0);
        bi = alg_op(61, 2, 0, 0);
        n = 0 - n;
    }
    let rr = mknum(1, 1);
    let ri = mknum(0, 1);
    while (n > 0) {
        if (n % 2 == 1) {
            sl_cx_mul(rr, ri, br, bi);
            rr = alg_op(61, 1, 0, 0);
            ri = alg_op(61, 2, 0, 0);
        }
        n = (n - (n % 2)) / 2;
        if (n > 0) {
            sl_cx_mul(br, bi, br, bi);
            br = alg_op(61, 1, 0, 0);
            bi = alg_op(61, 2, 0, 0);
        }
    }
    return sl_cx_ret(rr, ri);
}

fn sl_cx_sqrt(ar, ai) {
    if (iszero(ai)) {
        let s = alg_op(62, 2, ar, 0);
        if (s == 1 || s == 2) {
            return sl_cx_ret(alg_op(1, K_SQRT, ar, 0), mknum(0, 1));
        }
        if (s == -1 || s == 3) {
            let na = alg_op(62, 3, ar, 0);
            return sl_cx_ret(mknum(0, 1), alg_op(1, K_SQRT, na, 0));
        }
        if (s == 0) {
            return sl_cx_ret(mknum(0, 1), mknum(0, 1));
        }
        return 0;
    }
    let sb = alg_op(62, 2, ai, 0);
    if (sb == 1 || sb == 2 || sb == -1 || sb == 3) {
        let r2 = mkadd(mkpow(ar, 2), mkpow(ai, 2));
        let sr2 = alg_op(7, 2, r2, 0);
        if (sr2 != 0) { r2 = sr2; }
        let r = alg_op(1, K_SQRT, r2, 0);
        let sr = alg_op(7, 2, r, 0);
        if (sr != 0) { r = sr; }
        let half = mknum(1, 2);
        let re_in = mkmul(mkadd(r, ar), half);
        let sre_in = alg_op(7, 2, re_in, 0);
        if (sre_in != 0) { re_in = sre_in; }
        let re = alg_op(1, K_SQRT, re_in, 0);
        let sre = alg_op(7, 2, re, 0);
        if (sre != 0) { re = sre; }
        let im_in = mkmul(mkadd(r, mkneg(ar)), half);
        let sim_in = alg_op(7, 2, im_in, 0);
        if (sim_in != 0) { im_in = sim_in; }
        let im = alg_op(1, K_SQRT, im_in, 0);
        let sim = alg_op(7, 2, im, 0);
        if (sim != 0) { im = sim; }
        if (sb == -1 || sb == 3) { im = mkneg(im); }
        return sl_cx_ret(re, im);
    }
    return 0;
}

fn sl_cx_exp(ar, ai) {
    let ea = alg_op(1, K_EXP, ar, 0);
    let cb = alg_op(62, 4, K_COS, ai);
    let sb = alg_op(62, 4, K_SIN, ai);
    return sl_cx_ret(mkmul(ea, cb), mkmul(ea, sb));
}

fn sl_cx_ln(ar, ai) {
    let mod = 0;
    if (iszero(ai)) {
        let sa = alg_op(62, 2, ar, 0);
        if (sa == 1 || sa == 2) { mod = ar; }
        else {
            if (sa == -1 || sa == 3) { mod = alg_op(62, 3, ar, 0); }
        }
    }
    if (mod == 0) {
        mod = alg_op(1, K_SQRT, mkadd(mkpow(ar, 2), mkpow(ai, 2)), 0);
    }
    let re = alg_op(1, K_LN, mod, 0);
    if (nk(re) == K_UN) { return 0; }
    let im = sl_cx_arg(ar, ai);
    if (alg_op(62, 6, 0, 0) == 0) { return 0; }
    return sl_cx_ret(re, im);
}

fn sl_cx_sin(ar, ai) {
    let eb = alg_op(1, K_EXP, ai, 0);
    let enb = alg_op(1, K_EXP, mkneg(ai), 0);
    let half = mknum(1, 2);
    let ch = mkmul(mkadd(eb, enb), half);
    let sh = mkmul(mkadd(eb, mkneg(enb)), half);
    let sa = alg_op(62, 4, K_SIN, ar);
    let ca = alg_op(62, 4, K_COS, ar);
    return sl_cx_ret(mkmul(sa, ch), mkmul(ca, sh));
}

fn sl_cx_cos(ar, ai) {
    let eb = alg_op(1, K_EXP, ai, 0);
    let enb = alg_op(1, K_EXP, mkneg(ai), 0);
    let half = mknum(1, 2);
    let ch = mkmul(mkadd(eb, enb), half);
    let sh = mkmul(mkadd(eb, mkneg(enb)), half);
    let sa = alg_op(62, 4, K_SIN, ar);
    let ca = alg_op(62, 4, K_COS, ar);
    return sl_cx_ret(mkmul(ca, ch), mkneg(mkmul(sa, sh)));
}

fn sl_cx_pair_rec(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_I) { return sl_cx_ret(mknum(0, 1), mknum(1, 1)); }
    if (alg_op(62, 1, n, 0) == 0) {
        return sl_cx_ret(n, mknum(0, 1));
    }
    if (k == K_ADD) {
        if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
        let ar = alg_op(61, 1, 0, 0);
        let ai = alg_op(61, 2, 0, 0);
        if (sl_cx_pair_rec(nb(n)) == 0) { return 0; }
        let br = alg_op(61, 1, 0, 0);
        let bi = alg_op(61, 2, 0, 0);
        return sl_cx_ret(mkadd(ar, br), mkadd(ai, bi));
    }
    if (k == K_MUL) {
        if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
        let ar = alg_op(61, 1, 0, 0);
        let ai = alg_op(61, 2, 0, 0);
        if (sl_cx_pair_rec(nb(n)) == 0) { return 0; }
        let br = alg_op(61, 1, 0, 0);
        let bi = alg_op(61, 2, 0, 0);
        return sl_cx_mul(ar, ai, br, bi);
    }
    if (k == K_POW) {
        if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
        return sl_cx_pow(alg_op(61, 1, 0, 0), alg_op(61, 2, 0, 0), nnum(n));
    }
    if (k == K_POWE) {
        if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
        let ar = alg_op(61, 1, 0, 0);
        let ai = alg_op(61, 2, 0, 0);
        let be = nb(n);
        if (nk(be) == K_NUM && nden(be) == 1) {
            return sl_cx_pow(ar, ai, nnum(be));
        }
        if (sl_cx_pair_rec(be) == 0) { return 0; }
        let br = alg_op(61, 1, 0, 0);
        let bi = alg_op(61, 2, 0, 0);
        if (sl_cx_ln(ar, ai) == 0) { return 0; }
        let lr = alg_op(61, 1, 0, 0);
        let li = alg_op(61, 2, 0, 0);
        sl_cx_mul(br, bi, lr, li);
        return sl_cx_exp(alg_op(61, 1, 0, 0), alg_op(61, 2, 0, 0));
    }
    if (k == K_SQRT) {
        if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
        return sl_cx_sqrt(alg_op(61, 1, 0, 0), alg_op(61, 2, 0, 0));
    }
    if (k == K_EXP) {
        if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
        return sl_cx_exp(alg_op(61, 1, 0, 0), alg_op(61, 2, 0, 0));
    }
    if (k == K_LN) {
        if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
        return sl_cx_ln(alg_op(61, 1, 0, 0), alg_op(61, 2, 0, 0));
    }
    if (k == K_LOG) {
        if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
        if (sl_cx_ln(alg_op(61, 1, 0, 0), alg_op(61, 2, 0, 0)) == 0) { return 0; }
        let lr = alg_op(61, 1, 0, 0);
        let li = alg_op(61, 2, 0, 0);
        let inv = mkpow(alg_op(1, K_LN, mknum(10, 1), 0), -1);
        return sl_cx_ret(mkmul(lr, inv), mkmul(li, inv));
    }
    if (k == K_SIN) {
        if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
        return sl_cx_sin(alg_op(61, 1, 0, 0), alg_op(61, 2, 0, 0));
    }
    if (k == K_COS) {
        if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
        return sl_cx_cos(alg_op(61, 1, 0, 0), alg_op(61, 2, 0, 0));
    }
    if (k == K_TAN) {
        if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
        let xr = alg_op(61, 1, 0, 0);
        let xi = alg_op(61, 2, 0, 0);
        if (sl_cx_sin(xr, xi) == 0) { return 0; }
        let sr = alg_op(61, 1, 0, 0);
        let si = alg_op(61, 2, 0, 0);
        if (sl_cx_cos(xr, xi) == 0) { return 0; }
        if (sl_cx_inv(alg_op(61, 1, 0, 0), alg_op(61, 2, 0, 0)) == 0) { return 0; }
        return sl_cx_mul(sr, si, alg_op(61, 1, 0, 0), alg_op(61, 2, 0, 0));
    }
    if (k == K_ABS) {
        if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
        let xr = alg_op(61, 1, 0, 0);
        let xi = alg_op(61, 2, 0, 0);
        return sl_cx_ret(alg_op(1, K_SQRT, mkadd(mkpow(xr, 2), mkpow(xi, 2)), 0), mknum(0, 1));
    }
    if (k == K_UNKNOWN) {
        let nm = ntxt(n);
        if (nm == "re" || nm == "im" || nm == "conj" || nm == "arg") {
            if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
            let cr = alg_op(61, 1, 0, 0);
            let ci = alg_op(61, 2, 0, 0);
            if (nm == "re") { return sl_cx_ret(cr, mknum(0, 1)); }
            if (nm == "im") { return sl_cx_ret(ci, mknum(0, 1)); }
            if (nm == "conj") { return sl_cx_ret(cr, mkneg(ci)); }
            let av = sl_cx_arg(cr, ci);
            if (alg_op(62, 6, 0, 0) == 1) { return sl_cx_ret(av, mknum(0, 1)); }
        }
        if (nm == "sinh" || nm == "cosh" || nm == "tanh") {
            if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
            let cr = alg_op(61, 1, 0, 0);
            let ci = alg_op(61, 2, 0, 0);
            sl_cx_exp(cr, ci);
            let e1r = alg_op(61, 1, 0, 0);
            let e1i = alg_op(61, 2, 0, 0);
            sl_cx_exp(mkneg(cr), mkneg(ci));
            let e2r = alg_op(61, 1, 0, 0);
            let e2i = alg_op(61, 2, 0, 0);
            let half = mknum(1, 2);
            let sr = mkmul(half, mkadd(e1r, mkneg(e2r)));
            let si = mkmul(half, mkadd(e1i, mkneg(e2i)));
            if (nm == "sinh") { return sl_cx_ret(sr, si); }
            let chr = mkmul(half, mkadd(e1r, e2r));
            let chi = mkmul(half, mkadd(e1i, e2i));
            if (nm == "cosh") { return sl_cx_ret(chr, chi); }
            if (sl_cx_inv(chr, chi) == 0) { return 0; }
            return sl_cx_mul(sr, si, alg_op(61, 1, 0, 0), alg_op(61, 2, 0, 0));
        }
        if (nm == "asinh") {
            if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
            let cr = alg_op(61, 1, 0, 0);
            let ci = alg_op(61, 2, 0, 0);
            sl_cx_mul(cr, ci, cr, ci);
            let s2r = mkadd(alg_op(61, 1, 0, 0), mknum(1, 1));
            let s2i = alg_op(61, 2, 0, 0);
            if (sl_cx_sqrt(s2r, s2i) == 0) { return 0; }
            return sl_cx_ln(mkadd(cr, alg_op(61, 1, 0, 0)), mkadd(ci, alg_op(61, 2, 0, 0)));
        }
        if (nm == "acosh") {
            if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
            let cr = alg_op(61, 1, 0, 0);
            let ci = alg_op(61, 2, 0, 0);
            if (sl_cx_sqrt(mkadd(cr, mknum(1, 1)), ci) == 0) { return 0; }
            let p1r = alg_op(61, 1, 0, 0);
            let p1i = alg_op(61, 2, 0, 0);
            if (sl_cx_sqrt(mkadd(cr, mknum(-1, 1)), ci) == 0) { return 0; }
            sl_cx_mul(p1r, p1i, alg_op(61, 1, 0, 0), alg_op(61, 2, 0, 0));
            return sl_cx_ln(mkadd(cr, alg_op(61, 1, 0, 0)), mkadd(ci, alg_op(61, 2, 0, 0)));
        }
        if (nm == "atanh") {
            if (sl_cx_pair_rec(na(n)) == 0) { return 0; }
            let cr = alg_op(61, 1, 0, 0);
            let ci = alg_op(61, 2, 0, 0);
            if (sl_cx_inv(mkadd(mknum(1, 1), mkneg(cr)), mkneg(ci)) == 0) { return 0; }
            sl_cx_mul(mkadd(mknum(1, 1), cr), ci, alg_op(61, 1, 0, 0), alg_op(61, 2, 0, 0));
            if (sl_cx_ln(alg_op(61, 1, 0, 0), alg_op(61, 2, 0, 0)) == 0) { return 0; }
            let half = mknum(1, 2);
            return sl_cx_ret(mkmul(half, alg_op(61, 1, 0, 0)), mkmul(half, alg_op(61, 2, 0, 0)));
        }
    }
    return 0;
}

fn sl_cx_pair(root) {
    if (sl_cx_pair_rec(root) == 1) {
        alg_op(62, 7, alg_op(61, 1, 0, 0), alg_op(61, 2, 0, 0));
        return 1;
    }
    return 0;
}

fn sl_ap_abs(x) {
    if (x < 0) { return 0 - x; }
    return x;
}

fn sl_ap_sqrt_sci_pair(mn, en, md, ed) {
    if (md == 0) { alg_op(64, 1, 10, 0); return 0; }
    let mm = mn / md;
    let ee = en - ed;
    if (alg_op(64, 8, 5, mm) == 0 || alg_op(64, 8, 5, ee) == 0) { alg_op(64, 1, 1, 0); return 0; }
    if (mm < 0) { alg_op(64, 1, 2, 0); return 0; }
    if (mm == 0) { return alg_op(64, 6, 0, 0); }
    while (mm >= 10) { mm = mm / 10; ee = ee + 1; }
    while (mm < 1) { mm = mm * 10; ee = ee - 1; }
    if (sl_ap_abs(ee % 2) == 1) { mm = mm * 10; ee = ee - 1; }
    let qm = alg_op(64, 8, 1, mm);
    let qe = ee / 2;
    while (qm >= 10) { qm = qm / 10; qe = qe + 1; }
    while (qm < 1) { qm = qm * 10; qe = qe - 1; }
    if (sl_ap_abs(qe) <= 300) {
        let qv = alg_op(64, 7, qm, qe);
        if (qv != 0) { return qv; }
    }
    return alg_op(63, 1, qm, qe);
}

fn sl_ap_log10_65(n_str, d_str) {
    let nn = alg_op(63, 13, n_str, 1);
    let dd = alg_op(63, 13, d_str, 1);
    if (nt_cmp(dd, "1") == 0) {
        if (nt_cmp(nn, "1") == 0) { return "0"; }
        if (nt_cmp(nn, "2") == 0) { return "30102999566398119521373889472449302676818988146210854131042746113"; }
        if (nt_cmp(nn, "10") == 0) { return alg_op(63, 10, "1", 65); }
    }
    let one65 = alg_op(63, 10, "1", 65);
    let two65 = alg_op(63, 10, "2", 65);
    let ten65 = alg_op(63, 10, "10", 65);
    let ln2_65 = "69314718055994530941723212145817656807550013436025525412068000949";
    let ln10_65 = "230258509299404568401799145468436420760110148862877297603332790097";
    let k10 = nt_len(nn) - nt_len(dd);
    let na = nn;
    let da = dd;
    if (k10 > 0) { da = alg_op(63, 10, da, k10); }
    else { if (k10 < 0) { na = alg_op(63, 10, na, 0 - k10); } }
    let scaled_n = alg_op(63, 10, na, 65);
    let x = nt_div(scaled_n, da);
    while (nt_cmp(x, one65) < 0) {
        x = alg_op(63, 10, x, 1);
        k10 = k10 - 1;
    }
    while (nt_cmp(x, ten65) >= 0) {
        x = nt_div(x, "10");
        k10 = k10 + 1;
    }
    let k2 = 0;
    while (nt_cmp(x, two65) >= 0) {
        x = nt_div(x, "2");
        k2 = k2 + 1;
    }
    let r = 1;
    while (r <= 4) {
        let rad = alg_op(63, 10, x, 65);
        let take = 15;
        let rem_len = nt_len(rad) - 15;
        if (rem_len % 2 == 1) { take = 16; rem_len = rem_len - 1; }
        let top = alg_op(63, 13, alg_op(63, 11, rad, take), 6);
        let sd = alg_op(63, 10, alg_op(63, 8, alg_op(64, 8, 8, alg_op(64, 8, 1, top)), 0), rem_len / 2);
        let it = 1;
        while (it <= 3) {
            sd = nt_div(nt_add(sd, nt_div(rad, sd)), "2");
            it = it + 1;
        }
        x = sd;
        r = r + 1;
    }
    let num_u = nt_sub(x, one65);
    let den_u = nt_add(x, one65);
    let u = nt_div(alg_op(63, 10, num_u, 65), den_u);
    let u_sq = nt_mul(u, u);
    let u2 = "0";
    if (nt_len(u_sq) > 65) { u2 = alg_op(63, 11, u_sq, nt_len(u_sq) - 65); }
    let sum = u;
    let term = u;
    let k = 3;
    while (k <= 39) {
        let tp = nt_mul(term, u2);
        if (nt_len(tp) <= 65) { term = "0"; } else { term = alg_op(63, 11, tp, nt_len(tp) - 65); }
        if (nt_cmp(term, "0") == 0) {
            k = 41;
        } else {
            let addt = nt_div(term, alg_op(63, 8, k, 0));
            if (nt_cmp(addt, "0") == 0) { k = 41; }
            else {
                sum = nt_add(sum, addt);
                k = k + 2;
            }
        }
    }
    let ln_val = nt_mul(sum, "32");
    if (k2 != 0) {
        ln_val = nt_add(ln_val, nt_mul(ln2_65, alg_op(63, 8, k2, 0)));
    }
    if (k10 != 0) {
        ln_val = nt_add(ln_val, nt_mul(ln10_65, alg_op(63, 8, k10, 0)));
    }
    let neg_ln = 0;
    if (alg_op(63, 13, ln_val, 2) == 1) {
        neg_ln = 1;
        ln_val = alg_op(63, 12, ln_val, 2);
    }
    let res = nt_div(alg_op(63, 10, ln_val, 65), ln10_65);
    if (neg_ln == 1 && nt_cmp(res, "0") != 0) { res = alg_op(63, 13, res, 4); }
    return res;
}

fn sl_ap_big_pow_exact(base_node, e_num_str, e_den_str) {
    let en = alg_op(63, 13, e_num_str, 1);
    let ed = alg_op(63, 13, e_den_str, 1);
    let neg = 0;
    if (alg_op(63, 13, en, 2) == 1) { neg = 1; en = alg_op(63, 12, en, 2); }
    let ed_is_1 = (nt_cmp(ed, "1") == 0);
    let bk = nk(base_node);
    if (ed_is_1 && nt_len(en) > 45) {
        if (!(bk == K_NUM && sl_ap_abs(nnum(base_node)) == 10 && nden(base_node) == 1)) {
            alg_op(64, 1, 5, 0);
            return 0;
        }
    }
    let neg_base = 0;
    let log10_s = "0";
    if (bk == K_E) {
        log10_s = "43429448190325182765112891891660508229439700580366656611445378317";
    } else {
        if (bk == K_PI) {
            log10_s = "49714987269413385435126828829089887365167832438044244613405349992";
        } else {
            if (bk == K_NUM) {
                let nn = nnum(base_node);
                let dd = nden(base_node);
                if (nn < 0) { neg_base = 1; nn = 0 - nn; }
                if (neg_base == 1 && !ed_is_1) { return 0; }
                if (nn == 10 && dd == 1 && ed_is_1) {
                    let ex_s = en;
                    if (neg == 1 && nt_cmp(ex_s, "0") != 0) { ex_s = alg_op(63, 13, ex_s, 4); }
                    let neg_m = 0;
                    if (neg_base == 1 && alg_op(63, 13, en, 3) == 1) { neg_m = 1; }
                    return alg_op(63, 24, ex_s, neg_m);
                }
                log10_s = sl_ap_log10_65(alg_op(63, 8, nn, 0), alg_op(63, 8, dd, 0));
            } else {
                if (bk == K_FLOAT) {
                    let bv = nnum(base_node);
                    if (bv < 0) { neg_base = 1; bv = 0 - bv; }
                    if (neg_base == 1 && !ed_is_1) { return 0; }
                    let fn1 = alg_op(63, 14, bv, 1);
                    let fd1 = alg_op(63, 14, bv, 2);
                    log10_s = sl_ap_log10_65(fn1, fd1);
                } else {
                    if (alg_op(63, 16, base_node, 0) == 1) {
                        let btxt = alg_op(63, 13, ntxt(base_node), 1);
                        if (alg_op(63, 13, btxt, 2) == 1) {
                            neg_base = 1;
                            btxt = alg_op(63, 12, btxt, 2);
                        }
                        if (nt_cmp(btxt, "0") == 0 || (neg_base == 1 && !ed_is_1)) { return 0; }
                        log10_s = sl_ap_log10_65(btxt, "1");
                    } else {
                        if (bk == K_BIGFLOAT) {
                            alg_op(63, 6, base_node, 0);
                            let bm = alg_op(63, 7, 1, 0);
                            if (bm == 0) { return 0; }
                            if (bm < 0) { neg_base = 1; }
                            if (neg_base == 1 && !ed_is_1) { return 0; }
                            let am = sl_ap_abs(bm);
                            let ex_s = alg_op(63, 7, 3, 0);
                            let de = 0;
                            while (am >= 10) { am = am / 10; de = de + 1; }
                            while (am < 1) { am = am * 10; de = de - 1; }
                            if (de != 0) {
                                ex_s = alg_op(63, 13, nt_add(ex_s, alg_op(63, 8, de, 0)), 1);
                            }
                            let fn2 = alg_op(63, 14, am, 1);
                            let fd2 = alg_op(63, 14, am, 2);
                            let l10 = sl_ap_log10_65(fn2, fd2);
                            if (nt_cmp(ex_s, "0") == 0) {
                                log10_s = l10;
                            } else {
                                log10_s = alg_op(63, 13, nt_add(alg_op(63, 10, ex_s, 65), l10), 1);
                            }
                        } else {
                            return 0;
                        }
                    }
                }
            }
        }
    }
    if (alg_op(63, 13, log10_s, 2) == 1) {
        log10_s = alg_op(63, 12, log10_s, 2);
        if (neg == 1) { neg = 0; } else { neg = 1; }
    }
    let prod = nt_mul(log10_s, en);
    if (!ed_is_1) { prod = nt_div(prod, ed); }
    let res_n = sl_ap_bf_from_scaled_log10(prod, neg);
    if (res_n != 0 && neg_base == 1 && ed_is_1 && alg_op(63, 13, en, 3) == 1) {
        res_n = mkneg(res_n);
    }
    return res_n;
}

fn sl_ap_bf_from_log10(lg) {
    if (alg_op(64, 8, 5, lg) == 0) {
        alg_op(64, 1, 5, 0);
        return 0;
    }
    let ex = alg_op(64, 8, 8, lg);
    let frac = lg - ex;
    let mm = alg_op(64, 8, 9, frac * (2302585092994046 / 1000000000000000));
    if (alg_op(64, 8, 5, mm) == 0 || alg_op(64, 8, 5, ex) == 0) {
        alg_op(64, 1, 11, 0);
        return 0;
    }
    if (mm >= 10) { mm = mm / 10; ex = ex + 1; }
    if (mm < 1) { mm = mm * 10; ex = ex - 1; }
    return alg_op(63, 1, mm, ex);
}

fn sl_ap_bf_from_scaled_log10(prod_s, neg_flag) {
    let p = alg_op(63, 13, prod_s, 1);
    if (alg_op(63, 13, p, 2) == 1) { p = alg_op(63, 12, p, 2); }
    let lp = nt_len(p);
    let int_part = "0";
    let frac = 0;
    let all_zero = 0;
    if (lp > 65) {
        let split = lp - 65;
        int_part = alg_op(63, 13, alg_op(63, 11, p, split), 1);
        let fstr = alg_op(63, 12, p, split + 1);
        if (nt_cmp(fstr, "0") == 0) { all_zero = 1; }
        let top15 = alg_op(63, 13, alg_op(63, 11, fstr, 15), 6);
        let nxt3 = alg_op(63, 13, alg_op(63, 11, alg_op(63, 12, fstr, 16), 3), 6);
        frac = (top15 + nxt3 / 1000) / 1000000000000000;
    } else {
        if (nt_cmp(p, "0") == 0) { all_zero = 1; }
        let pad = 65 - lp;
        if (pad < 18) {
            let need = 18 - pad;
            if (need <= 15) {
                let v0 = alg_op(63, 13, alg_op(63, 11, p, need), 6);
                frac = v0 / 1000000000000000 / 1000;
            } else {
                let v1 = alg_op(63, 13, alg_op(63, 11, p, 15), 6);
                let rem = need - 15;
                let v2 = alg_op(63, 13, alg_op(63, 11, alg_op(63, 12, p, 16), rem), 6);
                let div2 = 10;
                if (rem == 2) { div2 = 100; } else { if (rem == 3) { div2 = 1000; } }
                frac = (v1 + v2 / div2) / 1000000000000000;
                if (pad == 1) { frac = frac / 10; } else { if (pad == 2) { frac = frac / 100; } }
            }
        }
    }
    let ex_str = int_part;
    if (neg_flag == 1) {
        if (all_zero == 1) {
            if (nt_cmp(int_part, "0") == 0) { ex_str = "0"; }
            else { ex_str = alg_op(63, 13, int_part, 4); }
            frac = 0;
        } else {
            ex_str = alg_op(63, 13, nt_add(int_part, "1"), 4);
            frac = 1 - frac;
        }
    }
    let mm = alg_op(64, 8, 9, frac * (2302585092994046 / 1000000000000000));
    if (alg_op(64, 8, 5, mm) == 0) {
        alg_op(64, 1, 11, 0);
        return 0;
    }
    if (mm >= 10) {
        mm = mm / 10;
        ex_str = nt_add(ex_str, "1");
    } else {
        if (mm < 1) {
            mm = mm * 10;
            ex_str = nt_sub(ex_str, "1");
        }
    }
    return alg_op(63, 22, mm, ex_str);
}

fn sl_ap_big_log(bv, ev) {
    if (alg_op(64, 8, 5, bv) == 0 || alg_op(64, 8, 5, ev) == 0 || bv <= 0) {
        alg_op(64, 1, 5, 0);
        return 0;
    }
    let lg = alg_op(64, 8, 3, bv) * ev;
    if (alg_op(64, 8, 5, lg) == 0) {
        alg_op(64, 1, 5, 0);
        return 0;
    }
    if (sl_ap_abs(lg) > 300) {
        return sl_ap_bf_from_log10(lg);
    }
    return 0;
}

fn sl_ap_big_pow(node) {
    let k = nk(node);
    if (k == K_POWE || k == K_EXP) {
        let b = 0;
        let e = 0;
        if (k == K_EXP) { e = na(node); } else { b = na(node); e = nb(node); }
        let bk = 0;
        if (k != K_EXP) { bk = nk(b); }
        let ek = nk(e);
        let b_big = 0;
        if (k != K_EXP) { b_big = alg_op(63, 16, b, 0); }
        let e_big = alg_op(63, 16, e, 0);
        let base_ok = (k == K_EXP || bk == K_NUM || bk == K_FLOAT || bk == K_E || bk == K_PI || b_big == 1 || bk == K_BIGFLOAT);
        let exp_ok = (ek == K_NUM || ek == K_FLOAT || e_big == 1 || ek == K_BIGFLOAT);
        if (base_ok && exp_ok) {
            let ev = 0;
            let e_is_bf = (ek == K_BIGFLOAT);
            let e_bf_ex = 0;
            let e_bf_m = 0;
            if (ek == K_NUM) { ev = nnum(e) / nden(e); }
            else {
                if (ek == K_FLOAT) { ev = nnum(e); }
                else {
                    if (e_is_bf) {
                        alg_op(63, 6, e, 0);
                        e_bf_m = alg_op(63, 7, 1, 0);
                        let e_es = alg_op(63, 7, 3, 0);
                        if (alg_op(63, 13, e_es, 5) == 0) { alg_op(64, 1, 5, 0); return 0; }
                        e_bf_ex = alg_op(63, 13, e_es, 6);
                        if (e_bf_ex > 45) { alg_op(64, 1, 5, 0); return 0; }
                        if (e_bf_ex < -45) { return 0; }
                        ev = e_bf_m * alg_op(64, 8, 9, e_bf_ex * (2302585092994046 / 1000000000000000));
                    } else {
                        ev = alg_op(63, 13, ntxt(e), 6);
                    }
                }
            }
            if (alg_op(64, 8, 5, ev) == 0) { alg_op(64, 1, 5, 0); return 0; }
            let e_is_int = (e_big == 1 || (ek == K_NUM && nden(e) == 1) || (ek == K_FLOAT && ev == alg_op(64, 8, 4, ev)) || (e_is_bf && e_bf_ex >= 15));
            let big_base = (k != K_EXP && (b_big == 1 || bk == K_BIGFLOAT));
            if (sl_ap_abs(ev) > 1000000000 || big_base || e_is_bf) {
                let en_s = "";
                let ed_s = "1";
                if (e_big == 1) {
                    en_s = alg_op(63, 13, ntxt(e), 1);
                } else {
                    if (ek == K_NUM) {
                        en_s = alg_op(63, 8, nnum(e), 0);
                        ed_s = alg_op(63, 8, nden(e), 0);
                    } else {
                        if (e_is_bf) {
                            let fn3 = alg_op(63, 14, e_bf_m, 1);
                            let fd3 = alg_op(63, 14, e_bf_m, 2);
                            let sh = e_bf_ex - (nt_len(fd3) - 1);
                            if (sh >= 0) {
                                en_s = alg_op(63, 13, alg_op(63, 10, fn3, sh), 1);
                                ed_s = "1";
                            } else {
                                en_s = alg_op(63, 13, fn3, 1);
                                ed_s = alg_op(63, 10, "1", 0 - sh);
                            }
                        } else {
                            en_s = alg_op(63, 14, ev, 1);
                            ed_s = alg_op(63, 14, ev, 2);
                        }
                    }
                }
                if (k == K_EXP) { return sl_ap_big_pow_exact(alg_op(63, 23, 0, 0), en_s, ed_s); }
                return sl_ap_big_pow_exact(b, en_s, ed_s);
            }
            if (k == K_EXP || bk == K_E || bk == K_PI || bk == K_NUM || bk == K_FLOAT) {
                let bv = 0;
                if (k == K_EXP || bk == K_E) { bv = 2718281828459045 / 1000000000000000; }
                else {
                    if (bk == K_PI) { bv = 3141592653589793 / 1000000000000000; }
                    else {
                        if (bk == K_NUM) { bv = nnum(b) / nden(b); }
                        else { bv = nnum(b); }
                    }
                }
                if (alg_op(64, 8, 5, bv) == 1 && bv > 0) { return sl_ap_big_log(bv, ev); }
                if (alg_op(64, 8, 5, bv) == 1 && bv < 0 && e_is_int) { return sl_ap_big_pow_exact(b, alg_op(63, 8, ev, 0), "1"); }
            }
        }
        return 0;
    }
    if (k == K_POW) {
        let b = na(node);
        let ev = nnum(node);
        let bk = nk(b);
        if (alg_op(63, 16, b, 0) == 1 || bk == K_BIGFLOAT) {
            return sl_ap_big_pow_exact(b, alg_op(63, 8, ev, 0), "1");
        }
        let bv = 0;
        if (bk == K_E) { bv = 2718281828459045 / 1000000000000000; }
        else {
            if (bk == K_PI) { bv = 3141592653589793 / 1000000000000000; }
            else {
                if (bk == K_NUM) { bv = nnum(b) / nden(b); }
                else { if (bk == K_FLOAT) { bv = nnum(b); } }
            }
        }
        if (alg_op(64, 8, 5, bv) == 1 && bv > 0) {
            if (sl_ap_abs(ev) > 1000000000) { return sl_ap_big_pow_exact(b, alg_op(63, 8, ev, 0), "1"); }
            return sl_ap_big_log(bv, ev);
        }
        if (alg_op(64, 8, 5, bv) == 1 && bv < 0) {
            return sl_ap_big_pow_exact(b, alg_op(63, 8, ev, 0), "1");
        }
    }
    return 0;
}

fn sl_ap_bf_add(a, b) {
    alg_op(63, 6, a, 0);
    let m1 = alg_op(63, 7, 1, 0);
    let es1 = alg_op(63, 7, 3, 0);
    let ok2 = alg_op(63, 5, b, 0);
    let m2 = alg_op(63, 7, 4, 0);
    let es2 = alg_op(63, 7, 5, 0);
    if (alg_op(64, 8, 5, m1) == 0 || ok2 == 0) { alg_op(64, 1, 1, 0); return 0; }
    if (m1 == 0) { return b; }
    if (m2 == 0) { return a; }
    let nm1 = m1;
    let d1 = 0;
    while (sl_ap_abs(nm1) >= 10) { nm1 = nm1 / 10; d1 = d1 + 1; }
    while (sl_ap_abs(nm1) < 1) { nm1 = nm1 * 10; d1 = d1 - 1; }
    if (d1 != 0) { es1 = alg_op(63, 13, nt_add(es1, alg_op(63, 8, d1, 0)), 1); }
    let nm2 = m2;
    let d2 = 0;
    while (sl_ap_abs(nm2) >= 10) { nm2 = nm2 / 10; d2 = d2 + 1; }
    while (sl_ap_abs(nm2) < 1) { nm2 = nm2 * 10; d2 = d2 - 1; }
    if (d2 != 0) { es2 = alg_op(63, 13, nt_add(es2, alg_op(63, 8, d2, 0)), 1); }
    let diff_s = nt_abs(nt_sub(es1, es2));
    if (nt_len(diff_s) > 2 || alg_op(63, 13, diff_s, 6) > 22) {
        if (nt_cmp(es1, es2) >= 0) { return a; }
        return b;
    }
    return alg_op(63, 4, a, b);
}

fn sl_ap_bf_mul(a, b) {
    alg_op(63, 6, a, 0);
    let m1 = alg_op(63, 7, 1, 0);
    let es1 = alg_op(63, 7, 3, 0);
    let ok2 = alg_op(63, 5, b, 0);
    let m2 = alg_op(63, 7, 4, 0);
    let es2 = alg_op(63, 7, 5, 0);
    if (alg_op(64, 8, 5, m1) == 0 || ok2 == 0) { alg_op(64, 1, 1, 0); return 0; }
    if (m1 == 0 || m2 == 0) { return alg_op(63, 3, "0", 0); }
    let nm1 = m1;
    let d1 = 0;
    while (sl_ap_abs(nm1) >= 10) { nm1 = nm1 / 10; d1 = d1 + 1; }
    while (sl_ap_abs(nm1) < 1) { nm1 = nm1 * 10; d1 = d1 - 1; }
    if (d1 != 0) { es1 = alg_op(63, 13, nt_add(es1, alg_op(63, 8, d1, 0)), 1); }
    let nm2 = m2;
    let d2 = 0;
    while (sl_ap_abs(nm2) >= 10) { nm2 = nm2 / 10; d2 = d2 + 1; }
    while (sl_ap_abs(nm2) < 1) { nm2 = nm2 * 10; d2 = d2 - 1; }
    if (d2 != 0) { es2 = alg_op(63, 13, nt_add(es2, alg_op(63, 8, d2, 0)), 1); }
    return alg_op(63, 22, nm1 * nm2, nt_add(es1, es2));
}

fn sl_ap_bf_inv(x) {
    alg_op(63, 6, x, 0);
    let m = alg_op(63, 7, 1, 0);
    if (alg_op(64, 8, 5, m) == 0) { alg_op(64, 1, 1, 0); return 0; }
    if (m == 0) { alg_op(64, 1, 10, 0); return 0; }
    let es = alg_op(63, 7, 3, 0);
    return alg_op(63, 22, 1 / m, nt_sub("0", es));
}

fn sl_ap_bf_pow(a, exp) {
    if (exp == 0) { return alg_op(63, 3, "1e0", 0); }
    alg_op(63, 6, a, 0);
    let m = alg_op(63, 7, 1, 0);
    if (alg_op(64, 8, 5, m) == 0) { alg_op(64, 1, 1, 0); return 0; }
    if (m == 0) {
        if (exp < 0) { alg_op(64, 1, 6, 0); return 0; }
        return alg_op(63, 3, "0", 0);
    }
    let abse = sl_ap_abs(exp);
    if (abse > 100000) { return sl_ap_big_pow_exact(a, alg_op(63, 8, exp, 0), "1"); }
    let res = alg_op(63, 3, "1e0", 0);
    let base = a;
    while (abse > 0 && res != 0 && base != 0) {
        if (abse % 2 == 1) { res = sl_ap_bf_mul(res, base); }
        abse = alg_op(64, 8, 8, abse / 2);
        if (abse > 0 && res != 0) { base = sl_ap_bf_mul(base, base); }
    }
    if (res == 0) { return 0; }
    if (exp < 0) { return sl_ap_bf_inv(res); }
    return res;
}

fn sl_ap_bf_to_double(x) {
    if (alg_op(63, 6, x, 0) == 0) { alg_op(64, 1, 1, 0); return 0; }
    let m = alg_op(63, 7, 1, 0);
    let e = alg_op(63, 7, 2, 0);
    if (m == 0) { return 0; }
    while (sl_ap_abs(m) >= 10) { m = m / 10; e = e + 1; }
    while (sl_ap_abs(m) < 1) { m = m * 10; e = e - 1; }
    if (e > 308) { alg_op(64, 1, 1, 0); return 0; }
    if (e < -324) { return 0; }
    if (e == 0) { return m; }
    return alg_op(63, 25, m, e);
}

fn sl_ap_bf_eval(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_BIGFLOAT) { return n; }
    if (k == K_FLOAT) { return alg_op(63, 1, nnum(n), 0); }
    if (k == K_NUM) { return alg_op(63, 1, nnum(n) / nden(n), 0); }
    if (k == K_BIG || (k == K_VAR && alg_op(63, 16, n, 0) == 1)) { return alg_op(63, 2, n, 0); }
    if (k == K_E) { return alg_op(63, 3, "2.718281828459045e0", 0); }
    if (k == K_PI) { return alg_op(63, 3, "3.141592653589793e0", 0); }
    if (k == K_EULERGAMMA) { return alg_op(63, 3, "0.5772156649015329e0", 0); }
    if (k == K_ADD) {
        let a = sl_ap_bf_eval(na(n));
        if (a == 0) { return 0; }
        let b = sl_ap_bf_eval(nb(n));
        if (b == 0) { return 0; }
        return sl_ap_bf_add(a, b);
    }
    if (k == K_MUL) {
        let a = sl_ap_bf_eval(na(n));
        if (a == 0) { return 0; }
        let b = sl_ap_bf_eval(nb(n));
        if (b == 0) { return 0; }
        return sl_ap_bf_mul(a, b);
    }
    if (k == K_SQRT) {
        let a = sl_ap_bf_eval(na(n));
        if (a == 0) { return 0; }
        if (alg_op(63, 6, a, 0) == 0) { alg_op(64, 1, 1, 0); return 0; }
        let m = alg_op(63, 7, 1, 0);
        let ex = alg_op(63, 7, 2, 0);
        if (m < 0) { alg_op(64, 1, 2, 0); return 0; }
        if (m == 0) { return alg_op(63, 3, "0", 0); }
        while (m >= 10) { m = m / 10; ex = ex + 1; }
        while (m < 1) { m = m * 10; ex = ex - 1; }
        if (sl_ap_abs(ex % 2) == 1) { m = m * 10; ex = ex - 1; }
        return alg_op(63, 1, alg_op(64, 8, 1, m), ex / 2);
    }
    if (k == K_ABS) {
        let a = sl_ap_bf_eval(na(n));
        if (a == 0) { return 0; }
        alg_op(63, 6, a, 0);
        return alg_op(63, 1, sl_ap_abs(alg_op(63, 7, 1, 0)), alg_op(63, 7, 2, 0));
    }
    if (k == K_SGN) {
        let a = sl_ap_bf_eval(na(n));
        if (a == 0) { return 0; }
        alg_op(63, 6, a, 0);
        let m = alg_op(63, 7, 1, 0);
        if (m > 0) { return alg_op(63, 3, "1e0", 0); }
        if (m < 0) { return alg_op(63, 3, "-1e0", 0); }
        return alg_op(63, 3, "0", 0);
    }
    if (k == K_LN || k == K_LOG) {
        let a = sl_ap_bf_eval(na(n));
        if (a == 0) { return 0; }
        if (alg_op(63, 6, a, 0) == 0) { alg_op(64, 1, 1, 0); return 0; }
        let m = alg_op(63, 7, 1, 0);
        let ex = alg_op(63, 7, 2, 0);
        if (m <= 0) {
            if (k == K_LN) { alg_op(64, 1, 3, 0); } else { alg_op(64, 1, 4, 0); }
            return 0;
        }
        while (m >= 10) { m = m / 10; ex = ex + 1; }
        while (m < 1) { m = m * 10; ex = ex - 1; }
        let lv = 0;
        if (k == K_LN) { lv = alg_op(64, 8, 2, m) + ex * (2302585092994046 / 1000000000000000); }
        else { lv = alg_op(64, 8, 3, m) + ex; }
        return alg_op(63, 1, lv, 0);
    }
    if (k == K_EXP) {
        let a = sl_ap_bf_eval(na(n));
        if (a == 0) { return 0; }
        alg_op(63, 6, a, 0);
        let m = alg_op(63, 7, 1, 0);
        let ex = alg_op(63, 7, 2, 0);
        if (m != 0) {
            while (sl_ap_abs(m) >= 10) { m = m / 10; ex = ex + 1; }
            while (sl_ap_abs(m) < 1) { m = m * 10; ex = ex - 1; }
        }
        if (ex > 300) {
            if (m > 0) { alg_op(64, 1, 5, 0); return 0; }
            return alg_op(63, 3, "0", 0);
        }
        if (ex < -300 || m == 0) { return alg_op(63, 3, "1e0", 0); }
        let u = sl_ap_bf_to_double(a);
        return sl_ap_bf_from_log10(u * (434294481903252 / 1000000000000000));
    }
    if (k == K_POW) {
        let a = sl_ap_bf_eval(na(n));
        if (a == 0) { return 0; }
        if (nden(n) == 1) { return sl_ap_bf_pow(a, nnum(n)); }
        alg_op(63, 6, a, 0);
        let m = alg_op(63, 7, 1, 0);
        let ev = nnum(n) / nden(n);
        if (m > 0) { return sl_ap_big_pow_exact(a, alg_op(63, 8, nnum(n), 0), alg_op(63, 8, nden(n), 0)); }
        if (m == 0) {
            if (ev > 0) { return alg_op(63, 3, "0", 0); }
            alg_op(64, 1, 6, 0);
            return 0;
        }
        alg_op(64, 1, 7, 0);
        return 0;
    }
    if (k == K_POWE) {
        let an = na(n);
        let bn = nb(n);
        if (alg_op(63, 16, bn, 0) == 1 || alg_op(63, 16, an, 0) == 1 || nk(an) == K_BIGFLOAT || (nk(an) == K_E && (nk(bn) == K_NUM || nk(bn) == K_FLOAT))) {
            let bp = sl_ap_big_pow(n);
            if (bp != 0) { return bp; }
        }
        let a = sl_ap_bf_eval(an);
        if (a == 0) { return 0; }
        let b = sl_ap_bf_eval(bn);
        if (b == 0) { return 0; }
        if (nk(bn) == K_NUM && nden(bn) == 1) { return sl_ap_bf_pow(a, nnum(bn)); }
        let ev = sl_ap_bf_to_double(b);
        if (ev == alg_op(64, 8, 4, ev) && sl_ap_abs(ev) <= 100000) {
            return sl_ap_bf_pow(a, ev);
        }
        let okp = alg_op(63, 6, a, 0);
        let m = alg_op(63, 7, 1, 0);
        let ex = alg_op(63, 7, 2, 0);
        if (m == 0) {
            if (ev > 0) { return alg_op(63, 3, "0", 0); }
            if (ev == 0) { return alg_op(63, 3, "1e0", 0); }
            alg_op(64, 1, 6, 0);
            return 0;
        }
        if (m < 0) {
            if (ev == alg_op(64, 8, 4, ev)) { return sl_ap_big_pow_exact(a, alg_op(63, 8, alg_op(64, 8, 4, ev), 0), "1"); }
            alg_op(64, 1, 7, 0);
            return 0;
        }
        if (sl_ap_abs(ex) > 1000000000 || okp == 0) {
            let fn4 = alg_op(63, 14, ev, 1);
            let fd4 = alg_op(63, 14, ev, 2);
            return sl_ap_big_pow_exact(a, fn4, fd4);
        }
        while (m >= 10) { m = m / 10; ex = ex + 1; }
        while (m < 1) { m = m * 10; ex = ex - 1; }
        return sl_ap_bf_from_log10((alg_op(64, 8, 3, m) + ex) * ev);
    }
    if ((k >= K_SIN && k <= K_TAN) || (k >= K_ASIN && k <= K_ATAN)) {
        let a = sl_ap_bf_eval(na(n));
        if (a == 0) { return 0; }
        alg_op(63, 6, a, 0);
        let m = alg_op(63, 7, 1, 0);
        let ex = alg_op(63, 7, 2, 0);
        if (m != 0) {
            while (sl_ap_abs(m) >= 10) { m = m / 10; ex = ex + 1; }
            while (sl_ap_abs(m) < 1) { m = m * 10; ex = ex - 1; }
        }
        let pi2 = 1570796326794897 / 1000000000000000;
        if (ex < -20 && m != 0) {
            if (k == K_COS) { return alg_op(63, 3, "1e0", 0); }
            if (k == K_ACOS) { return alg_op(63, 1, pi2, 0); }
            return a;
        }
        if (ex > 15 && m != 0) {
            if (k == K_ASIN) { alg_op(64, 1, 8, 0); return 0; }
            if (k == K_ACOS) { alg_op(64, 1, 9, 0); return 0; }
            if (k == K_ATAN) {
                if (m > 0) { return alg_op(63, 1, pi2, 0); }
                return alg_op(63, 1, 0 - pi2, 0);
            }
            alg_op(64, 1, 1, 0);
            return 0;
        }
        let dv = sl_ap_bf_to_double(a);
        return alg_op(63, 15, k, dv);
    }
    if (k == K_UNKNOWN) {
        let a = sl_ap_bf_eval(na(n));
        if (a == 0) { return 0; }
        return sl_ap_specfunc_bf(ntxt(n), a);
    }
    if (k == K_PSI) {
        let a = sl_ap_bf_eval(na(n));
        if (a == 0) { return 0; }
        let b = sl_ap_bf_eval(nb(n));
        if (b == 0) { return 0; }
        let xv = sl_ap_bf_to_double(a);
        let nv = sl_ap_bf_to_double(b);
        let rv = alg_op(63, 27, xv, nv);
        if (rv == 0) { return 0; }
        return alg_op(63, 1, rv, 0);
    }
    alg_op(64, 1, 1, 0);
    return 0;
}

fn sl_ap_bf_from_log10_sgn(lg, sg) {
    if (alg_op(64, 8, 5, lg) == 0) { alg_op(64, 1, 99, 0); return 0; }
    let ex = alg_op(64, 8, 8, lg);
    let frac = lg - ex;
    let mm = sg * alg_op(64, 8, 9, frac * (2302585092994046 / 1000000000000000));
    if (sl_ap_abs(mm) >= 10) { mm = mm / 10; ex = ex + 1; }
    else { if (sl_ap_abs(mm) < 1 && mm != 0) { mm = mm * 10; ex = ex - 1; } }
    return alg_op(63, 1, mm, ex);
}

fn sl_ap_stirling_log10(z) {
    let inv = 1 / z;
    let inv2 = inv * inv;
    let corr = inv * (1 / 12 - inv2 * (1 / 360 - inv2 * (1 / 1260 - inv2 / 1680)));
    let lnv = (918938533204673 / 1000000000000000) + (z - (1 / 2)) * alg_op(64, 8, 2, z) - z + corr;
    return lnv * (434294481903252 / 1000000000000000);
}

fn sl_ap_specfunc_bf(nm, bf_a) {
    if (bf_a == 0) { return 0; }
    if (alg_op(63, 6, bf_a, 0) == 0) { alg_op(64, 1, 99, 0); return 0; }
    let m = alg_op(63, 7, 1, 0);
    let ex = alg_op(63, 7, 2, 0);
    if (m != 0) {
        while (sl_ap_abs(m) >= 10) { m = m / 10; ex = ex + 1; }
        while (sl_ap_abs(m) < 1) { m = m * 10; ex = ex - 1; }
    }
    let ln10 = 2302585092994046 / 1000000000000000;
    if (nm == "tanh") {
        if (ex >= 2) {
            if (m > 0) { return alg_op(63, 3, "1e0", 0); }
            return alg_op(63, 3, "-1e0", 0);
        }
        if (ex < -20) { return bf_a; }
    }
    if (nm == "sinh" || nm == "cosh") {
        if (ex > 300) { alg_op(64, 1, 5, 0); return 0; }
        if (ex >= 2) {
            let xv = m * alg_op(64, 8, 9, ex * ln10);
            let lg = sl_ap_abs(xv) * (434294481903252 / 1000000000000000) - (301029995663981 / 1000000000000000);
            let sg = 1;
            if (nm == "sinh" && m < 0) { sg = -1; }
            return sl_ap_bf_from_log10_sgn(lg, sg);
        }
    }
    if (nm == "gamma" || nm == "factorial") {
        if (ex > 12) { alg_op(64, 1, 5, 0); return 0; }
        let zv = 0;
        if (m != 0 && ex >= -300) { zv = m * alg_op(64, 8, 9, ex * ln10); }
        if (nm == "factorial") {
            if (zv < 0 || zv != alg_op(64, 8, 8, zv)) { alg_op(64, 1, 11, 0); return 0; }
            zv = zv + 1;
        }
        if (zv > 150) { return sl_ap_bf_from_log10_sgn(sl_ap_stirling_log10(zv), 1); }
        if (zv < -150) {
            if (zv == alg_op(64, 8, 8, zv)) { alg_op(64, 1, 12, 0); return 0; }
            let zm = zv - 2 * alg_op(64, 8, 8, zv / 2);
            let sp = alg_op(64, 8, 6, 180 * zm);
            if (sl_ap_abs(sp) <= 1 / 1000000000000000) { alg_op(64, 1, 12, 0); return 0; }
            let lg_den = sl_ap_stirling_log10(1 - zv) + alg_op(64, 8, 3, sl_ap_abs(sp));
            let lg_res = (497149872694134 / 1000000000000000) - lg_den;
            let sg2 = 1;
            if (sp < 0) { sg2 = -1; }
            return sl_ap_bf_from_log10_sgn(lg_res, sg2);
        }
    }
    if (ex > 308) {
        if (nm == "asinh" || nm == "acosh") {
            if (nm == "acosh" && m < 0) { alg_op(64, 1, 13, 0); return 0; }
            let lnv = alg_op(64, 8, 2, 2 * sl_ap_abs(m)) + ex * ln10;
            if (nm == "asinh" && m < 0) { lnv = 0 - lnv; }
            return alg_op(63, 1, lnv, 0);
        }
        if (nm == "atanh") { alg_op(64, 1, 14, 0); return 0; }
        alg_op(64, 1, 99, 0);
        return 0;
    }
    return alg_op(63, 26, nm, bf_a);
}

fn sl_approx_scalar(ch) {
    if (ch == 0) { return 0; }
    if (alg_op(64, 3, ch, 0) == 1) {
        return sl_ap_sqrt_sci_pair(alg_op(64, 5, 3, 0), alg_op(64, 5, 4, 0), alg_op(64, 5, 1, 0), alg_op(64, 5, 2, 0));
    }
    if (nk(ch) == K_SQRT && alg_op(63, 17, na(ch), 0) == 1) {
        let bf_sq = sl_ap_bf_eval(na(ch));
        if (bf_sq != 0 && alg_op(63, 6, bf_sq, 0) == 1) {
            return sl_ap_sqrt_sci_pair(alg_op(63, 7, 1, 0), alg_op(63, 7, 2, 0), 1, 0);
        }
        return 0;
    }
    if (alg_op(63, 18, ch, 0) == 1) {
        let len = nden(ch);
        alg_op(8, 1, nk(ch), 0);
        let i = 1;
        while (i <= len) {
            let elem = sl_approx_scalar(alg_op(8, 4, ch, i));
            if (elem == 0) {
                alg_op(8, 5, 0, 0);
                return 0;
            }
            alg_op(8, 2, elem, 0);
            i = i + 1;
        }
        return alg_op(8, 3, 0, 0);
    }
    if (nk(ch) == K_BIGFLOAT) { return ch; }
    if (alg_op(63, 16, ch, 0) == 1) { return alg_op(63, 2, ch, 0); }
    if (alg_op(62, 1, ch, 0) == 1) { return alg_op(63, 20, ch, 0); }
    let bp = sl_ap_big_pow(ch);
    if (bp != 0) { return bp; }
    let ev = alg_op(64, 2, ch, 0);
    if (ev > 0) { return ev; }
    if (ev == -2) {
        let bf = sl_ap_bf_eval(ch);
        if (bf != 0) {
            let bk = nk(bf);
            if (bk == K_BIGFLOAT || bk == K_FLOAT) { return bf; }
            if (bk == K_NUM) { return alg_op(64, 6, nnum(bf) / nden(bf), 0); }
        }
        alg_op(64, 1, 1, 0);
    }
    return 0;
}

fn sl_approx_pass(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_ADD) { return mkadd(sl_approx_pass(na(n)), sl_approx_pass(nb(n))); }
    if (k == K_MUL) { return mkmul(sl_approx_pass(na(n)), sl_approx_pass(nb(n))); }
    if (k == K_POW) { return mkpow(sl_approx_pass(na(n)), nnum(n)); }
    if (k == K_POWE) { return mkpowexpr(sl_approx_pass(na(n)), sl_approx_pass(nb(n))); }
    if (k == K_CMP) {
        let ca = sl_approx_pass(na(n));
        let cb = sl_approx_pass(nb(n));
        if (ca == na(n) && cb == nb(n)) { return n; }
        alg_op(64, 10, n, 0);
        return alg_op(64, 9, ca, cb);
    }
    if (k == K_APPROX) {
        let inner = sl_approx_pass(na(n));
        if (inner == 0) { return 0; }
        if (nk(inner) == K_UN) { return inner; }
        return sl_approx_scalar(inner);
    }
    if (k >= K_SIN && k <= K_ATAN) { return alg_op(64, 12, k, sl_approx_pass(na(n))); }
    if (k == K_PSI) { return alg_op(64, 28, n, 0); }
    if (k == K_UNKNOWN && ntxt(n) == "zeta") {
        let argn = sl_approx_pass(na(n));
        if (argn == 0) { return 0; }
        let sv = sl_approx_scalar(argn);
        if (sv == 0) { return 0; }
        let svk = nk(sv);
        let sval = 0;
        if (svk == K_FLOAT) { sval = nnum(sv); }
        else { if (svk == K_NUM) { sval = nnum(sv) / nden(sv); } else { return 0; } }
        if (sval <= 1) { alg_op(64, 1, 15, 0); return 0; }
        let zv = sl_zeta_float(sval);
        if (zv == 0) { alg_op(64, 1, 15, 0); return 0; }
        return alg_op(64, 6, zv, 0);
    }
    if (k == K_UNKNOWN) { return alg_op(64, 11, n, sl_approx_pass(na(n))); }
    return n;
}

fn sl_ig_sample(f, t, mode, ta, tb) {
    let xx = t;
    let fac = 1;
    if (mode == 1) {
        let u = 1 - t;
        xx = ta + t / u;
        fac = 1 / (u * u);
    } else {
        if (mode == 2) {
            let u = 1 - t;
            xx = tb - t / u;
            fac = 1 / (u * u);
        } else {
            if (mode == 3) {
                let u = 1 - t * t;
                xx = t / u;
                fac = (1 + t * t) / (u * u);
            } else {
                if (mode == 4) {
                    let t2 = t * t;
                    let t4 = t2 * t2;
                    let t8 = t4 * t4;
                    xx = ta + (tb - ta) * t8;
                    fac = (tb - ta) * 8 * t4 * t2 * t;
                } else {
                    if (mode == 5) {
                        let u = 1 - t;
                        let u2 = u * u;
                        let u4 = u2 * u2;
                        let u8 = u4 * u4;
                        xx = ta + (tb - ta) * (1 - u8);
                        fac = (tb - ta) * 8 * u4 * u2 * u;
                    } else {
                        if (mode == 6) {
                            let ang = (3141592653589793 / 1000000000000000) * t * (572957795130823 / 10000000000000);
                            let sd = alg_op(64, 8, 6, ang);
                            let cd = alg_op(64, 8, 7, ang);
                            xx = ta + (tb - ta) * (1 - cd) / 2;
                            fac = (tb - ta) * (1570796326794897 / 1000000000000000) * sd;
                        }
                    }
                }
            }
        }
    }
    let ev = alg_op(65, 8, f, xx);
    if (alg_op(65, 9, 0, 0) == 0) { return 0; }
    let sv = ev * fac;
    if (alg_op(64, 8, 5, sv) == 0) { return 0; }
    return sv;
}

fn sl_ig_panel(f, lo, hi, mode, ta, tb) {
    let mid = (lo + hi) / 2;
    let half = (hi - lo) / 2;
    let ks = 0;
    let gs = 0;
    let i = 1;
    while (i <= 7) {
        let x = alg_op(65, 3, 1, i);
        let vp = sl_ig_sample(f, mid + half * x, mode, ta, tb);
        if (alg_op(65, 9, 0, 0) == 0 || alg_op(64, 8, 5, vp) == 0) { return 0; }
        let vm = sl_ig_sample(f, mid - half * x, mode, ta, tb);
        if (alg_op(65, 9, 0, 0) == 0 || alg_op(64, 8, 5, vm) == 0) { return 0; }
        let s = vp + vm;
        ks = ks + alg_op(65, 3, 2, i) * s;
        gs = gs + alg_op(65, 3, 3, i) * s;
        i = i + 1;
    }
    let v0 = sl_ig_sample(f, mid, mode, ta, tb);
    if (alg_op(65, 9, 0, 0) == 0 || alg_op(64, 8, 5, v0) == 0) { return 0; }
    ks = ks + alg_op(65, 2, 6, 0) * v0;
    gs = gs + alg_op(65, 3, 3, 8) * v0;
    let pk = half * ks;
    let pe = sl_ap_abs(pk - half * gs);
    alg_op(65, 11, pk, pe);
    return 1;
}

fn sl_ig_run(f, vname) {
    alg_op(65, 1, vname, 0);
    let lo = alg_op(65, 2, 1, 0);
    let hi = alg_op(65, 2, 2, 0);
    let mode = alg_op(65, 2, 3, 0);
    let ta = alg_op(65, 2, 4, 0);
    let tb = alg_op(65, 2, 5, 0);
    let total = 0;
    let kc = 0;
    let ok = 1;
    let conv = 1;
    let m0 = lo + (381966011250105 / 1000000000000000) * (hi - lo);
    if (alg_op(64, 8, 5, m0) == 1 && m0 > lo && m0 < hi) {
        alg_op(65, 5, 1, 0);
        alg_op(65, 4, m0, hi);
        alg_op(65, 4, lo, m0);
    } else {
        alg_op(65, 5, 0, 0);
        alg_op(65, 4, lo, hi);
    }
    let steps = 0;
    while (alg_op(65, 2, 7, 0) > 0 && ok == 1 && steps < 1200) {
        alg_op(65, 6, 0, 0);
        let l = alg_op(65, 7, 1, 0);
        let h = alg_op(65, 7, 2, 0);
        let d = alg_op(65, 7, 3, 0);
        if (alg_op(64, 8, 5, l) == 0 || alg_op(64, 8, 5, h) == 0 || h <= l || alg_op(64, 8, 5, h - l) == 0) {
            ok = 0;
        } else {
            if (sl_ig_panel(f, l, h, mode, ta, tb) == 0) {
                ok = 0;
            } else {
                let pk = alg_op(65, 7, 4, 0);
                let pe = alg_op(65, 7, 5, 0);
                let tol = (1 / 100000000000) * (1 + sl_ap_abs(pk));
                if (d >= 14 || pe <= tol || steps >= 260) {
                    if ((d >= 14 && pe > tol) || steps >= 260) { conv = 0; }
                    let yv = pk - kc;
                    let tv = total + yv;
                    kc = (tv - total) - yv;
                    total = tv;
                } else {
                    let m = (l + h) / 2;
                    if (m <= l || m >= h) {
                        if (pe > tol) { conv = 0; }
                        let yv = pk - kc;
                        let tv = total + yv;
                        kc = (tv - total) - yv;
                        total = tv;
                    } else {
                        alg_op(65, 5, d + 1, 0);
                        alg_op(65, 4, l, m);
                        alg_op(65, 4, m, h);
                    }
                }
            }
        }
        steps = steps + 1;
    }
    if (alg_op(65, 2, 7, 0) > 0 || alg_op(64, 8, 5, total) == 0) {
        conv = 0;
        if (alg_op(64, 8, 5, total) == 0) { ok = 0; }
    }
    alg_op(65, 10, ok, conv);
    if (ok == 0) { return 0; }
    return total;
}


# ---- EulerGamma / zeta / exact Psi helpers (DSL) -------------------------
# Heavy lifting for zeta and the exact Psi reductions lives in DSL; native GS
# only provides thin bridges (kind constants, parser, printer, eval hooks).

fn sl_mkfrac(nn, dd) {
    if (nt_cmp(nn, "0") == 0) { return mknum(0, 1); }
    if (nt_cmp(dd, "1") == 0) { return mkbig(nn); }
    let nnode = mkbig(nn);
    let dnode = mkbig(dd);
    return mkmul(nnode, mkpow(dnode, -1));
}

fn sl_pow_str(b, e) {
    let r = "1";
    let i = 0;
    while (i < e) {
        r = nt_mul(r, b);
        i = i + 1;
    }
    return r;
}

fn sl_fact_str(n) {
    let r = "1";
    let i = 2;
    while (i <= n) {
        r = nt_mul(r, alg_op(63, 8, i, 0));
        i = i + 1;
    }
    return r;
}

# zeta(2k) = coeff(k) * pi^(2k), up to zeta(40).
fn sl_zeta_even_coeff(k) {
    if (k == 2) { return sl_mkfrac("1", "6"); }
    if (k == 4) { return sl_mkfrac("1", "90"); }
    if (k == 6) { return sl_mkfrac("1", "945"); }
    if (k == 8) { return sl_mkfrac("1", "9450"); }
    if (k == 10) { return sl_mkfrac("1", "93555"); }
    if (k == 12) { return sl_mkfrac("691", "638512875"); }
    if (k == 14) { return sl_mkfrac("2", "18243225"); }
    if (k == 16) { return sl_mkfrac("3617", "325641566250"); }
    if (k == 18) { return sl_mkfrac("43867", "38979295480125"); }
    if (k == 20) { return sl_mkfrac("174611", "1531329465290625"); }
    if (k == 22) { return sl_mkfrac("155366", "13447856940643125"); }
    if (k == 24) { return sl_mkfrac("236364091", "201919571963756521875"); }
    if (k == 26) { return sl_mkfrac("1315862", "11094481976030578125"); }
    if (k == 28) { return sl_mkfrac("6785560294", "564653660170076273671875"); }
    if (k == 30) { return sl_mkfrac("6892673020804", "5660878804669082674070015625"); }
    if (k == 32) { return sl_mkfrac("7709321041217", "62490220571022341207266406250"); }
    if (k == 34) { return sl_mkfrac("151628697551", "12130454581433748587292890625"); }
    if (k == 36) { return sl_mkfrac("26315271553053477373", "20777977561866588586487628662044921875"); }
    if (k == 38) { return sl_mkfrac("308420411983322", "2403467618492375776343276883984375"); }
    if (k == 40) { return sl_mkfrac("261082718496449122051", "20080431172289638826798401128390556640625"); }
    return 0;
}

fn sl_zeta_exact_node(arg) {
    if (nk(arg) != K_NUM || nden(arg) != 1) { return 0; }
    let z = nnum(arg);
    if (z < 2 || z > 40 || z % 2 != 0) { return 0; }
    let c = sl_zeta_even_coeff(z);
    if (c == 0) { return 0; }
    return mkmul(c, mkpow(mkvar("pi"), z));
}

fn sl_zeta_rise(s, cnt) {
    let r = 1;
    let i = 0;
    while (i < cnt) {
        r = r * (s + i);
        i = i + 1;
    }
    return r;
}

# Real zeta(s) for s > 1 via Euler-Maclaurin (N=32, B2..B16).
fn sl_zeta_float(s) {
    if (s <= 1) { return 0; }
    let N = 32;
    let lnN = alg_op(64, 8, 2, N);
    let ns = alg_op(64, 8, 9, 0 - s * lnN);
    let total = 0;
    let k = 1;
    while (k < N) {
        let lnk = alg_op(64, 8, 2, k);
        total = total + alg_op(64, 8, 9, 0 - s * lnk);
        k = k + 1;
    }
    total = total + N * ns / (s - 1) + ns / 2;
    let invN = 1 / N;
    let invN2 = invN * invN;
    let invpow = invN;
    total = total + (1 / 12) * sl_zeta_rise(s, 1) * ns * invpow;
    invpow = invpow * invN2;
    total = total + ((0 - 1) / 720) * sl_zeta_rise(s, 3) * ns * invpow;
    invpow = invpow * invN2;
    total = total + (1 / 30240) * sl_zeta_rise(s, 5) * ns * invpow;
    invpow = invpow * invN2;
    total = total + ((0 - 1) / 1209600) * sl_zeta_rise(s, 7) * ns * invpow;
    invpow = invpow * invN2;
    total = total + (1 / 47900160) * sl_zeta_rise(s, 9) * ns * invpow;
    invpow = invpow * invN2;
    total = total + ((0 - 691) / 1307674368000) * sl_zeta_rise(s, 11) * ns * invpow;
    invpow = invpow * invN2;
    total = total + (7 / 523069747200) * sl_zeta_rise(s, 13) * ns * invpow;
    invpow = invpow * invN2;
    total = total + ((0 - 3617) / 510 / 20922789888000) * sl_zeta_rise(s, 15) * ns * invpow;
    return total;
}

fn sl_zeta_node(v) {
    let ex = sl_zeta_exact_node(mknum(v, 1));
    if (ex != 0) { return ex; }
    return alg_op(69, mknum(v, 1), 0, 0);
}

# Base value Psi(1, n) (half=0) or Psi(1/2, n) (half=1); n >= 0.
fn sl_psi_base(n, half) {
    if (n == 0) {
        let eg = mkvar("euler_gamma");
        if (half == 1) {
            let ln2 = alg_op(1, K_LN, mknum(2, 1), 0);
            let t2 = mkmul(mknum(2, 1), ln2);
            return mkadd(mkneg(eg), mkneg(t2));
        }
        return mkneg(eg);
    }
    let z = sl_zeta_node(n + 1);
    if (z == 0) { return 0; }
    let fac_s = sl_fact_str(n);
    if (half == 1) {
        let p2 = sl_pow_str("2", n + 1);
        fac_s = nt_mul(fac_s, nt_sub(p2, "1"));
    }
    if (n % 2 == 0) { fac_s = nt_mul(fac_s, "-1"); }
    return mkmul(mkbig(fac_s), z);
}

# Exact Psi(x, n) for integer / half-integer x and integer n >= 0.
# Returns 0 when the input is outside the exact-reduction envelope.
fn sl_psi_exact(x, n) {
    if (nk(x) != K_NUM || nk(n) != K_NUM) { return 0; }
    if (nden(n) != 1) { return 0; }
    let ord = nnum(n);
    if (ord < 0 || ord > 40) { return 0; }
    let xn = nnum(x);
    let xd = nden(x);
    if (xd == 2 && xn % 2 == 0) { xd = 1; xn = xn / 2; }
    if (xd != 1 && xd != 2) { return 0; }
    let p = ord + 1;
    let rec_fact = "1";
    if (ord > 0) { rec_fact = sl_fact_str(ord); }
    let sign_rec = 1;
    if (ord % 2 == 1) { sign_rec = -1; }
    if (xd == 1) {
        if (xn <= 0 || xn > 400) { return 0; }
        if ((xn - 1) * p > 4000) { return 0; }
        let base = sl_psi_base(ord, 0);
        if (base == 0) { return 0; }
        if (xn > 1) {
            let nstr = "0";
            let dstr = "1";
            let k = 1;
            while (k < xn) {
                let ks = alg_op(63, 8, k, 0);
                let tden = sl_pow_str(ks, p);
                let oldn = nstr;
                nstr = nt_add(nt_mul(oldn, tden), dstr);
                dstr = nt_mul(dstr, tden);
                let g = nt_gcd(nstr, dstr);
                if (nt_cmp(g, "1") != 0) {
                    nstr = nt_div(nstr, g);
                    dstr = nt_div(dstr, g);
                }
                k = k + 1;
            }
            if (nt_cmp(nstr, "0") != 0) {
                let sn = sl_mkfrac(nstr, dstr);
                let coef = rec_fact;
                if (sign_rec < 0) { coef = nt_mul(coef, "-1"); }
                let term = mkmul(mkbig(coef), sn);
                base = mkadd(base, term);
            }
        }
        return base;
    }
    if (xn % 2 == 0) { return 0; }
    let mshift = (xn - 1) / 2;
    let terms = mshift;
    if (terms < 0) { terms = 0 - terms; }
    if (terms > 200 || terms * p > 4000) { return 0; }
    let base = sl_psi_base(ord, 1);
    if (base == 0) { return 0; }
    if (terms > 0) {
        let nstr = "0";
        let dstr = "1";
        let pow2 = sl_pow_str("2", p);
        if (mshift > 0) {
            let j = 0;
            while (j < mshift) {
                let odd = 2 * j + 1;
                let tden = sl_pow_str(alg_op(63, 8, odd, 0), p);
                let oldn = nstr;
                nstr = nt_add(nt_mul(oldn, tden), nt_mul(pow2, dstr));
                dstr = nt_mul(dstr, tden);
                let g = nt_gcd(nstr, dstr);
                if (nt_cmp(g, "1") != 0) { nstr = nt_div(nstr, g); dstr = nt_div(dstr, g); }
                j = j + 1;
            }
        } else {
            let q = 0 - mshift;
            let j = 0;
            while (j < q) {
                let den = 1 - 2 * q + 2 * j;
                let traw = sl_pow_str(alg_op(63, 8, den, 0), p);
                let tnum = pow2;
                let tden = traw;
                if (nt_cmp(tden, "0") < 0) {
                    tden = nt_mul(tden, "-1");
                    tnum = nt_mul(tnum, "-1");
                }
                let oldn = nstr;
                nstr = nt_add(nt_mul(oldn, tden), nt_mul(tnum, dstr));
                dstr = nt_mul(dstr, tden);
                let g = nt_gcd(nstr, dstr);
                if (nt_cmp(g, "1") != 0) { nstr = nt_div(nstr, g); dstr = nt_div(dstr, g); }
                j = j + 1;
            }
        }
        if (nt_cmp(nstr, "0") != 0) {
            let sn = sl_mkfrac(nstr, dstr);
            let coef = rec_fact;
            if (sign_rec < 0) { coef = nt_mul(coef, "-1"); }
            let term = mkmul(mkbig(coef), sn);
            if (mshift > 0) { base = mkadd(base, term); } else { base = mkadd(base, mkneg(term)); }
        }
    }
    return base;
}

# ---- entry point --------------------------------------------------------

fn alg_main(op, a, b, c) {
    if (op == 1) { return sl_p2e_walk(a); }
    if (op == 2) { return sl_tt_apply(a, b); }
    if (op == 3) { return sl_tt_has_sym_den(a); }
    if (op == 4) { return sl_ra_walk(a); }
    if (op == 5) { return sl_ap_run(a, b); }
    if (op == 6) { return sl_sqt_sqrt_poly(a); }
    if (op == 7) { return sl_cx_pair(a); }
    if (op == 8) { return sl_cx_arg(a, b); }
    if (op == 9) { return sl_approx_pass(a); }
    if (op == 10) { return sl_ig_run(a, b); }
    if (op == 11) { return sl_ap_bf_eval(a); }
    if (op == 12) { return sl_ap_sqrt_sci_pair(alg_op(64, 5, 3, 0), alg_op(64, 5, 4, 0), alg_op(64, 5, 1, 0), alg_op(64, 5, 2, 0)); }
    if (op == 13) { return sl_approx_scalar(a); }
    if (op == 14) { return sl_zeta_exact_node(a); }
    if (op == 15) { return sl_zeta_float(a); }
    if (op == 16) { return sl_psi_exact(a, b); }
    return 0;
}
