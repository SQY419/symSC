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
native isvar(e, v);
native iszero(a);
native isone(a);
native sign(a);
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
native gb_op(op, a, b);
native risch_op(op, a, b, c);
native sys_nl_op(op, a, b, c);
native nt_add(a, b);
native nt_sub(a, b);
native nt_mul(a, b);
native nt_div(a, b);
native nt_mod(a, b);
native nt_cmp(a, b);
native nt_abs(a);
native nt_len(a);
native nt_gcd(a, b);
native mkbig(t);
native same(a, b);
native cs_op(op, a, b, c);
native nt_node(s);
native nt_modmul(a, b, m);
native mksqrt(a);
native simp(a);
native is_zero_strong(a);
native solve_err(msg);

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
            let r1 = alg_op(1, K_SQRT, mkadd(u, mknum(1, 1)), 0);
            let r2 = alg_op(1, K_SQRT, mkadd(u, mknum(-1, 1)), 0);
            return alg_op(1, K_LN, mkadd(mkmul(r1, r2), u), 0);
        }
        if (nm == "atanh") {
            let l1 = alg_op(1, K_LN, mkadd(mknum(1, 1), u), 0);
            let l2 = alg_op(1, K_LN, mkadd(mknum(1, 1), mkneg(u)), 0);
            return mkmul(mknum(1, 2), mkadd(l1, mkneg(l2)));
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
    let ro_inv = sl_ro_den_rationalize(den);
    if (ro_inv != 0) { return ro_inv; }
    if (sl_ra_has_sqrt(den) == 0) { return 0; }
    let n0_ra = vm_node_budget(0, 0);
    if (n0_ra > 18000) { return 0; }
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
                    if (p <= 10000 && q <= 10000 && sl_eval_sgn(u) == 1 && sl_eval_sgn(cnum) == 1) {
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
        if (sp_op(19, 7, den, 0) == 1 && is_zero_strong(den) == 1) {
            return alg_op(5, 0, 0, 0);
        }
        let a = na(den);
        let b = nb(den);
        let direct = alg_op(20, a, b, 0);
        if (direct != 0) { return direct; }
        let num = mkadd(a, mkneg(b));
        let d2 = mkadd(mkpow(a, 2), mkneg(mkpow(b, 2)));
        let ed = alg_op(7, 1, d2, 0);
        if (vm_node_budget(0, 0) - n0_ra > 2500) { return 0; }
        if (ed != 0) { d2 = ed; }
        let rd = alg_op(7, 2, d2, 0);
        if (vm_node_budget(0, 0) - n0_ra > 2500) { return 0; }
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
        if (nk(d2) == K_NUM || nk(d2) == K_BIG) {
            let inv_d2 = mkpow(d2, -1);
            return mkadd(mkmul(a, inv_d2), mkneg(mkmul(b, inv_d2)));
        }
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
        if (nnum(n) < 0) {
            let rd = sl_ra_den(bv);
            if (rd != 0) {
                if (nnum(n) == -1) { return rd; }
                return mkpow(rd, 0 - nnum(n));
            }
            return mkpow(bv, nnum(n));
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
            if (sl_cx_ln(mkadd(mknum(1, 1), cr), ci) == 0) { return 0; }
            let l1r = alg_op(61, 1, 0, 0);
            let l1i = alg_op(61, 2, 0, 0);
            if (sl_cx_ln(mkadd(mknum(1, 1), mkneg(cr)), mkneg(ci)) == 0) { return 0; }
            let l2r = alg_op(61, 1, 0, 0);
            let l2i = alg_op(61, 2, 0, 0);
            let half = mknum(1, 2);
            return sl_cx_ret(mkmul(half, mkadd(l1r, mkneg(l2r))), mkmul(half, mkadd(l1i, mkneg(l2i))));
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
    if (k == K_ROOTOF) { return sl_ro_approx(n, 3); }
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
        let nv = sl_ap_bf_to_double(b);
        if (alg_op(64, 8, 5, nv) == 0 || nv < 0 || nv != alg_op(64, 8, 8, nv) || nv > 170) {
            if (nv > 170) { alg_op(64, 1, 17, 0); } else { alg_op(64, 1, 16, 0); }
            return 0;
        }
        if (alg_op(63, 6, a, 0) == 1) {
            let ma = alg_op(63, 7, 1, 0);
            let exa = alg_op(63, 7, 2, 0);
            if (ma != 0) {
                while (sl_ap_abs(ma) >= 10) { ma = ma / 10; exa = exa + 1; }
                while (sl_ap_abs(ma) < 1) { ma = ma * 10; exa = exa - 1; }
            }
            if (ma > 0 && exa >= 20) {
                if (nv == 0) {
                    let ln10_p = "2.302585092994046" + 0;
                    return alg_op(63, 1, alg_op(64, 8, 2, ma) + exa * ln10_p, 0);
                }
                let lg_fact = 0;
                let fi = 2;
                while (fi < nv) {
                    lg_fact = lg_fact + alg_op(64, 8, 3, fi);
                    fi = fi + 1;
                }
                let lg_z = alg_op(64, 8, 3, ma) + exa;
                let lg_p = lg_fact - nv * lg_z;
                let sg_p = 1;
                if (nv % 2 == 0) { sg_p = -1; }
                return sl_ap_bf_from_log10_sgn(lg_p, sg_p);
            }
        }
        let xv = sl_ap_bf_to_double(a);
        let rv = sl_psi_float(xv, nv);
        if (alg_op(63, 27, 7, 0) == 1) { return 0; }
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
        if (nm == "sinh" && ex < -20) { return bf_a; }
        if (nm == "cosh" && ex < -20) { return alg_op(63, 3, "1e0", 0); }
        if (ex >= 2) {
            let sg = 1;
            if (nm == "sinh" && m < 0) { sg = -1; }
            if (ex <= 14) {
                let xv = m * alg_op(64, 8, 9, ex * ln10);
                let lg = sl_ap_abs(xv) * ("0.43429448190325183" + 0) - ("0.3010299956639812" + 0);
                return sl_ap_bf_from_log10_sgn(lg, sg);
            }
            let am = sl_ap_abs(m);
            let m_scaled = alg_op(63, 8, alg_op(64, 8, 8, am * 1000000000000000 + ("0.5" + 0)), 0);
            let log10e_big = "4342944819032518276511289189166050822943970058036665661144537831658646492088707747292249493384317483";
            let prod = nt_mul(m_scaled, log10e_big);
            let shift = 115 - ex;
            if (shift > 10) {
                let p_len = nt_len(prod);
                let int_s = "0";
                let frac_s = prod;
                if (p_len > shift) {
                    int_s = alg_op(63, 11, prod, p_len - shift);
                    frac_s = alg_op(63, 12, prod, p_len - shift + 1);
                } else {
                    while (nt_len(frac_s) < shift) { frac_s = alg_op(63, 9, "0", frac_s); }
                }
                let f15 = alg_op(63, 11, frac_s, 15);
                let fval = (f15 + 0) / 1000000000000000 - ("0.3010299956639812" + 0);
                if (fval < 0) {
                    fval = fval + 1;
                    int_s = nt_sub(int_s, "1");
                }
                let mm = sg * alg_op(64, 8, 9, fval * ln10);
                return alg_op(63, 22, mm, int_s);
            }
            alg_op(64, 1, 5, 0);
            return 0;
        }
    }
    if (nm == "asinh" && ex < -20) { return bf_a; }
    if (nm == "atanh" && ex < -20) { return bf_a; }
    if (nm == "zeta") {
        if (m > 0 && ex >= 2) { return alg_op(63, 3, "1e0", 0); }
        if (m <= 0 || ex < 0 || (ex == 0 && m <= 1)) { alg_op(64, 1, 15, 0); return 0; }
    }
    if (nm == "gamma" || nm == "factorial") {
        if (ex > 12) { alg_op(64, 1, 5, 0); return 0; }
        if (nm == "gamma" && m != 0 && ex < -20) {
            return alg_op(63, 1, 1 / m, 0 - ex);
        }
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
            if (sp == 0) { alg_op(64, 1, 12, 0); return 0; }
            let lg_den = sl_ap_stirling_log10(1 - zv) + alg_op(64, 8, 3, sl_ap_abs(sp));
            let lg_res = ("0.49714987269413385" + 0) - lg_den;
            let sg2 = 1;
            if (sp < 0) { sg2 = -1; }
            return sl_ap_bf_from_log10_sgn(lg_res, sg2);
        }
    }
    if (ex >= 308) {
        if (nm == "asinh" || nm == "acosh") {
            if (nm == "acosh" && m < 0) { alg_op(64, 1, 13, 0); return 0; }
            let lnv = alg_op(64, 8, 2, sl_ap_abs(m)) + ("0.6931471805599453" + 0) + ex * ln10;
            if (nm == "asinh" && m < 0) { lnv = 0 - lnv; }
            return alg_op(63, 1, lnv, 0);
        }
        if (nm == "atanh") { alg_op(64, 1, 14, 0); return 0; }
        alg_op(64, 1, 99, 0);
        return 0;
    }
    let dv = 0;
    if (m != 0 && ex >= -320) {
        dv = sl_ap_bf_to_double(bf_a);
    }
    let fv = sl_specfunc_eval_float(nm, dv);
    return alg_op(63, 1, fv, 0);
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
        let mark = ro_mark();
        let buf = ro_pnew(len + 1);
        let i = 1;
        while (i <= len) {
            let elem = sl_approx_scalar(alg_op(8, 4, ch, i));
            if (elem == 0) {
                ro_rel(mark);
                return 0;
            }
            ro_raw_set(buf, i - 1, elem, 1);
            i = i + 1;
        }
        alg_op(8, 1, nk(ch), 0);
        i = 0;
        while (i < len) {
            alg_op(8, 2, ro_pn_get(buf, i), 0);
            i = i + 1;
        }
        let out_c = alg_op(8, 3, 0, 0);
        ro_rel(mark);
        return out_c;
    }
    if (nk(ch) == K_ROOTOF) { return sl_ro_approx(ch, 0); }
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
    if (k == K_PSI) {
        let pa = sl_approx_pass(na(n));
        if (pa == 0) { return 0; }
        let pb = sl_approx_pass(nb(n));
        if (pb == 0) { return 0; }
        let pn = n;
        if (pa != na(n) || pb != nb(n)) {
            pn = sp_op(13, n, pa, pb);
            if (pn == 0 || nk(pn) != K_PSI) { return pn; }
        }
        return alg_op(64, 28, pn, 0);
    }
    if (k == K_UNKNOWN && ntxt(n) == "zeta") {
        let argn = sl_approx_pass(na(n));
        if (argn == 0) { return 0; }
        let sv = sl_approx_scalar(argn);
        if (sv == 0) { return 0; }
        let svk = nk(sv);
        if (svk == K_BIGFLOAT) {
            if (alg_op(63, 6, sv, 0) == 1) {
                let mz = alg_op(63, 7, 1, 0);
                let exz = alg_op(63, 7, 2, 0);
                if (mz != 0) {
                    while (sl_ap_abs(mz) >= 10) { mz = mz / 10; exz = exz + 1; }
                    while (sl_ap_abs(mz) < 1) { mz = mz * 10; exz = exz - 1; }
                }
                if (mz > 0 && exz >= 2) { return alg_op(64, 6, 1, 0); }
                if (mz <= 0 || exz < 0 || (exz == 0 && mz <= 1)) { alg_op(64, 1, 15, 0); return 0; }
                let sv_d = sl_ap_bf_to_double(sv);
                if (sv_d > 55) { return alg_op(64, 6, 1, 0); }
                let zv_b = sl_zeta_float(sv_d);
                if (zv_b == 0) { alg_op(64, 1, 15, 0); return 0; }
                return alg_op(64, 6, zv_b, 0);
            }
            return 0;
        }
        let sval = 0;
        if (svk == K_FLOAT) { sval = nnum(sv); }
        else { if (svk == K_NUM) { sval = nnum(sv) / nden(sv); } else { return 0; } }
        if (sval <= 1) { alg_op(64, 1, 15, 0); return 0; }
        if (sval > 55) { return alg_op(64, 6, 1, 0); }
        let zv = sl_zeta_float(sval);
        if (zv == 0) { alg_op(64, 1, 15, 0); return 0; }
        return alg_op(64, 6, zv, 0);
    }
    if (k == K_UNKNOWN) { return alg_op(64, 11, n, sl_approx_pass(na(n))); }
    if (alg_op(63, 18, n, 0) == 1) {
        let len = nden(n);
        let mark = ro_mark();
        let buf = ro_pnew(len + 1);
        let chg = 0;
        let i = 1;
        while (i <= len) {
            let orig = alg_op(8, 4, n, i);
            let cur = sl_approx_pass(orig);
            if (cur == 0) { ro_rel(mark); return 0; }
            if (cur != orig) { chg = 1; }
            ro_raw_set(buf, i - 1, cur, 1);
            i = i + 1;
        }
        if (chg == 0) { ro_rel(mark); return n; }
        alg_op(8, 1, k, 0);
        i = 0;
        while (i < len) {
            alg_op(8, 2, ro_pn_get(buf, i), 0);
            i = i + 1;
        }
        let out_c = alg_op(8, 3, 0, 0);
        ro_rel(mark);
        return out_c;
    }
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
    if (alg_op(63, 16, arg, 0) == 1) {
        let bt = alg_op(63, 13, ntxt(arg), 1);
        if (bt == "0") { return mknum(-1, 2); }
        if (alg_op(63, 13, bt, 2) == 1) {
            let ab = alg_op(63, 12, bt, 2);
            if (nt_mod(ab, "2") == "0") { return mknum(0, 1); }
        }
        return 0;
    }
    if (nk(arg) != K_NUM || nden(arg) != 1) { return 0; }
    let z = nnum(arg);
    if (z == 1) { return alg_op(5, 0, 0, 0); }
    if (z == 0) { return mknum(-1, 2); }
    if (z == -1) { return mknum(-1, 12); }
    if (z == -3) { return mknum(1, 120); }
    if (z == -5) { return mknum(-1, 252); }
    if (z == -7) { return mknum(1, 240); }
    if (z < 0 && z % 2 == 0) { return mknum(0, 1); }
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

# ---- Numeric Gamma & Polygamma (Lanczos / Bernoulli-Stirling in DSL) -----

fn sl_lanczos_pos(z) {
    let a = alg_op(63, 27, 2, 1);
    let j = 1;
    while (j <= 8) {
        a = a + alg_op(63, 27, 2, j + 1) / (z + j - 1);
        j = j + 1;
    }
    let t = z + ("6.5" + 0);
    let lnv = ("0.91893853320467274" + 0) + (z - ("0.5" + 0)) * alg_op(64, 8, 2, t) - t + alg_op(64, 8, 2, a);
    return alg_op(64, 8, 9, lnv);
}

fn sl_gamma_float(x) {
    if (alg_op(64, 8, 5, x) == 0) {
        alg_op(64, 1, 99, 0);
        return 0;
    }
    let half = "0.5" + 0;
    let lim = "171.6" + 0;
    if (x >= half) {
        if (x > lim) {
            alg_op(64, 1, 99, 0);
            return 0;
        }
        let v = sl_lanczos_pos(x);
        if (alg_op(64, 8, 5, v) == 0) {
            alg_op(64, 1, 99, 0);
            return 0;
        }
        return v;
    }
    if (x == alg_op(64, 8, 8, x)) {
        alg_op(64, 1, 12, 0);
        return 0;
    }
    if (x > 0) {
        let v_pos = sl_lanczos_pos(x + 1) / x;
        if (alg_op(64, 8, 5, v_pos) == 0) {
            alg_op(64, 1, 99, 0);
            return 0;
        }
        return v_pos;
    }
    let zm = x - 2 * alg_op(64, 8, 8, x / 2);
    let sp = alg_op(64, 8, 6, 180 * zm);
    if (sp == 0) {
        alg_op(64, 1, 12, 0);
        return 0;
    }
    if (1 - x > lim) {
        alg_op(64, 1, 99, 0);
        return 0;
    }
    let g1 = sl_lanczos_pos(1 - x);
    let res = ("3.1415926535897932" + 0) / (sp * g1);
    if (alg_op(64, 8, 5, res) == 0) {
        alg_op(64, 1, 99, 0);
        return 0;
    }
    return res;
}

fn sl_pow_f(base, exp) {
    let r = 1;
    let b = base;
    let e = exp;
    while (e > 0) {
        if (e % 2 == 1) {
            r = r * b;
            e = (e - 1) / 2;
        } else {
            e = e / 2;
        }
        if (e > 0) { b = b * b; }
    }
    return r;
}

fn sl_psi_asymp_float(z, n) {
    let inv = 1 / z;
    let half = "0.5" + 0;
    if (n == 0) {
        let inv2 = inv * inv;
        let p = 1;
        let s = 0;
        let k = 1;
        while (k <= 8) {
            p = p * inv2;
            s = s + alg_op(63, 27, 1, k) / (2 * k) * p;
            k = k + 1;
        }
        return alg_op(64, 8, 2, z) - half * inv - s;
    }
    let fact_nm1 = 1;
    let i = 2;
    while (i < n) {
        fact_nm1 = fact_nm1 * i;
        i = i + 1;
    }
    let fact_n = fact_nm1 * n;
    let pn = sl_pow_f(inv, n);
    let bracket = fact_nm1 * pn + half * fact_n * pn * inv;
    let inv2 = inv * inv;
    let pk = pn;
    let k = 1;
    while (k <= 8) {
        pk = pk * inv2;
        let ratio = 1;
        let j = 1;
        while (j < n) {
            ratio = ratio * (2 * k + j);
            j = j + 1;
        }
        bracket = bracket + alg_op(63, 27, 1, k) * ratio * pk;
        k = k + 1;
    }
    if (n % 2 == 1) { return bracket; }
    return 0 - bracket;
}

fn sl_psi_pos_float(x, n) {
    let target = n + 24;
    if (target < 24) { target = 24; }
    let m = 0;
    if (x < target) {
        m = 0 - alg_op(64, 8, 8, x - target);
    }
    if (m > 10000) {
        alg_op(64, 1, 99, 0);
        return 0;
    }
    let res = sl_psi_asymp_float(x + m, n);
    if (m > 0) {
        let fact = 1;
        let i = 2;
        while (i <= n) {
            fact = fact * i;
            i = i + 1;
        }
        let sum = 0;
        let j = 0;
        while (j < m) {
            let p = 1 / (x + j);
            sum = sum + fact * sl_pow_f(p, n + 1);
            j = j + 1;
        }
        if (n % 2 == 1) { res = res + sum; }
        else { res = res - sum; }
    }
    return res;
}

fn sl_psi_float(x, nv) {
    alg_op(63, 27, 3, 0);
    if (alg_op(64, 8, 5, x) == 0 || alg_op(64, 8, 5, nv) == 0) {
        alg_op(64, 1, 99, 0);
        return 0;
    }
    if (nv < 0 || nv != alg_op(64, 8, 8, nv)) {
        alg_op(64, 1, 16, 0);
        return 0;
    }
    if (nv > 170) {
        alg_op(64, 1, 17, 0);
        return 0;
    }
    if (x <= 0 && x == alg_op(64, 8, 8, x)) {
        alg_op(63, 27, 3, 1);
        return 0;
    }
    let res = 0;
    if (x < 0) {
        let u_frac = x - alg_op(64, 8, 8, x);
        if (u_frac <= 0 || u_frac >= 1) {
            alg_op(63, 27, 3, 1);
            return 0;
        }
        let pu = sl_psi_pos_float(u_frac, nv);
        let p1mx = sl_psi_pos_float(1 - x, nv);
        let p1mu = sl_psi_pos_float(1 - u_frac, nv);
        if (nv % 2 == 1) {
            res = pu - (p1mx - p1mu);
        } else {
            res = pu + (p1mx - p1mu);
        }
    } else {
        res = sl_psi_pos_float(x, nv);
    }
    if (alg_op(64, 8, 5, res) == 0) {
        alg_op(64, 1, 99, 0);
        return 0;
    }
    return res;
}

fn sl_spc_atan2(y, x) {
    let pi = "3.141592653589793" + 0;
    if (x > 0) { return alg_op(64, 8, 10, y / x) * pi / 180; }
    if (x < 0) {
        if (y >= 0) { return alg_op(64, 8, 10, y / x) * pi / 180 + pi; }
        return alg_op(64, 8, 10, y / x) * pi / 180 - pi;
    }
    if (y > 0) { return pi / 2; }
    if (y < 0) { return 0 - pi / 2; }
    return 0;
}

fn sl_gamma_complex(zr, zi) {
    if (alg_op(64, 8, 5, zr) == 0 || alg_op(64, 8, 5, zi) == 0) { return 0; }
    if (zi == 0 && zr <= 0 && zr == alg_op(64, 8, 8, zr)) {
        alg_op(63, 27, 6, 1);
        return 0;
    }
    let half = "0.5" + 0;
    let nshift = 0;
    if (zr < half) {
        nshift = alg_op(64, 8, 8, half - zr) + 1;
    }
    if (nshift > 10000) { return 0; }
    let xr = zr + nshift;
    let xi = zi;
    let ar = alg_op(63, 27, 2, 1);
    let ai = 0;
    let j = 1;
    while (j <= 8) {
        let br = xr + j - 1;
        let den = br * br + xi * xi;
        if (den == 0) { return 0; }
        let ck = alg_op(63, 27, 2, j + 1);
        ar = ar + ck * br / den;
        ai = ai - ck * xi / den;
        j = j + 1;
    }
    let tr = xr + ("6.5" + 0);
    let ti = xi;
    let dt = tr * tr + ti * ti;
    if (dt <= 0 || alg_op(64, 8, 5, dt) == 0) { return 0; }
    let lr = half * alg_op(64, 8, 2, dt);
    let li = sl_spc_atan2(ti, tr);
    let mr = xr - half;
    let pr = mr * lr - xi * li - tr;
    let pi = mr * li + xi * lr - ti;
    let da = ar * ar + ai * ai;
    if (da <= 0 || alg_op(64, 8, 5, da) == 0) { return 0; }
    pr = pr + half * alg_op(64, 8, 2, da) + ("0.91893853320467274" + 0);
    pi = pi + sl_spc_atan2(ai, ar);
    let em = alg_op(64, 8, 9, pr);
    let deg = pi * ("57.29577951308232" + 0);
    let gr = em * alg_op(64, 8, 7, deg);
    let gi = em * alg_op(64, 8, 6, deg);
    if (alg_op(64, 8, 5, gr) == 0 || alg_op(64, 8, 5, gi) == 0) { return 0; }
    if (nshift > 0) {
        let prd_r = 1;
        let prd_i = 0;
        j = 0;
        while (j < nshift) {
            let wr = zr + j;
            let nr = prd_r * wr - prd_i * zi;
            let ni = prd_r * zi + prd_i * wr;
            prd_r = nr;
            prd_i = ni;
            j = j + 1;
        }
        let pden = prd_r * prd_r + prd_i * prd_i;
        if (pden == 0) {
            if (prd_r == 0 && prd_i == 0) { alg_op(63, 27, 6, 1); }
            return 0;
        }
        let qgr = (gr * prd_r + gi * prd_i) / pden;
        let qgi = (gi * prd_r - gr * prd_i) / pden;
        gr = qgr;
        gi = qgi;
    }
    if (alg_op(64, 8, 5, gr) == 0 || alg_op(64, 8, 5, gi) == 0) { return 0; }
    alg_op(63, 27, 4, gr);
    alg_op(63, 27, 5, gi);
    return 1;
}

fn sl_fold_gamma_nodes(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_ADD) { return mkadd(sl_fold_gamma_nodes(na(n)), sl_fold_gamma_nodes(nb(n))); }
    if (k == K_MUL) { return mkmul(sl_fold_gamma_nodes(na(n)), sl_fold_gamma_nodes(nb(n))); }
    if (k == K_POW) { return mkpow(sl_fold_gamma_nodes(na(n)), nnum(n)); }
    if (k == K_POWE) { return mkpowexpr(sl_fold_gamma_nodes(na(n)), sl_fold_gamma_nodes(nb(n))); }
    if (k == K_CMP) { return alg_op(9, sl_fold_gamma_nodes(na(n)), sl_fold_gamma_nodes(nb(n)), nnum(n)); }
    if (k == K_UNKNOWN) {
        let ch = sl_fold_gamma_nodes(na(n));
        if (ntxt(n) == "gamma") {
            let g = alg_op(63, 28, ch, 0);
            if (g != 0) { return g; }
        }
        return alg_op(3, n, ch, 0);
    }
    if (k == K_PSI) {
        let ca_p = sl_fold_gamma_nodes(na(n));
        let cb_p = sl_fold_gamma_nodes(nb(n));
        let cp_v = sp_op(19, 14, ca_p, cb_p);
        if (cp_v != 0) { return cp_v; }
        return alg_op(68, ca_p, cb_p, 0);
    }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX) {
        return alg_op(1, k, sl_fold_gamma_nodes(na(n)), 0);
    }
    return n;
}

fn sl_psi_pos_cx(wr, wi, n, buf) {
    let target = n + 16;
    if (target < 16) { target = 16; }
    let m = 0;
    if (wr < target) {
        m = 0 - alg_op(64, 8, 8, wr - target);
    }
    if (m > 10000) { return 0; }
    let xr = wr + m;
    let xi = wi;
    let d = xr * xr + xi * xi;
    if (d <= 0 || alg_op(64, 8, 5, d) == 0) { return 0; }
    let ir = xr / d;
    let ii = (0 - xi) / d;
    let i2r = ir * ir - ii * ii;
    let i2i = 2 * ir * ii;
    let half = "0.5" + 0;
    let rr = 0;
    let ri = 0;
    if (n == 0) {
        rr = half * alg_op(64, 8, 2, d) - half * ir;
        ri = sl_spc_atan2(xi, xr) - half * ii;
        let pr = 1;
        let pi = 0;
        let k = 1;
        while (k <= 8) {
            let npr = pr * i2r - pi * i2i;
            let npi = pr * i2i + pi * i2r;
            pr = npr; pi = npi;
            let c2k = alg_op(63, 27, 1, k) / (2 * k);
            rr = rr - c2k * pr;
            ri = ri - c2k * pi;
            k = k + 1;
        }
    } else {
        let fact_nm1 = 1;
        let fi = 2;
        while (fi < n) { fact_nm1 = fact_nm1 * fi; fi = fi + 1; }
        let fact_n = fact_nm1 * n;
        let pnr = 1;
        let pni = 0;
        let ei = 0;
        while (ei < n) {
            let tnr = pnr * ir - pni * ii;
            let tni = pnr * ii + pni * ir;
            pnr = tnr; pni = tni;
            ei = ei + 1;
        }
        let pn1r = pnr * ir - pni * ii;
        let pn1i = pnr * ii + pni * ir;
        let br = fact_nm1 * pnr + half * fact_n * pn1r;
        let bi = fact_nm1 * pni + half * fact_n * pn1i;
        let pkr = pnr;
        let pki = pni;
        let k2 = 1;
        while (k2 <= 8) {
            let nkr = pkr * i2r - pki * i2i;
            let nki = pkr * i2i + pki * i2r;
            pkr = nkr; pki = nki;
            let ratio = 1;
            let j2 = 1;
            while (j2 < n) { ratio = ratio * (2 * k2 + j2); j2 = j2 + 1; }
            let cf = alg_op(63, 27, 1, k2) * ratio;
            br = br + cf * pkr;
            bi = bi + cf * pki;
            k2 = k2 + 1;
        }
        if (n % 2 == 1) { rr = br; ri = bi; }
        else { rr = 0 - br; ri = 0 - bi; }
    }
    if (m > 0) {
        let fact = 1;
        let i3 = 2;
        while (i3 <= n) { fact = fact * i3; i3 = i3 + 1; }
        let sr = 0;
        let si = 0;
        let j3 = 0;
        while (j3 < m) {
            let ur = wr + j3;
            let ud = ur * ur + wi * wi;
            if (ud == 0) { return 0; }
            let qr = ur / ud;
            let qi = (0 - wi) / ud;
            let pwr = 1;
            let pwi = 0;
            let e3 = 0;
            while (e3 <= n) {
                let twr = pwr * qr - pwi * qi;
                let twi = pwr * qi + pwi * qr;
                pwr = twr; pwi = twi;
                e3 = e3 + 1;
            }
            sr = sr + fact * pwr;
            si = si + fact * pwi;
            j3 = j3 + 1;
        }
        if (n % 2 == 1) { rr = rr + sr; ri = ri + si; }
        else { rr = rr - sr; ri = ri - si; }
    }
    if (alg_op(64, 8, 5, rr) == 0 || alg_op(64, 8, 5, ri) == 0) { return 0; }
    if (buf != 0) {
        ro_raw_set(buf, 0, rr, 1);
        ro_raw_set(buf, 1, ri, 1);
    }
    alg_op(63, 27, 4, rr);
    alg_op(63, 27, 5, ri);
    return 1;
}

fn sl_psi_complex(zr, zi, nv) {
    if (alg_op(64, 8, 5, zr) == 0 || alg_op(64, 8, 5, zi) == 0) { return 0; }
    if (nv < 0 || nv > 170 || nv != alg_op(64, 8, 8, nv)) { return 0; }
    if (zi == 0 && zr <= 0 && zr == alg_op(64, 8, 8, zr)) {
        alg_op(63, 27, 6, 1);
        return 0;
    }
    if (zr >= 0) {
        return sl_psi_pos_cx(zr, zi, nv, 0);
    }
    let u_r = zr - alg_op(64, 8, 8, zr);
    if (zi == 0 && (u_r <= 0 || u_r >= 1)) {
        alg_op(63, 27, 6, 1);
        return 0;
    }
    let mark = ro_mark();
    let buf = ro_pnew(3);
    if (sl_psi_pos_cx(u_r, zi, nv, buf) == 0) { ro_rel(mark); return 0; }
    let pur = ro_pn_get(buf, 0);
    let pui = ro_pn_get(buf, 1);
    if (sl_psi_pos_cx(1 - zr, 0 - zi, nv, buf) == 0) { ro_rel(mark); return 0; }
    let p1xr = ro_pn_get(buf, 0);
    let p1xi = ro_pn_get(buf, 1);
    if (sl_psi_pos_cx(1 - u_r, 0 - zi, nv, buf) == 0) { ro_rel(mark); return 0; }
    let p1ur = ro_pn_get(buf, 0);
    let p1ui = ro_pn_get(buf, 1);
    ro_rel(mark);
    let out_r = 0;
    let out_i = 0;
    if (nv % 2 == 1) {
        out_r = pur - (p1xr - p1ur);
        out_i = pui - (p1xi - p1ui);
    } else {
        out_r = pur + (p1xr - p1ur);
        out_i = pui + (p1xi - p1ui);
    }
    if (alg_op(64, 8, 5, out_r) == 0 || alg_op(64, 8, 5, out_i) == 0) { return 0; }
    alg_op(63, 27, 4, out_r);
    alg_op(63, 27, 5, out_i);
    return 1;
}

fn sl_specfunc_eval_float(nm, x) {
    if (alg_op(64, 8, 5, x) == 0) { alg_op(64, 1, 99, 0); return 0; }
    let half = "0.5" + 0;
    let tiny = "0.00001" + 0;
    let huge = 100000000;
    if (nm == "sinh") {
        if (sl_ap_abs(x) > 709) { alg_op(64, 1, 99, 0); return 0; }
        if (sl_ap_abs(x) < tiny) { return x + (x * x * x) / 6; }
        return half * (alg_op(64, 8, 9, x) - alg_op(64, 8, 9, 0 - x));
    }
    if (nm == "cosh") {
        if (sl_ap_abs(x) > 709) { alg_op(64, 1, 99, 0); return 0; }
        return half * (alg_op(64, 8, 9, x) + alg_op(64, 8, 9, 0 - x));
    }
    if (nm == "tanh") {
        if (x >= 22) { return 1; }
        if (x <= -22) { return -1; }
        if (sl_ap_abs(x) < tiny) { return x - (x * x * x) / 3; }
        let e2 = alg_op(64, 8, 9, 2 * x);
        return (e2 - 1) / (e2 + 1);
    }
    if (nm == "asinh") {
        let ax = sl_ap_abs(x);
        let v = 0;
        if (ax > huge) { v = alg_op(64, 8, 2, ax) + ("0.6931471805599453" + 0); }
        else {
            if (ax < tiny) { return x - (x * x * x) / 6; }
            v = alg_op(64, 8, 2, ax + alg_op(64, 8, 1, ax * ax + 1));
        }
        if (x < 0) { return 0 - v; }
        return v;
    }
    if (nm == "acosh") {
        if (x < 1) { alg_op(64, 1, 13, 0); return 0; }
        if (x > huge) { return alg_op(64, 8, 2, x) + ("0.6931471805599453" + 0); }
        return alg_op(64, 8, 2, x + alg_op(64, 8, 1, (x - 1) * (x + 1)));
    }
    if (nm == "atanh") {
        if (sl_ap_abs(x) >= 1) { alg_op(64, 1, 14, 0); return 0; }
        if (sl_ap_abs(x) < tiny) { return x + (x * x * x) / 3; }
        return half * alg_op(64, 8, 2, (1 + x) / (1 - x));
    }
    if (nm == "gamma") { return sl_gamma_float(x); }
    if (nm == "psi") { return sl_psi_float(x, 0); }
    if (nm == "zeta") {
        if (x <= 1) { alg_op(64, 1, 15, 0); return 0; }
        let zv = sl_zeta_float(x);
        if (zv == 0) { alg_op(64, 1, 15, 0); return 0; }
        return zv;
    }
    if (nm == "factorial") {
        if (x < 0 || x != alg_op(64, 8, 8, x)) { alg_op(64, 1, 11, 0); return 0; }
        return sl_gamma_float(x + 1);
    }
    if (nm == "floor") { return alg_op(64, 8, 8, x); }
    if (nm == "ceil") { return 0 - alg_op(64, 8, 8, 0 - x); }
    alg_op(64, 1, 19, nm);
    return 0;
}

# ---- Fraction ratio normalization (frac_ratio_norm in DSL) ---------------

fn sl_gcd_i(a, b) {
    let x = sl_ap_abs(a);
    let y = sl_ap_abs(b);
    while (y != 0) {
        let t = x % y;
        x = y;
        y = t;
    }
    if (x == 0) { return 1; }
    return x;
}

fn sl_frn_is_den(g) {
    let k = nk(g);
    if (k == K_POW && nnum(g) < 0) { return 1; }
    if (k == K_POWE && nk(nb(g)) == K_NUM && nnum(nb(g)) < 0) { return 1; }
    return 0;
}

fn sl_frn_has_den(f) {
    if (nk(f) == K_MUL) {
        if (sl_frn_has_den(na(f)) == 1) { return 1; }
        return sl_frn_has_den(nb(f));
    }
    return sl_frn_is_den(f);
}

fn sl_frn_find_add(f) {
    if (nk(f) == K_MUL) {
        let a = sl_frn_find_add(na(f));
        if (a == -1) { return -1; }
        let b = sl_frn_find_add(nb(f));
        if (b == -1) { return -1; }
        if (a > 0 && b > 0) { return -1; }
        if (a > 0) { return a; }
        return b;
    }
    if (sl_frn_is_den(f) == 1) { return 0; }
    if (nk(f) == K_ADD) { return f; }
    return 0;
}

fn sl_frn_num_rn(f, acc) {
    if (nk(f) == K_MUL) {
        let r1 = sl_frn_num_rn(na(f), acc);
        if (sl_ap_abs(r1) > 1000000000) { return 2000000000; }
        return sl_frn_num_rn(nb(f), r1);
    }
    if (sl_frn_is_den(f) == 0 && nk(f) == K_NUM) {
        let v = nnum(f);
        let av = sl_ap_abs(v);
        if (av > 0 && sl_ap_abs(acc) > alg_op(64, 8, 8, 1000000000 / av)) { return 2000000000; }
        return acc * v;
    }
    return acc;
}

fn sl_frn_num_rd(f, acc) {
    if (nk(f) == K_MUL) {
        let r1 = sl_frn_num_rd(na(f), acc);
        if (r1 > 1000000000) { return 2000000000; }
        return sl_frn_num_rd(nb(f), r1);
    }
    if (sl_frn_is_den(f) == 0 && nk(f) == K_NUM) {
        let d = nden(f);
        if (d > 0 && acc > alg_op(64, 8, 8, 1000000000 / d)) { return 2000000000; }
        return acc * d;
    }
    return acc;
}

fn sl_frn_term_cd(t) {
    let k = nk(t);
    if (k == K_NUM) { return nden(t); }
    if (k == K_MUL) {
        if (nk(na(t)) == K_NUM) { return nden(na(t)); }
        if (nk(nb(t)) == K_NUM) { return nden(nb(t)); }
    }
    return 1;
}

fn sl_frn_term_cn(t) {
    let k = nk(t);
    if (k == K_NUM) { return nnum(t); }
    if (k == K_MUL) {
        if (nk(na(t)) == K_NUM) { return nnum(na(t)); }
        if (nk(nb(t)) == K_NUM) { return nnum(nb(t)); }
    }
    return 1;
}

fn sl_frn_term_rest(t) {
    let k = nk(t);
    if (k == K_NUM) { return 0; }
    if (k == K_MUL) {
        if (nk(na(t)) == K_NUM) { return nb(t); }
        if (nk(nb(t)) == K_NUM) { return na(t); }
    }
    return t;
}

fn sl_frn_lcm_q(node, q) {
    if (q <= 0) { return 0; }
    if (nk(node) == K_ADD) {
        let q1 = sl_frn_lcm_q(na(node), q);
        if (q1 <= 0) { return 0; }
        return sl_frn_lcm_q(nb(node), q1);
    }
    let cd = sl_frn_term_cd(node);
    let lg = sl_gcd_i(cd, q);
    let step = cd / lg;
    if (step > alg_op(64, 8, 8, 1000000 / q)) { return 0; }
    return step * q;
}

fn sl_frn_chk_lim(node, lim) {
    if (nk(node) == K_ADD) {
        if (sl_frn_chk_lim(na(node), lim) == 0) { return 0; }
        return sl_frn_chk_lim(nb(node), lim);
    }
    if (sl_ap_abs(sl_frn_term_cn(node)) > lim) { return 0; }
    return 1;
}

fn sl_frn_scale_node(node, q) {
    if (nk(node) == K_ADD) {
        let sa = sl_frn_scale_node(na(node), q);
        if (sa == 0) { return 0; }
        let sb = sl_frn_scale_node(nb(node), q);
        if (sb == 0) { return 0; }
        return mkadd(sa, sb);
    }
    let cn = sl_frn_term_cn(node) * q;
    let cd = sl_frn_term_cd(node);
    let rest = sl_frn_term_rest(node);
    if (rest == 0) { return mknum(cn, cd); }
    if (cd == 1 && cn == 1) { return rest; }
    if (cd == 1 && cn == -1) { return mkneg(rest); }
    return mkmul(mknum(cn, cd), rest);
}

fn sl_frn_build_num(f, addf, scaled, skip_num, num) {
    if (nk(f) == K_MUL) {
        let n1 = sl_frn_build_num(na(f), addf, scaled, skip_num, num);
        return sl_frn_build_num(nb(f), addf, scaled, skip_num, n1);
    }
    if (sl_frn_is_den(f) == 1) { return num; }
    if (skip_num == 1 && nk(f) == K_NUM) { return num; }
    let h = f;
    if (f == addf) { h = scaled; }
    if (num == 0) { return h; }
    return mkmul(num, h);
}

fn sl_frn_build_den(f, den) {
    if (nk(f) == K_MUL) {
        let d1 = sl_frn_build_den(na(f), den);
        return sl_frn_build_den(nb(f), d1);
    }
    if (sl_frn_is_den(f) == 0) { return den; }
    let u = 0;
    if (nk(f) == K_POW) {
        u = mkpow(na(f), 0 - nnum(f));
    } else {
        u = mkpowexpr(na(f), mknum(0 - nnum(nb(f)), nden(nb(f))));
    }
    return mkmul(den, u);
}

fn sl_frn_apply(m) {
    if (m == 0 || nk(m) != K_MUL) { return m; }
    if (sl_frn_has_den(m) == 0) { return m; }
    let addf = sl_frn_find_add(m);
    if (addf <= 0) { return m; }
    let rn = sl_frn_num_rn(m, 1);
    let rd = sl_frn_num_rd(m, 1);
    if (sl_ap_abs(rn) > 1000000000 || rd > 1000000000) { return m; }
    if (rd > 1) {
        let cg = sl_gcd_i(rn, rd);
        if (cg > 1) { rn = rn / cg; rd = rd / cg; }
    }
    let q = sl_frn_lcm_q(addf, 1);
    if (q <= 1) { return m; }
    let lim = alg_op(64, 8, 8, 999999999999999 / q);
    if (sl_frn_chk_lim(addf, lim) == 0) { return m; }
    let scaled = sl_frn_scale_node(addf, q);
    if (scaled == 0) { return m; }
    let init_num = 0;
    let skip_num = 0;
    if (rd > 1) {
        skip_num = 1;
        if (rn != 1) { init_num = mknum(rn, 1); }
    }
    let num = sl_frn_build_num(m, addf, scaled, skip_num, init_num);
    if (num == 0) { return m; }
    let den = sl_frn_build_den(m, mknum(q, 1));
    if (rd > 1) { den = mkmul(den, mknum(rd, 1)); }
    if (den == 0) { return m; }
    return mkmul(num, mkpow(den, -1));
}

fn sl_frn_has_neg(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_POW && nnum(n) < 0) { return 1; }
    if (k == K_POWE) {
        if (nk(nb(n)) == K_NUM && nnum(nb(n)) < 0) { return 1; }
        if (sl_frn_has_neg(na(n)) == 1) { return 1; }
        return sl_frn_has_neg(nb(n));
    }
    if (k == K_ADD || k == K_MUL) {
        if (sl_frn_has_neg(na(n)) == 1) { return 1; }
        return sl_frn_has_neg(nb(n));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX || k == K_UNKNOWN) {
        return sl_frn_has_neg(na(n));
    }
    if (k == K_PSI) {
        if (sl_frn_has_neg(na(n)) == 1) { return 1; }
        return sl_frn_has_neg(nb(n));
    }
    return 0;
}

fn sl_frn_is_neg_term(x) {
    let cur = x;
    while (nk(cur) == K_MUL) { cur = na(cur); }
    let k = nk(cur);
    if ((k == K_NUM || k == K_FLOAT || k == K_BIGFLOAT) && nnum(cur) < 0) { return 1; }
    if (k == K_BIG && nt_cmp(ntxt(cur), "0") < 0) { return 1; }
    return 0;
}

fn sl_frn_lead_neg_add(u) {
    if (nk(u) != K_ADD) { return 0; }
    let lx = u;
    while (nk(lx) == K_ADD) { lx = na(lx); }
    return sl_frn_is_neg_term(lx);
}

fn sl_frn_neg_add(u) {
    if (nk(u) == K_ADD) {
        return mkadd(sl_frn_neg_add(na(u)), sl_frn_neg_add(nb(u)));
    }
    return mkneg(u);
}

fn sl_frn_add_weight(f) {
    let k = nk(f);
    if (k == K_MUL) { return sl_frn_add_weight(na(f)) + sl_frn_add_weight(nb(f)); }
    if (k == K_ADD) { return 1; }
    if (k == K_POW && nk(na(f)) == K_ADD) { return sl_ap_abs(nnum(f)); }
    return 0;
}

fn sl_frn_has_neg_add_fac(f) {
    let k = nk(f);
    if (k == K_MUL) {
        if (sl_frn_has_neg_add_fac(na(f)) == 1) { return 1; }
        return sl_frn_has_neg_add_fac(nb(f));
    }
    if (k == K_ADD) { return sl_frn_lead_neg_add(f); }
    if (k == K_POW && nk(na(f)) == K_ADD) { return sl_frn_lead_neg_add(na(f)); }
    return 0;
}

fn sl_frn_norm_add_facs(f) {
    let k = nk(f);
    if (k == K_MUL) {
        return mkmul(sl_frn_norm_add_facs(na(f)), sl_frn_norm_add_facs(nb(f)));
    }
    if (k == K_ADD && sl_frn_lead_neg_add(f) == 1) {
        return mkneg(sl_frn_neg_add(f));
    }
    if (k == K_POW && nk(na(f)) == K_ADD && sl_frn_lead_neg_add(na(f)) == 1) {
        let pos_u = sl_frn_neg_add(na(f));
        let e = nnum(f);
        let p = mkpow(pos_u, e);
        if (sl_ap_abs(e) % 2 != 0) { return mkneg(p); }
        return p;
    }
    return f;
}

fn sl_frn_walk(n) {
    if (n == 0 || sl_frn_has_neg(n) == 0) { return n; }
    let k = nk(n);
    if (k == K_ADD) { return mkadd(sl_frn_walk(na(n)), sl_frn_walk(nb(n))); }
    if (k == K_MUL) {
        let r = mkmul(sl_frn_walk(na(n)), sl_frn_walk(nb(n)));
        r = sl_frn_apply(r);
        if (nk(r) == K_MUL && sl_frn_has_den(r) == 1 && sl_frn_has_neg_add_fac(r) == 1) {
            let w0 = sl_frn_add_weight(r);
            let cand = sl_frn_norm_add_facs(r);
            if (cand != 0 && sl_frn_add_weight(cand) < w0) {
                r = cand;
            }
        }
        return r;
    }
    if (k == K_POW) { return mkpow(sl_frn_walk(na(n)), nnum(n)); }
    if (k == K_POWE) { return mkpowexpr(sl_frn_walk(na(n)), sl_frn_walk(nb(n))); }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX) {
        return alg_op(1, k, sl_frn_walk(na(n)), 0);
    }
    if (k == K_UNKNOWN) { return alg_op(3, n, sl_frn_walk(na(n)), 0); }
    if (k == K_PSI) { return alg_op(68, sl_frn_walk(na(n)), sl_frn_walk(nb(n)), 0); }
    return n;
}

# ---- Definite & numerical integral singularity guards (DSL) --------------

fn sl_df_end_sing(f, val, dir) {
    if (alg_op(70, 1, f, val) == 1) { return 0; }
    let eps = "0.00000001" + 0;
    if (alg_op(70, 1, f, val + dir * eps) == 0) { return 1; }
    let f1 = alg_op(70, 2, 0, 0);
    if (alg_op(70, 1, f, val + dir * 2 * eps) == 0) { return 1; }
    let f2 = alg_op(70, 2, 0, 0);
    if (sl_ap_abs(f1 - f2) < ("0.01" + 0) && sl_ap_abs(f1) < 1000000) { return 0; }
    return 1;
}

fn sl_df_pole_diverges(f, F, rv) {
    let lo_fin = alg_op(70, 4, 12, 0);
    let hi_fin = alg_op(70, 4, 13, 0);
    let lo = alg_op(70, 4, 10, 0);
    let hi = alg_op(70, 4, 11, 0);
    let eps = "0.000001" + 0;
    if (lo_fin == 1 && rv - eps <= lo) { eps = (rv - lo) / 4; }
    if (hi_fin == 1 && rv + eps >= hi) { eps = (hi - rv) / 4; }
    if (eps <= 0) { return 1; }
    if (alg_op(70, 1, F, rv - eps) == 0) { return 1; }
    let fl = alg_op(70, 2, 0, 0);
    if (alg_op(70, 1, F, rv + eps) == 0) { return 1; }
    let fr = alg_op(70, 2, 0, 0);
    let eps2 = eps / 100;
    if (alg_op(70, 1, F, rv - eps2) == 0) { return 1; }
    let fl2 = alg_op(70, 2, 0, 0);
    if (alg_op(70, 1, F, rv + eps2) == 0) { return 1; }
    let fr2 = alg_op(70, 2, 0, 0);
    let th = "0.01" + 0;
    if (sl_ap_abs(fl2 - fl) > th || sl_ap_abs(fr2 - fr) > th || sl_ap_abs(fl2 - fr2) > th) { return 1; }
    if (alg_op(70, 1, f, rv - eps2) == 0 || alg_op(70, 1, f, rv + eps2) == 0) { return 1; }
    return 0;
}

fn sl_df_scan_zero(dn, wlo, whi, npts) {
    let prev_ok = 0;
    let prev_v = 0;
    let prev_x = wlo;
    let prev2_ok = 0;
    let prev2_v = 0;
    let prev2_x = wlo;
    let i = 1;
    let span = whi - wlo;
    let eps = "0.000001" + 0;
    let gr = "0.6180339887498949" + 0;
    let tol = "1e-11" + 0;
    while (i <= npts) {
        let x = wlo + span * (i / (npts + 1));
        if (alg_op(70, 1, dn, x) == 0) { return 1; }
        let v = alg_op(70, 2, 0, 0);
        if (sl_ap_abs(v) <= eps) { return 1; }
        if (prev_ok == 1 && prev_v * v <= 0) { return 1; }
        if (prev2_ok == 1 && sl_ap_abs(prev_v) < sl_ap_abs(prev2_v) && sl_ap_abs(prev_v) < sl_ap_abs(v)) {
            let al = prev2_x;
            let br = x;
            let m1 = br - gr * (br - al);
            let m2 = al + gr * (br - al);
            let step = 0;
            while (step < 18 && sl_ap_abs(br - al) > tol) {
                if (alg_op(70, 1, dn, m1) == 0) { return 1; }
                let f1 = sl_ap_abs(alg_op(70, 2, 0, 0));
                if (alg_op(70, 1, dn, m2) == 0) { return 1; }
                let f2 = sl_ap_abs(alg_op(70, 2, 0, 0));
                if (f1 <= eps || f2 <= eps) { return 1; }
                if (f1 < f2) {
                    br = m2; m2 = m1; m1 = br - gr * (br - al);
                } else {
                    al = m1; m1 = m2; m2 = al + gr * (br - al);
                }
                step = step + 1;
            }
        }
        prev2_v = prev_v; prev2_x = prev_x; prev2_ok = prev_ok;
        prev_v = v; prev_x = x; prev_ok = 1;
        i = i + 1;
    }
    return 0;
}

fn sl_df_trig_poles(u, lo, hi, is_sin) {
    if (alg_op(70, 1, u, lo) == 0) { return 1; }
    let u0 = alg_op(70, 2, 0, 0);
    if (alg_op(70, 1, u, hi) == 0) { return 1; }
    let u1 = alg_op(70, 2, 0, 0);
    if (alg_op(70, 1, u, (lo + hi) / 2) == 0) { return 1; }
    let um = alg_op(70, 2, 0, 0);
    let umin = u0;
    let umax = u1;
    if (u1 < u0) { umin = u1; umax = u0; }
    let pi_v = "3.141592653589793" + 0;
    if (sl_ap_abs((u0 + u1) / 2 - um) < ("0.0000001" + 0) * (1 + sl_ap_abs(um))) {
        let eps = "0.0000000001" + 0;
        let half = "0.5" + 0;
        if (is_sin == 1) {
            let k1 = alg_op(64, 8, 8, umin / pi_v) + 1;
            if (k1 * pi_v < umax - eps) { return 1; }
        } else {
            let k1 = alg_op(64, 8, 8, umin / pi_v - half) + 1;
            if ((k1 + half) * pi_v < umax - eps) { return 1; }
        }
    }
    return 0;
}

fn sl_df_periodic_ok(lo, hi) {
    let nc = alg_op(70, 3, 3, 0);
    let ti = 1;
    while (ti <= nc) {
        if (sl_df_trig_poles(alg_op(70, 3, 3, ti), lo, hi, 0) == 1) { return 0; }
        ti = ti + 1;
    }
    let ns = alg_op(70, 3, 4, 0);
    ti = 1;
    while (ti <= ns) {
        if (sl_df_trig_poles(alg_op(70, 3, 4, ti), lo, hi, 1) == 1) { return 0; }
        ti = ti + 1;
    }
    let nt = alg_op(70, 3, 5, 0);
    ti = 1;
    while (ti <= nt) {
        let td = alg_op(70, 3, 5, ti);
        if (sl_df_scan_zero(td, lo, hi, 65) == 1) { return 0; }
        if (hi - lo > 12) {
            if (sl_df_scan_zero(td, lo, lo + 7, 65) == 1) { return 0; }
        }
        ti = ti + 1;
    }
    return 1;
}

fn sl_df_guard(f, lo, hi) {
    let span = hi - lo;
    let off = "0.37" + 0;
    let si = 1;
    while (si <= 32) {
        if (alg_op(70, 1, f, lo + span * ((si - off) / 32)) == 0) { return 0; }
        si = si + 1;
    }
    let nd = alg_op(70, 3, 1, 0);
    let di = 1;
    while (di <= nd) {
        if (sl_df_scan_zero(alg_op(70, 3, 1, di), lo, hi, 33) == 1) { return 0; }
        di = di + 1;
    }
    let nl = alg_op(70, 3, 2, 0);
    let li = 1;
    let ltol = "0.000000000001" + 0;
    while (li <= nl) {
        let ln_arg = alg_op(70, 3, 2, li);
        if (sl_df_scan_zero(ln_arg, lo, hi, 33) == 1) { return 0; }
        si = 1;
        while (si <= 32) {
            if (alg_op(70, 1, ln_arg, lo + span * ((si - off) / 32)) == 0) { return 0; }
            if (alg_op(70, 2, 0, 0) <= ltol) { return 0; }
            si = si + 1;
        }
        li = li + 1;
    }
    return 1;
}

fn sl_ig_eval_one(f, vname, mode, lo, hi, ta, tb) {
    alg_op(70, 4, 1, mode);
    alg_op(70, 4, 2, lo);
    alg_op(70, 4, 3, hi);
    alg_op(70, 4, 4, ta);
    alg_op(70, 4, 5, tb);
    let v = sl_ig_run(f, vname);
    if (alg_op(70, 4, 6, 0) == 1 && alg_op(64, 8, 5, v) == 1 && sl_ap_abs(v) <= 1000000000000) {
        return alg_op(70, 4, 8, v);
    }
    return alg_op(70, 4, 9, 0);
}

fn sl_approx_int_gk(f, gk_mode, vname) {
    let lo = alg_op(70, 4, 10, 0);
    let hi = alg_op(70, 4, 11, 0);
    alg_op(70, 4, 9, 0);
    if (gk_mode == 1) {
        let sp = "0.37" + 0;
        let vl = sl_ig_eval_one(f, vname, 2, 0, 1, 0, sp);
        if (alg_op(70, 4, 6, 0) == 0 || alg_op(64, 8, 5, vl) == 0 || sl_ap_abs(vl) > 1000000000000) {
            return alg_op(70, 4, 9, 0);
        }
        let vr = sl_ig_eval_one(f, vname, 1, 0, 1, sp, 0);
        if (alg_op(70, 4, 6, 0) == 0 || alg_op(64, 8, 5, vr) == 0 || sl_ap_abs(vr) > 1000000000000) {
            return alg_op(70, 4, 9, 0);
        }
        let s = vl + vr;
        if (alg_op(64, 8, 5, s) == 1 && sl_ap_abs(s) <= 1000000000000) {
            return alg_op(70, 4, 8, s);
        }
        return alg_op(70, 4, 9, 0);
    }
    if (gk_mode == 2) { return sl_ig_eval_one(f, vname, 1, 0, 1, lo, 0); }
    if (gk_mode == 3) { return sl_ig_eval_one(f, vname, 2, 0, 1, 0, hi); }
    if (lo == hi) {
        if (alg_op(70, 1, f, lo) == 1) { return alg_op(70, 4, 8, 0); }
        return alg_op(70, 4, 9, 0);
    }
    let asing = sl_df_end_sing(f, lo, 1);
    let bsing = sl_df_end_sing(f, hi, -1);
    if (asing == 1 && bsing == 1) {
        let vb = sl_ig_eval_one(f, vname, 6, 0, 1, lo, hi);
        if (alg_op(70, 4, 6, 0) == 1 && alg_op(64, 8, 5, vb) == 1 && sl_ap_abs(vb) <= 1000000000000) {
            return alg_op(70, 4, 8, vb);
        }
        return sl_ig_eval_one(f, vname, 0, lo, hi, 0, 0);
    }
    if (asing == 1) { return sl_ig_eval_one(f, vname, 4, 0, 1, lo, hi); }
    if (bsing == 1) { return sl_ig_eval_one(f, vname, 5, 0, 1, lo, hi); }
    alg_op(70, 4, 7, f);
    if (sl_df_guard(f, lo, hi) == 1) {
        return sl_ig_eval_one(f, vname, 0, lo, hi, 0, 0);
    }
    return alg_op(70, 4, 9, 0);
}

# ---- Risch rational Gauss solver & sparse multivariate polynomial ops -----

fn sl_rn_gauss(nrows, ncols, want_det) {
    if (want_det == 1) {
        let dim = nrows;
        risch_op(35, 4, 0, 0);
        let k = 0;
        while (k < dim) {
            let piv = k;
            while (piv < dim && risch_op(35, 1, piv * dim + k + 1, 0) == 0) { piv = piv + 1; }
            if (piv >= dim) { return risch_op(35, 4, 0, 3); }
            if (piv != k) {
                let c = k;
                while (c < dim) {
                    risch_op(35, 2, k * dim + c + 1, piv * dim + c + 1);
                    c = c + 1;
                }
                risch_op(35, 4, 0, 1);
            }
            let pidx = k * dim + k + 1;
            if (risch_op(35, 4, pidx, 2) == 0) { return 0; }
            let row = k + 1;
            while (row < dim) {
                let aidx = row * dim + k + 1;
                if (risch_op(35, 1, aidx, 0) == 1) {
                    if (risch_op(35, 5, aidx, pidx) == 0) { return 0; }
                    let col = k + 1;
                    while (col < dim) {
                        if (risch_op(35, 6, row * dim + col + 1, k * dim + col + 1) == 0) { return 0; }
                        col = col + 1;
                    }
                }
                row = row + 1;
            }
            k = k + 1;
        }
        return risch_op(35, 4, 0, 4);
    }
    let pr = 1;
    let c = 1;
    while (c <= ncols && pr <= nrows) {
        let piv = pr;
        while (piv <= nrows && risch_op(35, 1, (piv - 1) * ncols + c, 0) == 0) { piv = piv + 1; }
        if (piv <= nrows) {
            if (piv != pr) {
                let jj = c;
                while (jj <= ncols) {
                    risch_op(35, 2, (pr - 1) * ncols + jj, (piv - 1) * ncols + jj);
                    jj = jj + 1;
                }
                risch_op(35, 3, pr, piv);
            }
            risch_op(35, 5, (pr - 1) * ncols + c, 0);
            let jj = c;
            while (jj <= ncols) {
                if (risch_op(35, 7, (pr - 1) * ncols + jj, 0) == 0) { return 0; }
                jj = jj + 1;
            }
            if (risch_op(35, 8, pr, 0) == 0) { return 0; }
            let row = 1;
            while (row <= nrows) {
                let rc_idx = (row - 1) * ncols + c;
                if (row != pr && risch_op(35, 1, rc_idx, 0) == 1) {
                    risch_op(35, 5, rc_idx, 0);
                    jj = c;
                    while (jj <= ncols) {
                        if (risch_op(35, 6, (row - 1) * ncols + jj, (pr - 1) * ncols + jj) == 0) { return 0; }
                        jj = jj + 1;
                    }
                    if (risch_op(35, 8, row, pr) == 0) { return 0; }
                }
                row = row + 1;
            }
            pr = pr + 1;
        }
        c = c + 1;
    }
    let rk = pr;
    while (rk <= nrows) {
        if (risch_op(35, 8, rk, -1) == 1) { return 0; }
        rk = rk + 1;
    }
    risch_op(35, 9, ncols, 0);
    let rr = 1;
    while (rr < pr) {
        let pc = 1;
        while (pc <= ncols && risch_op(35, 1, (rr - 1) * ncols + pc, 0) == 0) { pc = pc + 1; }
        if (pc <= ncols) { risch_op(35, 10, pc, rr); }
        rr = rr + 1;
    }
    return 1;
}

fn sl_rmp_add(a, b, sb) {
    let sa = risch_op(36, 1, a, 0);
    let la = risch_op(36, 1, a, 1);
    let sbp = risch_op(36, 1, b, 0);
    let lb = risch_op(36, 1, b, 1);
    if (la == 0 && lb == 0) { return risch_op(36, 1, 0, 6); }
    let out_s = risch_op(36, 1, 0, 2);
    let ia = 0;
    let ib = 0;
    while (ia < la || ib < lb) {
        let ak = 0;
        let bk = 0;
        if (ia < la) { ak = risch_op(36, 2, sa + ia, 0); }
        if (ib < lb) { bk = risch_op(36, 2, sbp + ib, 0); }
        if (ia < la && (ib >= lb || ak < bk)) {
            risch_op(36, 4, sa + ia, 1);
            ia = ia + 1;
        } else {
            if (ib < lb && (ia >= la || bk < ak)) {
                risch_op(36, 4, sbp + ib, sb);
                ib = ib + 1;
            } else {
                let ib_arg = sbp + ib;
                if (sb < 0) { ib_arg = 0 - ib_arg; }
                if (risch_op(36, 5, sa + ia, ib_arg) == 0) { return 0; }
                ia = ia + 1;
                ib = ib + 1;
            }
        }
    }
    return risch_op(36, 3, out_s, 0);
}

fn sl_rmp_mul(a, b) {
    let la = risch_op(36, 1, a, 1);
    let lb = risch_op(36, 1, b, 1);
    if (la == 0 || lb == 0) { return risch_op(36, 1, 0, 6); }
    if (risch_op(36, 1, a, 5) == 1) { return b; }
    if (risch_op(36, 1, b, 5) == 1) { return a; }
    let sa = risch_op(36, 1, a, 0);
    let sb = risch_op(36, 1, b, 0);
    risch_op(36, 6, 0, 0);
    let ia = 0;
    while (ia < la) {
        let ib = 0;
        while (ib < lb) {
            if (risch_op(36, 7, sa + ia, sb + ib) == 0) { return 0; }
            ib = ib + 1;
        }
        ia = ia + 1;
    }
    let n = risch_op(36, 6, 1, 0);
    let i = 2;
    while (i <= n) {
        let j = i;
        while (j > 1 && risch_op(36, 8, j - 1, 0) > risch_op(36, 8, j, 0)) {
            risch_op(36, 8, j - 1, j);
            j = j - 1;
        }
        i = i + 1;
    }
    let out_s = risch_op(36, 1, 0, 2);
    i = 1;
    while (i <= n) {
        let cur_k = risch_op(36, 8, i, 0);
        risch_op(36, 9, i, 0);
        let j = i + 1;
        while (j <= n && risch_op(36, 8, j, 0) == cur_k) {
            if (risch_op(36, 9, j, 1) == 0) { return 0; }
            j = j + 1;
        }
        risch_op(36, 10, i, 0);
        i = j;
    }
    return risch_op(36, 3, out_s, 0);
}

fn sl_rmp_pow(a, e) {
    if (e == 0) { return risch_op(36, 1, 0, 7); }
    if (e == 1) { return a; }
    let res = risch_op(36, 1, 0, 7);
    let base = a;
    let p = e;
    while (p > 0) {
        if (p % 2 == 1) {
            res = sl_rmp_mul(res, base);
            if (res == 0 || risch_op(36, 1, 0, 4) == 0) { return 0; }
            p = (p - 1) / 2;
        } else {
            p = p / 2;
        }
        if (p > 0) {
            base = sl_rmp_mul(base, base);
            if (base == 0 || risch_op(36, 1, 0, 4) == 0) { return 0; }
        }
    }
    return res;
}

# ---- Solve AST predicates, linear isolation & Sylvester resultant --------

fn sl_sys_has_unknown(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_VAR) { return sys_nl_op(20, 1, n, 0); }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_PSI) {
        if (sl_sys_has_unknown(na(n)) == 1) { return 1; }
        return sl_sys_has_unknown(nb(n));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_UNKNOWN) {
        return sl_sys_has_unknown(na(n));
    }
    return 0;
}

fn sl_sys_eq_nonlin(n) {
    if (n == 0 || sl_sys_has_unknown(n) == 0) { return 0; }
    let k = nk(n);
    if (k == K_NUM || k == K_BIG || k == K_VAR) { return 0; }
    if (k == K_ADD) {
        if (sl_sys_eq_nonlin(na(n)) == 1) { return 1; }
        return sl_sys_eq_nonlin(nb(n));
    }
    if (k == K_MUL) {
        let ma = na(n);
        let mb = nb(n);
        if (sl_sys_has_unknown(ma) == 1 && sl_sys_has_unknown(mb) == 1) { return 1; }
        if (sl_sys_eq_nonlin(ma) == 1) { return 1; }
        return sl_sys_eq_nonlin(mb);
    }
    if (k == K_POW && nden(n) == 1) {
        if (nnum(n) == 0) { return 0; }
        if (nnum(n) == 1) { return sl_sys_eq_nonlin(na(n)); }
        return 1;
    }
    return 1;
}

fn sl_sys_lin_coef(n, j) {
    if (n == 0) { return mknum(0, 1); }
    if (sl_sys_has_unknown(n) == 0) {
        if (j == 0) { return n; }
        return mknum(0, 1);
    }
    let k = nk(n);
    if (k == K_VAR) {
        if (j == 0) { return mknum(0, 1); }
        let vn = sys_nl_op(20, 14, j, 0);
        if (isvar(n, vn)) { return mknum(1, 1); }
        return mknum(0, 1);
    }
    if (k == K_ADD) {
        return mkadd(sl_sys_lin_coef(na(n), j), sl_sys_lin_coef(nb(n), j));
    }
    if (k == K_MUL) {
        let ma = na(n);
        let mb = nb(n);
        if (sl_sys_has_unknown(ma) == 0) {
            return mkmul(ma, sl_sys_lin_coef(mb, j));
        }
        return mkmul(sl_sys_lin_coef(ma, j), mb);
    }
    if (k == K_POW && nnum(n) == 1 && nden(n) == 1) {
        return sl_sys_lin_coef(na(n), j);
    }
    return mknum(0, 1);
}

fn sl_gb_walk_fac(f) {
    let fk = nk(f);
    if (fk == K_MUL) {
        let r1 = sl_gb_walk_fac(na(f));
        if (r1 <= 0) { return r1; }
        return sl_gb_walk_fac(nb(f));
    }
    if (fk == K_NUM || fk == K_BIG) {
        gb_op(22, 5, 1);
        return gb_op(22, 3, f);
    }
    if (fk == K_VAR) {
        gb_op(22, 5, 1);
        return gb_op(22, 2, f);
    }
    if (fk == K_POW && nden(f) == 1) {
        let pb = na(f);
        let pe = nnum(f);
        if (pe == 0) { return 1; }
        let pbk = nk(pb);
        if (pbk == K_VAR) {
            if (pe < 0) { return -1; }
            gb_op(22, 5, pe);
            return gb_op(22, 2, pb);
        }
        if (pbk == K_BIG) {
            gb_op(22, 5, pe);
            return gb_op(22, 3, pb);
        }
    }
    return -1;
}

fn sl_gb_walk_sum(n) {
    if (nk(n) == K_ADD) {
        let r1 = sl_gb_walk_sum(na(n));
        if (r1 <= 0) { return r1; }
        return sl_gb_walk_sum(nb(n));
    }
    gb_op(22, 1, 0);
    let r = sl_gb_walk_fac(n);
    if (r <= 0) { return r; }
    return gb_op(22, 4, 0);
}

fn sl_det_big(mat, n) {
    let lprod = "1";
    let i = 1;
    while (i <= n) {
        let row = sys_nl_op(20, 9, mat, i);
        let L = "1";
        let j = 1;
        while (j <= n) {
            let e = sys_nl_op(20, 9, row, j);
            let dd = "1";
            if (nk(e) == K_NUM) { dd = alg_op(63, 8, nden(e), 0); }
            L = sys_nl_op(20, 21, L, dd);
            j = j + 1;
        }
        j = 1;
        while (j <= n) {
            let e2 = sys_nl_op(20, 9, row, j);
            let nm = "";
            let de = "1";
            if (nk(e2) == K_NUM) {
                nm = alg_op(63, 8, nnum(e2), 0);
                de = alg_op(63, 8, nden(e2), 0);
            } else {
                nm = ntxt(e2);
            }
            sys_nl_op(20, 17, nt_mul(nm, nt_div(L, de)), 0);
            j = j + 1;
        }
        lprod = nt_mul(lprod, L);
        i = i + 1;
    }
    let prev = "1";
    let sgn = 1;
    let k = 1;
    while (k < n) {
        let kk = (k - 1) * n + k;
        let piv = sys_nl_op(20, 18, kk, 0);
        if (nt_cmp(piv, "0") == 0) {
            let p = k + 1;
            let found = 0;
            while (p <= n && found == 0) {
                if (nt_cmp(sys_nl_op(20, 18, (p - 1) * n + k, 0), "0") != 0) { found = 1; }
                else { p = p + 1; }
            }
            if (found == 0) { return mknum(0, 1); }
            let jj = 1;
            while (jj <= n) {
                let a1 = (k - 1) * n + jj;
                let a2 = (p - 1) * n + jj;
                let tmp = sys_nl_op(20, 18, a1, 0);
                sys_nl_op(20, 19, a1, sys_nl_op(20, 18, a2, 0));
                sys_nl_op(20, 19, a2, tmp);
                jj = jj + 1;
            }
            sgn = 0 - sgn;
            piv = sys_nl_op(20, 18, kk, 0);
        }
        let r = k + 1;
        while (r <= n) {
            let rk = (r - 1) * n + k;
            let drk = sys_nl_op(20, 18, rk, 0);
            let c = k + 1;
            while (c <= n) {
                let rc = (r - 1) * n + c;
                let kc = (k - 1) * n + c;
                let num = nt_sub(nt_mul(sys_nl_op(20, 18, rc, 0), piv), nt_mul(drk, sys_nl_op(20, 18, kc, 0)));
                sys_nl_op(20, 19, rc, nt_div(num, prev));
                c = c + 1;
            }
            sys_nl_op(20, 19, rk, "0");
            r = r + 1;
        }
        prev = piv;
        k = k + 1;
    }
    let d = sys_nl_op(20, 18, (n - 1) * n + n, 0);
    if (sgn < 0) { d = nt_mul(d, "-1"); }
    return sys_nl_op(20, 20, d, lprod);
}

fn sl_mf_modp(a, p) {
    let r = a % p;
    if (r < 0) { r = r + p; }
    return r;
}

fn sl_mf_idiv(a, b) {
    return (a - (a % b)) / b;
}

fn sl_mf_inv_mod(a, p) {
    let t = 0;
    let nt = 1;
    let r = p;
    let nr = sl_mf_modp(a, p);
    while (nr != 0) {
        let q = sl_mf_idiv(r, nr);
        let tmp = t - q * nt;
        t = nt;
        nt = tmp;
        tmp = r - q * nr;
        r = nr;
        nr = tmp;
    }
    return sl_mf_modp(t, p);
}

fn sl_mf_u_trim(off, len) {
    let n = len;
    while (n > 0) {
        if (sys_nl_op(21, 1, off + n - 1, 0) != 0) { return n; }
        n = n - 1;
    }
    return 0;
}

fn sl_mf_u_mod_rem(a, alen, b, blen, p) {
    let na = sl_mf_u_trim(a, alen);
    let nb = sl_mf_u_trim(b, blen);
    let ro = sys_nl_op(21, 4, a, na);
    let i = 0;
    while (i < na) {
        sys_nl_op(21, 2, ro + i, sl_mf_modp(sys_nl_op(21, 1, ro + i, 0), p));
        i = i + 1;
    }
    sys_nl_op(21, 12, ro, na);
    if (nb == 0) {
        sys_nl_op(21, 19, 0, 0);
        return ro;
    }
    let invb = sl_mf_inv_mod(sys_nl_op(21, 1, b + nb - 1, 0), p);
    let dr = sl_mf_u_trim(ro, na) - 1;
    let guard = 0;
    while (dr >= nb - 1) {
        guard = guard + 1;
        if (guard > 200000) { sys_nl_op(21, 18, 0, 0); return 0; }
        let lead = sys_nl_op(21, 1, ro + dr, 0);
        let qq = sl_mf_modp(lead * invb, p);
        let sh = dr - (nb - 1);
        let j = 0;
        while (j < nb) {
            let idx = ro + sh + j;
            let nv = sl_mf_modp(sys_nl_op(21, 1, idx, 0) - qq * sys_nl_op(21, 1, b + j, 0), p);
            sys_nl_op(21, 2, idx, nv);
            j = j + 1;
        }
        dr = sl_mf_u_trim(ro, dr + 1) - 1;
    }
    sys_nl_op(21, 12, ro, sl_mf_u_trim(ro, na));
    return ro;
}

fn sl_mf_u_mod_div(a, alen, b, blen, p) {
    let na = sl_mf_u_trim(a, alen);
    let nb = sl_mf_u_trim(b, blen);
    let ro = sys_nl_op(21, 4, a, na);
    let i = 0;
    while (i < na) {
        sys_nl_op(21, 2, ro + i, sl_mf_modp(sys_nl_op(21, 1, ro + i, 0), p));
        i = i + 1;
    }
    let nq = na - nb + 1;
    if (nq < 0) { nq = 0; }
    let qo = sys_nl_op(21, 3, nq, 0);
    sys_nl_op(21, 13, qo, nq);
    sys_nl_op(21, 12, ro, na);
    if (nb == 0) { sys_nl_op(21, 19, 0, 0); return 0; }
    let invb = sl_mf_inv_mod(sys_nl_op(21, 1, b + nb - 1, 0), p);
    let dr = sl_mf_u_trim(ro, na) - 1;
    let guard = 0;
    while (dr >= nb - 1) {
        guard = guard + 1;
        if (guard > 200000) { sys_nl_op(21, 18, 0, 0); return 0; }
        let lead = sys_nl_op(21, 1, ro + dr, 0);
        let qq = sl_mf_modp(lead * invb, p);
        let sh = dr - (nb - 1);
        sys_nl_op(21, 2, qo + sh, qq);
        let j = 0;
        while (j < nb) {
            let idx = ro + sh + j;
            let nv = sl_mf_modp(sys_nl_op(21, 1, idx, 0) - qq * sys_nl_op(21, 1, b + j, 0), p);
            sys_nl_op(21, 2, idx, nv);
            j = j + 1;
        }
        dr = sl_mf_u_trim(ro, dr + 1) - 1;
    }
    sys_nl_op(21, 12, ro, sl_mf_u_trim(ro, na));
    return qo;
}

fn sl_mf_u_mod_mul(a, alen, b, blen, m, mlen, p) {
    let n = alen + blen - 1;
    if (n <= 0) { n = 0; }
    let base = sys_nl_op(21, 3, n, 0);
    let i = 0;
    while (i < alen) {
        let ai = sys_nl_op(21, 1, a + i, 0);
        if (ai != 0) {
            let j = 0;
            while (j < blen) {
                let idx = base + i + j;
                let nv = sl_mf_modp(sys_nl_op(21, 1, idx, 0) + ai * sys_nl_op(21, 1, b + j, 0), p);
                sys_nl_op(21, 2, idx, nv);
                j = j + 1;
            }
        }
        i = i + 1;
    }
    return sl_mf_u_mod_rem(base, n, m, mlen, p);
}

fn sl_mf_u_mod_pow(a, alen, e, m, mlen, p) {
    let bo = sys_nl_op(21, 4, a, alen);
    let bl = alen;
    let ro = sys_nl_op(21, 3, 1, 0);
    sys_nl_op(21, 2, ro, 1);
    let rl = 1;
    let ee = e;
    while (ee > 0) {
        if (ee % 2 == 1) {
            sl_mf_u_mod_mul(ro, rl, bo, bl, m, mlen, p);
            ro = sys_nl_op(21, 24, 1, 0);
            rl = sys_nl_op(21, 24, 2, 0);
        }
        ee = sl_mf_idiv(ee, 2);
        if (ee > 0) {
            sl_mf_u_mod_mul(bo, bl, bo, bl, m, mlen, p);
            bo = sys_nl_op(21, 24, 1, 0);
            bl = sys_nl_op(21, 24, 2, 0);
        }
    }
    return sys_nl_op(21, 4, ro, rl);
}

fn sl_mf_u_mod_gcd(a, alen, b, blen, p) {
    let ao = sys_nl_op(21, 4, a, alen);
    let ii = 0;
    while (ii < alen) {
        sys_nl_op(21, 2, ao + ii, sl_mf_modp(sys_nl_op(21, 1, ao + ii, 0), p));
        ii = ii + 1;
    }
    let al = sl_mf_u_trim(ao, alen);
    let bo = sys_nl_op(21, 4, b, blen);
    ii = 0;
    while (ii < blen) {
        sys_nl_op(21, 2, bo + ii, sl_mf_modp(sys_nl_op(21, 1, bo + ii, 0), p));
        ii = ii + 1;
    }
    let bl = sl_mf_u_trim(bo, blen);
    let guard = 0;
    while (bl != 0) {
        guard = guard + 1;
        if (guard > 200000) { sys_nl_op(21, 18, 0, 0); return 0; }
        sl_mf_u_mod_rem(ao, al, bo, bl, p);
        ao = bo;
        al = bl;
        bo = sys_nl_op(21, 24, 1, 0);
        bl = sys_nl_op(21, 24, 2, 0);
    }
    if (al > 0) {
        let inv = sl_mf_inv_mod(sys_nl_op(21, 1, ao + al - 1, 0), p);
        let i = 0;
        while (i < al) {
            sys_nl_op(21, 2, ao + i, sl_mf_modp(sys_nl_op(21, 1, ao + i, 0) * inv, p));
            i = i + 1;
        }
    }
    return sys_nl_op(21, 4, ao, al);
}

fn sl_mf_u_mod_inv(a, alen, b, blen, p) {
    let r0 = sys_nl_op(21, 4, b, blen);
    let r0l = blen;
    let t0 = sys_nl_op(21, 3, 0, 0);
    let t0l = 0;
    sl_mf_u_mod_rem(a, alen, b, blen, p);
    let r1 = sys_nl_op(21, 24, 1, 0);
    let r1l = sys_nl_op(21, 24, 2, 0);
    let t1 = sys_nl_op(21, 3, 1, 0);
    sys_nl_op(21, 2, t1, 1);
    let t1l = 1;
    let guard = 0;
    while (r1l != 0) {
        guard = guard + 1;
        if (guard > 200000) { sys_nl_op(21, 18, 0, 0); return 0; }
        sl_mf_u_mod_div(r0, r0l, r1, r1l, p);
        let q = sys_nl_op(21, 24, 3, 0);
        let ql = sys_nl_op(21, 24, 4, 0);
        let r2 = sys_nl_op(21, 24, 1, 0);
        let r2l = sys_nl_op(21, 24, 2, 0);
        let qtl = 0;
        if (ql > 0 && t1l > 0) { qtl = ql + t1l - 1; }
        let t2l = t0l;
        if (qtl > t2l) { t2l = qtl; }
        let t2 = sys_nl_op(21, 3, t2l, 0);
        let i = 0;
        while (i < t0l) {
            sys_nl_op(21, 2, t2 + i, sl_mf_modp(sys_nl_op(21, 1, t0 + i, 0), p));
            i = i + 1;
        }
        i = 0;
        while (i < ql) {
            let qi = sys_nl_op(21, 1, q + i, 0);
            if (qi != 0) {
                let j = 0;
                while (j < t1l) {
                    let idx = t2 + i + j;
                    let nv = sl_mf_modp(sys_nl_op(21, 1, idx, 0) - qi * sys_nl_op(21, 1, t1 + j, 0), p);
                    sys_nl_op(21, 2, idx, nv);
                    j = j + 1;
                }
            }
            i = i + 1;
        }
        t2l = sl_mf_u_trim(t2, t2l);
        r0 = r1; r0l = r1l;
        r1 = r2; r1l = r2l;
        t0 = t1; t0l = t1l;
        t1 = t2; t1l = t2l;
    }
    let inv = sl_mf_inv_mod(sys_nl_op(21, 1, r0, 0), p);
    let i2 = 0;
    while (i2 < t0l) {
        sys_nl_op(21, 2, t0 + i2, sl_mf_modp(sys_nl_op(21, 1, t0 + i2, 0) * inv, p));
        i2 = i2 + 1;
    }
    sys_nl_op(21, 23, t0, sl_mf_u_trim(t0, t0l));
    return t0;
}

fn sl_mf_berlekamp_basis(f, flen, p) {
    let n = sl_mf_u_trim(f, flen) - 1;
    sys_nl_op(21, 7, 0, 0);
    if (n <= 0) { return 0; }
    let xtmp = sys_nl_op(21, 3, 2, 0);
    sys_nl_op(21, 2, xtmp, 0);
    sys_nl_op(21, 2, xtmp + 1, 1);
    sl_mf_u_mod_pow(xtmp, 2, p, f, flen, p);
    let xpoff = sys_nl_op(21, 24, 5, 0);
    let xplen = sys_nl_op(21, 24, 6, 0);
    sys_nl_op(21, 6, 0, n * n);
    let cur = sys_nl_op(21, 3, 1, 0);
    sys_nl_op(21, 2, cur, 1);
    let curlen = 1;
    let j = 0;
    while (j < n) {
        let i = 0;
        while (i < n) {
            let v = 0;
            if (i < curlen) { v = sys_nl_op(21, 1, cur + i, 0); }
            if (i == j) { v = v - 1; }
            sys_nl_op(21, 6, i * n + j + 1, sl_mf_modp(v, p));
            i = i + 1;
        }
        sl_mf_u_mod_mul(cur, curlen, xpoff, xplen, f, flen, p);
        cur = sys_nl_op(21, 24, 1, 0);
        curlen = sys_nl_op(21, 24, 2, 0);
        j = j + 1;
    }
    let rank = 0;
    let col = 0;
    while (col < n) {
        let prow = -1;
        let rr = rank;
        while (rr < n && prow < 0) {
            if (sys_nl_op(21, 5, rr * n + col + 1, 0) != 0) { prow = rr; }
            else { rr = rr + 1; }
        }
        if (prow >= 0) {
            if (prow != rank) {
                let c = 0;
                while (c < n) {
                    let i1 = rank * n + c + 1;
                    let i2 = prow * n + c + 1;
                    let tmp = sys_nl_op(21, 5, i1, 0);
                    sys_nl_op(21, 6, i1, sys_nl_op(21, 5, i2, 0));
                    sys_nl_op(21, 6, i2, tmp);
                    c = c + 1;
                }
            }
            let inv = sl_mf_inv_mod(sys_nl_op(21, 5, rank * n + col + 1, 0), p);
            let c2 = 0;
            while (c2 < n) {
                let ir = rank * n + c2 + 1;
                sys_nl_op(21, 6, ir, sl_mf_modp(sys_nl_op(21, 5, ir, 0) * inv, p));
                c2 = c2 + 1;
            }
            let r2 = 0;
            while (r2 < n) {
                if (r2 != rank) {
                    let fac = sys_nl_op(21, 5, r2 * n + col + 1, 0);
                    if (fac != 0) {
                        c2 = 0;
                        while (c2 < n) {
                            let ir2 = r2 * n + c2 + 1;
                            let irk = rank * n + c2 + 1;
                            sys_nl_op(21, 6, ir2, sl_mf_modp(sys_nl_op(21, 5, ir2, 0) - fac * sys_nl_op(21, 5, irk, 0), p));
                            c2 = c2 + 1;
                        }
                    }
                }
                r2 = r2 + 1;
            }
            sys_nl_op(21, 8, col, 0);
            rank = rank + 1;
        }
        col = col + 1;
    }
    sys_nl_op(21, 10, n - rank, 0);
    col = 0;
    while (col < n) {
        let ispiv = 0;
        let q = 1;
        while (q <= rank && ispiv == 0) {
            if (sys_nl_op(21, 9, q, 0) == col) { ispiv = 1; }
            else { q = q + 1; }
        }
        if (ispiv == 0) {
            let vo = sys_nl_op(21, 3, n, 0);
            sys_nl_op(21, 2, vo + col, 1);
            let r3 = 0;
            while (r3 < rank) {
                let pcol = sys_nl_op(21, 9, r3 + 1, 0);
                sys_nl_op(21, 2, vo + pcol, sl_mf_modp(0 - sys_nl_op(21, 5, r3 * n + col + 1, 0), p));
                r3 = r3 + 1;
            }
            sys_nl_op(21, 11, vo, n);
        }
        col = col + 1;
    }
    return n - rank;
}

fn sl_mf_berlekamp_split(f, flen, p) {
    let n = sl_mf_u_trim(f, flen) - 1;
    sys_nl_op(21, 21, 0, 0);
    sys_nl_op(21, 22, 0, 0);
    let br = sys_nl_op(21, 14, 4, 0);
    let attempt = 1;
    while (attempt <= 40) {
        let seed = attempt * 7919 + 17;
        let ao = sys_nl_op(21, 3, n, 0);
        let k = 1;
        while (k <= br) {
            seed = (seed * 1103515245 + 12345) % 1000003;
            let c = seed % p;
            if (attempt == 1 && k == 1) { c = 1; }
            if (c != 0) {
                let boff = sys_nl_op(21, 20, k, 0);
                let i = 0;
                while (i < n) {
                    sys_nl_op(21, 2, ao + i, sl_mf_modp(sys_nl_op(21, 1, ao + i, 0) + c * sys_nl_op(21, 1, boff + i, 0), p));
                    i = i + 1;
                }
            }
            k = k + 1;
        }
        let s = 0;
        while (s < p) {
            let aso = sys_nl_op(21, 3, n, 0);
            let i2 = 0;
            while (i2 < n) {
                sys_nl_op(21, 2, aso + i2, sys_nl_op(21, 1, ao + i2, 0));
                i2 = i2 + 1;
            }
            sys_nl_op(21, 2, aso, sl_mf_modp(sys_nl_op(21, 1, aso, 0) - s, p));
            sl_mf_u_mod_gcd(f, flen, aso, n, p);
            let go = sys_nl_op(21, 24, 5, 0);
            let gl = sys_nl_op(21, 24, 6, 0);
            if (gl > 1 && gl < n + 1) {
                sys_nl_op(21, 21, go, gl);
                sl_mf_u_mod_div(f, flen, go, gl, p);
                sys_nl_op(21, 22, sys_nl_op(21, 24, 3, 0), sys_nl_op(21, 24, 4, 0));
                return 1;
            }
            s = s + 1;
        }
        attempt = attempt + 1;
    }
    return 0;
}

fn sl_mf_tdeg(idx, b, nv) {
    let c = idx;
    let s = 0;
    let i = 0;
    while (i < nv) {
        s = s + (c % b);
        c = sl_mf_idiv(c, b);
        i = i + 1;
    }
    return s;
}

fn sl_mf_find_lead(off, len, b, nv) {
    let lead = -1;
    let best = -1;
    let i = 0;
    while (i < len) {
        if (sys_nl_op(21, 1, off + i, 0) != 0) {
            let td = sl_mf_tdeg(i, b, nv);
            if (td > best) {
                best = td;
                lead = i;
            } else {
                if (td == best && (lead < 0 || i < lead)) { lead = i; }
            }
        }
        i = i + 1;
    }
    sys_nl_op(21, 15, lead, 0);
    return lead;
}

fn sl_mf_dense_norm(off, len) {
    let i = 0;
    let g = 0;
    while (i < len) {
        let c = sys_nl_op(21, 1, off + i, 0);
        if (c < 0) { c = 0 - c; }
        while (c != 0) {
            let t = g % c;
            g = c;
            c = t;
        }
        i = i + 1;
    }
    if (g == 0) {
        sys_nl_op(21, 16, 0, 0);
    } else {
        let b = sys_nl_op(21, 14, 2, 0);
        let nv = sys_nl_op(21, 14, 3, 0);
        let lead = sl_mf_find_lead(off, len, b, nv);
        if (sys_nl_op(21, 1, off + lead, 0) < 0) { g = 0 - g; }
        sys_nl_op(21, 16, g, 0);
        i = 0;
        while (i < len) {
            sys_nl_op(21, 2, off + i, sys_nl_op(21, 1, off + i, 0) / g);
            i = i + 1;
        }
    }
    return 1;
}

fn sl_mf_mv_div(aoff, goff) {
    let size = sys_nl_op(21, 14, 1, 0);
    let pbase = sys_nl_op(21, 14, 2, 0);
    let nv = sys_nl_op(21, 14, 3, 0);
    let R = sys_nl_op(21, 3, size, 0);
    let Qp = sys_nl_op(21, 3, size, 0);
    let i = 0;
    while (i < size) {
        sys_nl_op(21, 2, R + i, sys_nl_op(21, 1, aoff + i, 0));
        i = i + 1;
    }
    let glead = sl_mf_find_lead(goff, size, pbase, nv);
    let gv = sys_nl_op(21, 1, goff + glead, 0);
    let mdivok = 0;
    let running = 1;
    let guard = 0;
    while (running == 1) {
        guard = guard + 1;
        if (guard > 200000) { sys_nl_op(21, 18, 0, 0); return 0; }
        let ridx = sl_mf_find_lead(R, size, pbase, nv);
        if (ridx < 0) {
            running = 0;
            mdivok = 1;
        } else {
            let ok = 1;
            let rd = ridx;
            let gd = glead;
            let shift = 0;
            let p = 1;
            let k = 0;
            while (k < nv && ok == 1) {
                let rdig = rd % pbase;
                let gdig = gd % pbase;
                if (rdig < gdig) {
                    ok = 0;
                } else {
                    shift = shift + (rdig - gdig) * p;
                    p = p * pbase;
                    rd = sl_mf_idiv(rd, pbase);
                    gd = sl_mf_idiv(gd, pbase);
                    k = k + 1;
                }
            }
            if (ok == 0) {
                running = 0;
                mdivok = 0;
            } else {
                let rc = sys_nl_op(21, 1, R + ridx, 0);
                if (rc % gv != 0) {
                    running = 0;
                    mdivok = 0;
                } else {
                    let qc = rc / gv;
                    sys_nl_op(21, 2, Qp + shift, sys_nl_op(21, 1, Qp + shift, 0) + qc);
                    let t = 0;
                    while (t < size && running == 1) {
                        let gt = sys_nl_op(21, 1, goff + t, 0);
                        if (gt != 0) {
                            let dst = t + shift;
                            if (dst >= size) {
                                mdivok = 0;
                                running = 0;
                            } else {
                                let td = t;
                                let sd = shift;
                                let k2 = 0;
                                let carry_ok = 1;
                                while (k2 < nv && carry_ok == 1) {
                                    if ((td % pbase) + (sd % pbase) >= pbase) {
                                        carry_ok = 0;
                                    } else {
                                        td = sl_mf_idiv(td, pbase);
                                        sd = sl_mf_idiv(sd, pbase);
                                        k2 = k2 + 1;
                                    }
                                }
                                if (carry_ok == 0) {
                                    mdivok = 0;
                                    running = 0;
                                } else {
                                    sys_nl_op(21, 2, R + dst, sys_nl_op(21, 1, R + dst, 0) - qc * gt);
                                }
                            }
                        }
                        t = t + 1;
                    }
                }
            }
        }
    }
    sys_nl_op(21, 17, mdivok, Qp);
    return mdivok;
}

fn sl_mf_dispatch(sub, a, b) {
    let a3 = sys_nl_op(21, 14, 5, 0);
    let a4 = sys_nl_op(21, 14, 6, 0);
    let a5 = sys_nl_op(21, 14, 7, 0);
    let a6 = sys_nl_op(21, 14, 8, 0);
    let a7 = sys_nl_op(21, 14, 9, 0);
    if (sub == 1) { return sl_mf_u_mod_rem(a, b, a3, a4, a5); }
    if (sub == 2) { return sl_mf_u_mod_div(a, b, a3, a4, a5); }
    if (sub == 3) { return sl_mf_u_mod_mul(a, b, a3, a4, a5, a6, a7); }
    if (sub == 4) { return sl_mf_u_mod_pow(a, b, a3, a4, a5, a6); }
    if (sub == 5) { return sl_mf_u_mod_gcd(a, b, a3, a4, a5); }
    if (sub == 6) { return sl_mf_u_mod_inv(a, b, a3, a4, a5); }
    if (sub == 7) { return sl_mf_berlekamp_basis(a, b, a3); }
    if (sub == 8) { return sl_mf_berlekamp_split(a, b, a3); }
    if (sub == 9) { return sl_mf_find_lead(a, b, a3, a4); }
    if (sub == 10) { return sl_mf_dense_norm(a, b); }
    if (sub == 11) { return sl_mf_mv_div(a, b); }
    return 0;
}

fn sl_sys_has_neg_pow(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_POW) {
        if (nnum(n) < 0) { return 1; }
        return sl_sys_has_neg_pow(na(n));
    }
    if (k == K_POWE) { return 1; }
    if (k == K_ADD || k == K_MUL) {
        if (sl_sys_has_neg_pow(na(n)) == 1) { return 1; }
        return sl_sys_has_neg_pow(nb(n));
    }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX) {
        return sl_sys_has_neg_pow(na(n));
    }
    return 0;
}

fn sl_solve_needs_expand(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_MUL) {
        let a = na(n);
        let b = nb(n);
        if (nk(a) == K_ADD || nk(b) == K_ADD) { return 1; }
        if (sl_solve_needs_expand(a) == 1) { return 1; }
        return sl_solve_needs_expand(b);
    }
    if (k == K_POW) {
        let a = na(n);
        if (sl_ap_abs(nnum(n)) >= 2 && (nk(a) == K_ADD || nk(a) == K_MUL)) { return 1; }
        return sl_solve_needs_expand(a);
    }
    if (k == K_ADD || k == K_POWE) {
        if (sl_solve_needs_expand(na(n)) == 1) { return 1; }
        return sl_solve_needs_expand(nb(n));
    }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX) {
        return sl_solve_needs_expand(na(n));
    }
    return 0;
}

fn sl_sys_is_poly_mode(n, allow_f) {
    if (n == 0) { return 1; }
    let k = nk(n);
    if (k == K_NUM || k == K_BIG || k == K_VAR || (allow_f == 1 && k == K_FLOAT)) { return 1; }
    if (k == K_ADD || k == K_MUL) {
        if (sl_sys_is_poly_mode(na(n), allow_f) == 0) { return 0; }
        return sl_sys_is_poly_mode(nb(n), allow_f);
    }
    if (k == K_POW && nden(n) == 1 && nnum(n) >= 0) {
        return sl_sys_is_poly_mode(na(n), allow_f);
    }
    return 0;
}

fn sl_sys_has_top_high_pow(eq, vn) {
    if (eq == 0) { return 0; }
    let k = nk(eq);
    if (k == K_ADD) {
        if (sl_sys_has_top_high_pow(na(eq), vn) == 1) { return 1; }
        return sl_sys_has_top_high_pow(nb(eq), vn);
    }
    if (k == K_POW && nden(eq) == 1 && nnum(eq) >= 2 && isvar(na(eq), vn) == 1) {
        return 1;
    }
    if (k == K_MUL) {
        let ma = na(eq);
        let mb = nb(eq);
        if (nk(ma) == K_NUM && nk(mb) == K_POW && nden(mb) == 1 && nnum(mb) >= 2 && isvar(na(mb), vn) == 1) {
            return 1;
        }
    }
    return 0;
}

fn sl_sys_is_poly_or_surd_sum(e) {
    if (e == 0) { return 0; }
    let cur = e;
    while (cur != 0) {
        let t = cur;
        if (nk(cur) == K_ADD) {
            t = nb(cur);
            cur = na(cur);
            if (nk(t) == K_ADD) { return 0; }
        } else {
            cur = 0;
        }
        if (sl_sys_is_poly_mode(t, 0) == 0) {
            let sq = 0;
            if (nk(t) == K_SQRT) { sq = t; }
            else {
                if (nk(t) == K_MUL) {
                    if (nk(na(t)) == K_NUM && nk(nb(t)) == K_SQRT) { sq = nb(t); }
                    else {
                        if (nk(nb(t)) == K_NUM && nk(na(t)) == K_SQRT) { sq = na(t); }
                    }
                }
            }
            if (sq == 0) { return 0; }
            let rad = na(sq);
            if (nk(rad) != K_ADD || sl_sys_is_poly_mode(rad, 0) == 0) { return 0; }
            if (nk(na(rad)) == K_ADD || nk(nb(rad)) == K_ADD || (nk(na(rad)) != K_NUM && nk(nb(rad)) != K_NUM)) {
                return 0;
            }
        }
    }
    return 1;
}

fn sl_sys_iso(e, vname) {
    if (e == 0) { return 0; }
    let vn = sys_nl_op(20, 2, vname, 0);
    let r = e;
    if (sl_sys_has_top_high_pow(r, vn) == 1) { return 0; }
    let ok = sys_nl_op(20, 3, r, vn);
    if (ok != 1 && sl_solve_needs_expand(r) == 1) {
        let ex = sys_nl_op(20, 8, r, 0);
        if (ex != 0) { r = ex; }
        ok = sys_nl_op(20, 3, r, vn);
    }
    if (ok != 1) { return 0; }
    let a = sys_nl_op(20, 4, 0, 0);
    let b = sys_nl_op(20, 4, 1, 0);
    if (a == 0 || iszero(a) == 1 || sl_sys_has_unknown(a) == 1) { return 0; }
    if (b == 0) { b = mknum(0, 1); }
    let prod = mkmul(mkneg(b), mkpow(a, -1));
    if (prod == 0) { return 0; }
    return sys_nl_op(20, 5, prod, 0);
}

fn sl_sys_iso_tier(eq, vname, var_list) {
    if (eq == 0) { return 0; }
    let vn = sys_nl_op(20, 2, vname, 0);
    let r = eq;
    if (sl_sys_has_top_high_pow(r, vn) == 1) { return 0; }
    let ok = sys_nl_op(20, 3, r, vn);
    if (ok != 1 && sl_solve_needs_expand(r) == 1) {
        let ex = sys_nl_op(20, 8, r, 0);
        if (ex != 0) { r = ex; }
        ok = sys_nl_op(20, 3, r, vn);
    }
    if (ok != 1) { return 0; }
    let a = sys_nl_op(20, 4, 0, 0);
    let b = sys_nl_op(20, 4, 1, 0);
    if (a == 0 || iszero(a) == 1 || sl_sys_has_unknown(a) == 1) { return 0; }
    if (nk(a) != K_NUM && sys_nl_op(20, 7, a, 0) == 1) { return 0; }
    if (var_list != 0 && nk(var_list) == K_LIST) {
        let vk = 1;
        let vcnt = nden(var_list);
        while (vk <= vcnt) {
            let vnode = alg_op(8, 4, var_list, vk);
            if (sys_nl_op(20, 13, a, vnode) == 0) { return 0; }
            vk = vk + 1;
        }
    }
    if (b == 0) { b = mknum(0, 1); }
    let iso = 0;
    if (nk(a) == K_NUM && nden(a) == 1 && nnum(a) == 1) {
        iso = mkneg(b);
        if (nk(b) == K_ADD && iso != 0) {
            let ex2 = sys_nl_op(20, 8, iso, 0);
            if (ex2 != 0) { iso = ex2; }
        }
    } else {
        if (nk(a) == K_NUM && nden(a) == 1 && nnum(a) == -1) {
            iso = b;
        } else {
            let prod = mkmul(mkneg(b), mkpow(a, -1));
            if (prod == 0) { return 0; }
            iso = sys_nl_op(20, 5, prod, 0);
        }
    }
    if (iso == 0) { return 0; }
    sys_nl_op(20, 6, iso, 0);
    if (sl_sys_is_poly_mode(r, 0) == 1) {
        if (nk(a) == K_NUM && nnum(a) != 0) { return 1; }
        return 2;
    }
    if (sl_sys_is_poly_mode(r, 1) == 1 && (nk(a) == K_NUM || nk(a) == K_FLOAT) && iszero(a) == 0) {
        return 1;
    }
    return 3;
}

fn sl_syl_pick(idx, c0, c1, c2, c3, c4) {
    if (idx == 0) { return c0; }
    if (idx == 1) { return c1; }
    if (idx == 2) { return c2; }
    if (idx == 3) { return c3; }
    return c4;
}

fn sl_sys_sylvester_res(e1, e2, v2) {
    let vn = sys_nl_op(20, 2, v2, 0);
    let d1 = sys_nl_op(20, 11, e1, vn);
    if (d1 < 1 || d1 > 4) { return 0; }
    let a0 = sys_nl_op(20, 12, 0, 0);
    let a1 = sys_nl_op(20, 12, 1, 0);
    let a2 = 0;
    let a3 = 0;
    let a4 = 0;
    if (d1 >= 2) { a2 = sys_nl_op(20, 12, 2, 0); }
    if (d1 >= 3) { a3 = sys_nl_op(20, 12, 3, 0); }
    if (d1 >= 4) { a4 = sys_nl_op(20, 12, 4, 0); }
    let d2 = sys_nl_op(20, 11, e2, vn);
    if (d2 < 1 || d2 > 4 || d1 + d2 > 6) { return 0; }
    let b0 = sys_nl_op(20, 12, 0, 0);
    let b1 = sys_nl_op(20, 12, 1, 0);
    let b2 = 0;
    let b3 = 0;
    let b4 = 0;
    if (d2 >= 2) { b2 = sys_nl_op(20, 12, 2, 0); }
    if (d2 >= 3) { b3 = sys_nl_op(20, 12, 3, 0); }
    if (d2 >= 4) { b4 = sys_nl_op(20, 12, 4, 0); }
    let dim = d1 + d2;
    let z0 = mknum(0, 1);
    alg_op(8, 1, K_LIST, 0);
    let r = 0;
    while (r < d2) {
        alg_op(8, 1, K_LIST, 0);
        let c = 0;
        while (c < dim) {
            if (c < r || c > r + d1) { alg_op(8, 2, z0, 0); }
            else { alg_op(8, 2, sl_syl_pick(d1 - (c - r), a0, a1, a2, a3, a4), 0); }
            c = c + 1;
        }
        let row = alg_op(8, 3, 0, 0);
        alg_op(8, 2, row, 0);
        r = r + 1;
    }
    r = 0;
    while (r < d1) {
        alg_op(8, 1, K_LIST, 0);
        let c = 0;
        while (c < dim) {
            if (c < r || c > r + d2) { alg_op(8, 2, z0, 0); }
            else { alg_op(8, 2, sl_syl_pick(d2 - (c - r), b0, b1, b2, b3, b4), 0); }
            c = c + 1;
        }
        let row = alg_op(8, 3, 0, 0);
        alg_op(8, 2, row, 0);
        r = r + 1;
    }
    let mat = alg_op(8, 3, 0, 0);
    return sys_nl_op(20, 10, mat, 0);
}

fn sl_solve_merge(a, b) {
    if (a == 0) { return b; }
    if (b == 0) { return a; }
    alg_op(8, 1, K_LIST, 0);
    let na_len = nden(a);
    let i = 1;
    while (i <= na_len) {
        alg_op(8, 2, alg_op(8, 4, a, i), 0);
        i = i + 1;
    }
    let nb_len = nden(b);
    i = 1;
    while (i <= nb_len) {
        alg_op(8, 2, alg_op(8, 4, b, i), 0);
        i = i + 1;
    }
    return alg_op(8, 3, 0, 0);
}

# ---- n-variate GCD interpolation & content splitting (DSL) ----------------

fn sl_ng_interp_mono(mono) {
    let ex = alg_op(71, 1, 1, 0);
    let grid = alg_op(71, 1, 2, 0);
    let d = 1;
    while (d <= ex) {
        let m = alg_op(71, 1, 9, d);
        let st = alg_op(71, 1, 10, d);
        let mst = m * st;
        let blocks = (grid - (grid % mst)) / mst;
        let pts_off = alg_op(71, 1, 11, d);
        let block = 0;
        while (block < blocks) {
            let off = 0;
            while (off < st) {
                let posb = block * mst + off;
                alg_op(71, 2, 0, m);
                let q = 0;
                while (q < m) {
                    alg_op(71, 2, 1, mono * grid + posb + q * st + 1);
                    q = q + 1;
                }
                let s = 1;
                while (s <= m && alg_op(71, 1, 7, 0) == 1) {
                    let xs = alg_op(71, 1, 12, pts_off + s);
                    alg_op(71, 2, 2, m);
                    let t = 1;
                    while (t <= m && alg_op(71, 1, 7, 0) == 1) {
                        if (t != s) {
                            let xt = alg_op(71, 1, 12, pts_off + t);
                            if (alg_op(71, 2, 5, xs - xt) == 1) {
                                alg_op(71, 2, 3, xt);
                            }
                        }
                        t = t + 1;
                    }
                    if (alg_op(71, 1, 7, 0) == 1) {
                        if (alg_op(71, 2, 6, s) == 1) {
                            q = 1;
                            while (q <= m && alg_op(71, 1, 7, 0) == 1) {
                                alg_op(71, 2, 7, q);
                                q = q + 1;
                            }
                        }
                    }
                    s = s + 1;
                }
                q = 0;
                while (q < m) {
                    let ci = mono * grid + posb + q * st + 1;
                    alg_op(71, 2, ci + 8, q + 1);
                    q = q + 1;
                }
                off = off + 1;
            }
            block = block + 1;
        }
        d = d + 1;
    }
    return 1;
}

fn sl_ng_build_ast() {
    let ex = alg_op(71, 1, 1, 0);
    let grid = alg_op(71, 1, 2, 0);
    let mx = alg_op(71, 1, 3, 0);
    let my = alg_op(71, 1, 4, 0);
    let nv = alg_op(71, 1, 5, 0);
    let mode = alg_op(71, 1, 6, 0);
    let my1 = my + 1;
    let mono_count = (mx + 1) * my1;
    alg_op(71, 3, 1, ex);
    let mm = 0;
    while (mm < mono_count) {
        let qq = 0;
        while (qq < grid) {
            if (alg_op(71, 3, 0, mm * grid + qq + 1) == 1) {
                let rr = qq;
                let vv = 1;
                while (vv <= ex) {
                    let mm2 = alg_op(71, 1, 9, vv);
                    let ee = rr % mm2;
                    alg_op(71, 2, 4, vv);
                    alg_op(71, 3, 2, ee);
                    rr = (rr - ee) / mm2;
                    vv = vv + 1;
                }
            }
            qq = qq + 1;
        }
        mm = mm + 1;
    }
    let vv = 1;
    while (vv <= ex) {
        let dd = 0;
        if (mode == 1) {
            let cm = alg_op(71, 1, 13, vv);
            let cd = alg_op(71, 3, 3, vv);
            if (cm > cd) { dd = cm - cd; }
        }
        alg_op(71, 2, 4, dd);
        alg_op(71, 3, 4, vv);
        vv = vv + 1;
    }
    let sum = 0;
    let mono = 0;
    while (mono < mono_count && alg_op(71, 1, 7, 0) == 1) {
        let mj = mono % my1;
        let mi = (mono - mj) / my1;
        let q = 0;
        while (q < grid && alg_op(71, 1, 7, 0) == 1) {
            let idx = mono * grid + q + 1;
            if (alg_op(71, 3, 0, idx) == 1) {
                alg_op(71, 3, 6, nv);
                alg_op(71, 2, 4, mi);
                alg_op(71, 3, 7, 1);
                alg_op(71, 2, 4, mj);
                alg_op(71, 3, 7, 2);
                let rem = q;
                let v = 1;
                while (v <= ex) {
                    let m = alg_op(71, 1, 9, v);
                    let rem_m = rem % m;
                    alg_op(71, 2, 4, rem_m + alg_op(71, 3, 5, v));
                    alg_op(71, 3, 7, v + 2);
                    rem = (rem - rem_m) / m;
                    v = v + 1;
                }
                let term = alg_op(71, 3, 8, idx);
                if (sum == 0) { sum = term; }
                else { sum = mkadd(sum, term); }
            }
            q = q + 1;
        }
        mono = mono + 1;
    }
    if (sum == 0) { sum = mknum(1, 1); }
    return sum;
}

fn sl_ng_split_content(poly_ast, v1, v2) {
    let pvc = alg_op(71, 4, 0, poly_ast);
    if (pvc <= 2) {
        alg_op(71, 4, 15, mknum(1, 1));
        return 0;
    }
    let i1 = 0;
    let i2 = 0;
    let v = 1;
    while (v <= pvc) {
        let pvn = alg_op(71, 4, 1, v);
        if (pvn == v1) { i1 = v; }
        else { if (pvn == v2) { i2 = v; } }
        v = v + 1;
    }
    if (i1 == 0 && i2 == 0) {
        alg_op(71, 4, 15, poly_ast);
        alg_op(71, 4, 16, mknum(1, 1));
        return 0;
    }
    let ptc = alg_op(71, 4, 2, 0);
    let t = 1;
    while (t <= ptc) {
        if (alg_op(71, 4, 3, t) == 1) {
            let e1 = 0;
            let e2 = 0;
            if (i1 > 0) { alg_op(71, 2, 4, i1); e1 = alg_op(71, 4, 5, t); }
            if (i2 > 0) { alg_op(71, 2, 4, i2); e2 = alg_op(71, 4, 5, t); }
            let mono = alg_op(71, 4, 4, t);
            v = 1;
            while (v <= pvc) {
                if (v != i1 && v != i2) {
                    alg_op(71, 2, 4, v);
                    let ev = alg_op(71, 4, 5, t);
                    if (ev > 0) {
                        let vn = mkvar(alg_op(71, 4, 1, v));
                        if (ev > 1) { vn = mkpow(vn, ev); }
                        mono = mkmul(mono, vn);
                    }
                }
                v = v + 1;
            }
            alg_op(71, 2, 4, e1);
            alg_op(71, 4, 7, e2);
            alg_op(71, 4, 6, mono);
        }
        t = t + 1;
    }
    let nb_len = alg_op(71, 4, 8, 0);
    if (nb_len == 0) {
        alg_op(71, 4, 15, mknum(1, 1));
        return 0;
    }
    let cp = alg_op(71, 4, 9, 1);
    let k = 2;
    while (k <= nb_len && cp != 0 && isone(cp) == 0) {
        alg_op(71, 2, 4, k);
        cp = alg_op(71, 4, 10, cp);
        k = k + 1;
    }
    if (cp == 0 || alg_op(71, 4, 11, cp) == 1) {
        alg_op(71, 4, 15, mknum(1, 1));
        return 0;
    }
    alg_op(71, 4, 15, cp);
    let prim = 0;
    let div_ok = 1;
    k = 1;
    while (k <= nb_len && div_ok == 1) {
        let qk = alg_op(71, 4, 12, k);
        if (qk == 0) {
            div_ok = 0;
        } else {
            let term = qk;
            let ke1 = alg_op(71, 4, 13, k);
            if (ke1 > 0) {
                let n1 = mkvar(v1);
                if (ke1 > 1) { n1 = mkpow(n1, ke1); }
                term = mkmul(term, n1);
            }
            let ke2 = alg_op(71, 4, 14, k);
            if (ke2 > 0) {
                let n2 = mkvar(v2);
                if (ke2 > 1) { n2 = mkpow(n2, ke2); }
                term = mkmul(term, n2);
            }
            if (prim == 0) { prim = term; }
            else { prim = mkadd(prim, term); }
        }
        k = k + 1;
    }
    if (div_ok == 1 && prim != 0) {
        alg_op(71, 4, 15, cp);
        alg_op(71, 4, 16, prim);
    } else {
        alg_op(71, 4, 15, mknum(1, 1));
        alg_op(71, 4, 16, poly_ast);
    }
    return 1;
}

# ---- Bivariate rational / modular GCD & exact division (DSL) -------------

fn sl_bp_mod(x, p) {
    let r = x % p;
    if (r < 0) { r = r + p; }
    return r;
}

fn sl_bp_inv(a, p) {
    let b = sl_bp_mod(a, p);
    let r = 1;
    let ee = p - 2;
    while (ee > 0) {
        if (ee % 2 == 1) {
            r = sl_bp_mod(r * b, p);
            ee = (ee - 1) / 2;
        } else {
            ee = ee / 2;
        }
        if (ee > 0) { b = sl_bp_mod(b * b, p); }
    }
    return r;
}

fn sl_ug_gcd_mod(n, p) {
    alg_op(72, 1, 0, n);
    return alg_op(72, 6, 24, p);
}

fn sl_bp_eval_y_to_ug(target, a, p) {
    let mx = alg_op(72, 1, 3, 0);
    let my = alg_op(72, 1, 4, 0);
    let n_op = 1;
    let d_op = 2;
    let ug_op = 2;
    if (target == 2) {
        mx = alg_op(72, 1, 5, 0);
        my = alg_op(72, 1, 6, 0);
        n_op = 3;
        d_op = 4;
        ug_op = 4;
    }
    let i = 0;
    while (i <= mx) {
        let j = 0;
        let val = 0;
        let ap = 1;
        while (j <= my) {
            let idx = i * (my + 1) + j + 1;
            let nn = alg_op(72, 2, n_op, idx);
            if (nn != 0) {
                let cn = sl_bp_mod(nn, p);
                let dd = alg_op(72, 2, d_op, idx);
                if (dd != 1) {
                    cn = sl_bp_mod(cn * sl_bp_inv(dd, p), p);
                }
                val = sl_bp_mod(val + sl_bp_mod(cn * ap, p), p);
            }
            ap = sl_bp_mod(ap * a, p);
            j = j + 1;
        }
        alg_op(72, 1, 0, i + 1);
        alg_op(72, 6, ug_op, val);
        i = i + 1;
    }
    return 1;
}

fn sl_bpy_trim_len(off, len) {
    let n = len;
    while (n > 0 && alg_op(72, 5, 2, off + n - 1) == 0) { n = n - 1; }
    return n;
}

fn sl_bpy_prim(off, len) {
    let n = sl_bpy_trim_len(off, len);
    if (n == 0) {
        alg_op(72, 5, 6, 0);
        let o0 = alg_op(72, 5, 1, 0);
        alg_op(72, 1, 0, o0);
        alg_op(72, 5, 4, 0);
        return 0;
    }
    let g = 0;
    let i = 0;
    while (i < n) {
        let c = sl_ap_abs(alg_op(72, 5, 2, off + i));
        if (c != 0) {
            if (g == 0) { g = c; } else { g = sl_gcd_i(g, c); }
        }
        i = i + 1;
    }
    if (g == 0) { g = 1; }
    if (alg_op(72, 5, 2, off + n - 1) < 0) { g = 0 - g; }
    alg_op(72, 5, 6, g);
    let ro = alg_op(72, 5, 1, n);
    i = 0;
    while (i < n) {
        alg_op(72, 1, 0, alg_op(72, 5, 2, off + i) / g);
        alg_op(72, 5, 3, ro + i);
        i = i + 1;
    }
    alg_op(72, 1, 0, ro);
    alg_op(72, 5, 4, n);
    return n;
}

fn sl_bpy_scale(off, len, k) {
    let n = sl_bpy_trim_len(off, len);
    if (n == 0 || k == 0) {
        let o0 = alg_op(72, 5, 1, 0);
        alg_op(72, 1, 0, o0);
        alg_op(72, 5, 4, 0);
        return 0;
    }
    let ro = alg_op(72, 5, 1, n);
    let i = 0;
    while (i < n && alg_op(72, 1, 1, 0) == 1) {
        let v = alg_op(72, 5, 2, off + i);
        alg_op(72, 1, 0, v);
        if (alg_op(72, 1, 16, k) == 0) {
            alg_op(72, 1, 2, 0);
        } else {
            alg_op(72, 1, 0, v * k);
            alg_op(72, 5, 3, ro + i);
        }
        i = i + 1;
    }
    alg_op(72, 1, 0, ro);
    alg_op(72, 5, 4, n);
    return n;
}

fn sl_bpy_exact_div(ao, al, bo, bl) {
    let na = sl_bpy_trim_len(ao, al);
    let nb = sl_bpy_trim_len(bo, bl);
    if (nb == 0 || (na > 0 && na < nb)) {
        alg_op(72, 1, 0, 1);
        alg_op(72, 5, 4, 0);
        return 0;
    }
    if (na == 0) {
        let o0 = alg_op(72, 5, 1, 0);
        alg_op(72, 1, 0, o0);
        alg_op(72, 5, 4, 0);
        return 1;
    }
    let nq = na - nb + 1;
    let qo = alg_op(72, 5, 1, nq);
    let ro = alg_op(72, 5, 1, na);
    let i = 0;
    while (i < na) {
        alg_op(72, 1, 0, alg_op(72, 5, 2, ao + i));
        alg_op(72, 5, 3, ro + i);
        i = i + 1;
    }
    let dr = na - 1;
    let leadb = alg_op(72, 5, 2, bo + nb - 1);
    let divok = 1;
    while (dr >= nb - 1 && divok == 1) {
        let leadr = alg_op(72, 5, 2, ro + dr);
        if (leadr % leadb != 0) {
            divok = 0;
        } else {
            let qq = leadr / leadb;
            let sh = dr - (nb - 1);
            alg_op(72, 1, 0, qq);
            alg_op(72, 5, 3, qo + sh);
            let j = 0;
            while (j < nb && divok == 1) {
                let bj = alg_op(72, 5, 2, bo + j);
                alg_op(72, 1, 0, qq);
                if (alg_op(72, 1, 16, bj) == 0) {
                    divok = 0;
                } else {
                    let prod = qq * bj;
                    let rcur = alg_op(72, 5, 2, ro + sh + j);
                    alg_op(72, 1, 0, rcur);
                    if (alg_op(72, 1, 17, 0 - prod) == 0) {
                        divok = 0;
                    } else {
                        alg_op(72, 1, 0, rcur - prod);
                        alg_op(72, 5, 3, ro + sh + j);
                    }
                }
                j = j + 1;
            }
            dr = sl_bpy_trim_len(ro, dr + 1) - 1;
        }
    }
    if (divok == 1 && sl_bpy_trim_len(ro, na) != 0) { divok = 0; }
    let ql = sl_bpy_trim_len(qo, nq);
    alg_op(72, 1, 0, qo);
    alg_op(72, 5, 4, ql);
    return divok;
}

fn sl_bpy_mul(ao, al, bo, bl) {
    let na = sl_bpy_trim_len(ao, al);
    let nb = sl_bpy_trim_len(bo, bl);
    if (na == 0 || nb == 0) {
        let o0 = alg_op(72, 5, 1, 0);
        alg_op(72, 1, 0, o0);
        alg_op(72, 5, 4, 0);
        return 0;
    }
    let nc = na + nb - 1;
    let co = alg_op(72, 5, 1, nc);
    let i = 0;
    while (i < na && alg_op(72, 1, 1, 0) == 1) {
        let ai = alg_op(72, 5, 2, ao + i);
        let j = 0;
        while (j < nb && alg_op(72, 1, 1, 0) == 1) {
            let bj = alg_op(72, 5, 2, bo + j);
            alg_op(72, 1, 0, ai);
            if (alg_op(72, 1, 16, bj) == 0) {
                alg_op(72, 1, 2, 0);
            } else {
                let pr = ai * bj;
                let ccur = alg_op(72, 5, 2, co + i + j);
                alg_op(72, 1, 0, ccur);
                if (alg_op(72, 1, 17, pr) == 0) {
                    alg_op(72, 1, 2, 0);
                } else {
                    alg_op(72, 1, 0, ccur + pr);
                    alg_op(72, 5, 3, co + i + j);
                }
            }
            j = j + 1;
        }
        i = i + 1;
    }
    let cl = sl_bpy_trim_len(co, nc);
    alg_op(72, 1, 0, co);
    alg_op(72, 5, 4, cl);
    return cl;
}

fn sl_bpy_gcd(ao, al, bo, bl) {
    sl_bpy_prim(ao, al);
    let a0 = alg_op(72, 5, 5, 1);
    let al0 = alg_op(72, 5, 5, 2);
    let ca = sl_ap_abs(alg_op(72, 5, 5, 3));
    sl_bpy_prim(bo, bl);
    let b0 = alg_op(72, 5, 5, 1);
    let bl0 = alg_op(72, 5, 5, 2);
    let cb = sl_ap_abs(alg_op(72, 5, 5, 3));
    let cg = 1;
    if (ca != 0 || cb != 0) {
        if (ca == 0) { cg = cb; }
        else { if (cb == 0) { cg = ca; } else { cg = sl_gcd_i(ca, cb); } }
    }
    if (al0 == 0) { return sl_bpy_scale(b0, bl0, cb); }
    if (bl0 == 0) { return sl_bpy_scale(a0, al0, ca); }
    if (al0 == 1 || bl0 == 1) {
        let r1 = alg_op(72, 5, 1, 1);
        alg_op(72, 1, 0, cg);
        alg_op(72, 5, 3, r1);
        alg_op(72, 1, 0, r1);
        alg_op(72, 5, 4, 1);
        return 1;
    }
    let la = sl_ap_abs(alg_op(72, 5, 2, a0 + al0 - 1));
    let lb = sl_ap_abs(alg_op(72, 5, 2, b0 + bl0 - 1));
    let g_lc = sl_gcd_i(la, lb);
    let nmax = al0;
    if (bl0 > nmax) { nmax = bl0; }
    let m_str = "1";
    let best_dg = 1000000;
    let found = 0;
    let nprimes = alg_op(72, 1, 15, 0);
    let pi = 1;
    let max_s = "999999999999999";
    let min_s = "-999999999999999";
    while (pi <= nprimes && found == 0 && alg_op(72, 1, 1, 0) == 1) {
        let p = alg_op(72, 1, 15, pi);
        if (la % p != 0 && lb % p != 0) {
            alg_op(72, 6, 1, nmax);
            let k = 0;
            while (k < nmax) {
                alg_op(72, 1, 0, k + 1);
                if (k < al0) { alg_op(72, 6, 2, sl_bp_mod(alg_op(72, 5, 2, a0 + k), p)); }
                if (k < bl0) { alg_op(72, 6, 4, sl_bp_mod(alg_op(72, 5, 2, b0 + k), p)); }
                k = k + 1;
            }
            sl_ug_gcd_mod(nmax, p);
            let dg = nmax - 1;
            while (dg >= 0 && alg_op(72, 6, 12, dg + 1) == 0) { dg = dg - 1; }
            if (dg <= 0) {
                let r1 = alg_op(72, 5, 1, 1);
                alg_op(72, 1, 0, 1);
                alg_op(72, 5, 3, r1);
                alg_op(72, 1, 0, r1);
                alg_op(72, 5, 4, 1);
                found = 1;
            } else {
                if (dg < best_dg) {
                    best_dg = dg;
                    m_str = "1";
                    alg_op(72, 5, 7, dg);
                }
                if (dg == best_dg) {
                    let glc_m = sl_bp_mod(g_lc, p);
                    let p_str = alg_op(72, 1, 26, p);
                    if (nt_cmp(m_str, "1") == 0) {
                        m_str = p_str;
                        k = 0;
                        while (k <= dg) {
                            let c0 = sl_bp_mod(alg_op(72, 6, 12, k + 1) * glc_m, p);
                            alg_op(72, 1, 0, k + 1);
                            alg_op(72, 5, 9, alg_op(72, 1, 26, c0));
                            k = k + 1;
                        }
                    } else {
                        let mp = alg_op(72, 1, 25, nt_mod(m_str, p_str));
                        let inv = sl_bp_inv(mp, p);
                        k = 0;
                        while (k <= dg) {
                            let vi = sl_bp_mod(alg_op(72, 6, 12, k + 1) * glc_m, p);
                            let cur_s = alg_op(72, 5, 8, k + 1);
                            let cp = alg_op(72, 1, 25, nt_mod(cur_s, p_str));
                            let kk = sl_bp_mod((vi - cp) * inv, p);
                            let nxt_s = nt_add(cur_s, nt_mul(m_str, alg_op(72, 1, 26, kk)));
                            alg_op(72, 1, 0, k + 1);
                            alg_op(72, 5, 9, nxt_s);
                            k = k + 1;
                        }
                        m_str = nt_mul(m_str, p_str);
                    }
                    let half_m = nt_div(m_str, "2");
                    alg_op(72, 5, 20, 0);
                    let fit_safe = 1;
                    k = 0;
                    while (k <= dg && fit_safe == 1) {
                        let vs = alg_op(72, 5, 8, k + 1);
                        if (nt_cmp(vs, half_m) > 0) { vs = nt_sub(vs, m_str); }
                        if (nt_cmp(vs, max_s) > 0 || nt_cmp(vs, min_s) < 0) {
                            fit_safe = 0;
                        } else {
                            alg_op(72, 5, 21, alg_op(72, 1, 25, vs));
                        }
                        k = k + 1;
                    }
                    if (fit_safe == 1) {
                        let cand = alg_op(72, 5, 1, dg + 1);
                        k = 0;
                        while (k <= dg) {
                            alg_op(72, 1, 0, alg_op(72, 5, 22, k + 1));
                            alg_op(72, 5, 3, cand + k);
                            k = k + 1;
                        }
                        sl_bpy_prim(cand, dg + 1);
                        let c2 = alg_op(72, 5, 5, 1);
                        let c2l = alg_op(72, 5, 5, 2);
                        if (c2l > 0) {
                            if (sl_bpy_exact_div(a0, al0, c2, c2l) == 1) {
                                if (sl_bpy_exact_div(b0, bl0, c2, c2l) == 1) {
                                    sl_bpy_scale(c2, c2l, cg);
                                    found = 1;
                                }
                            }
                        }
                    }
                }
            }
        }
        pi = pi + 1;
    }
    if (found == 0) { alg_op(72, 1, 2, 0); }
    return alg_op(72, 5, 5, 2);
}

fn sl_bpy_eval_mod(off, len, a, p) {
    let val = 0;
    let ap = 1;
    let i = 0;
    while (i < len) {
        let c = alg_op(72, 5, 2, off + i);
        if (c != 0) {
            val = sl_bp_mod(val + sl_bp_mod(sl_bp_mod(c, p) * ap, p), p);
        }
        ap = sl_bp_mod(ap * a, p);
        i = i + 1;
    }
    return val;
}

fn sl_bp_row_to_bpy(target, row) {
    let my = alg_op(72, 1, 4, 0);
    let r_op = 1;
    if (target == 2) {
        my = alg_op(72, 1, 6, 0);
        r_op = 3;
    }
    let ro = alg_op(72, 5, 1, my + 1);
    let j = 0;
    while (j <= my) {
        alg_op(72, 1, 0, alg_op(72, 2, r_op, row * (my + 1) + j + 1));
        alg_op(72, 5, 3, ro + j);
        j = j + 1;
    }
    let rl = sl_bpy_trim_len(ro, my + 1);
    alg_op(72, 1, 0, ro);
    alg_op(72, 5, 4, rl);
    return rl;
}

fn sl_bp_sample_prime_gb(p, n, la_off, la_len, lb_off, lb_len, goff, glen) {
    alg_op(72, 6, 13, 0);
    let scount = 0;
    let sdg = 1000000;
    let dgy = alg_op(72, 1, 9, 0);
    let a = 1;
    let need_pts = dgy + 1;
    let limit = dgy * 4 + 40;
    let hit_const = 0;
    while (a <= limit && !(scount >= need_pts && sdg < 1000000) && hit_const == 0) {
        let lca = sl_bpy_eval_mod(la_off, la_len, a, p);
        let lcb = sl_bpy_eval_mod(lb_off, lb_len, a, p);
        if (lca != 0 && lcb != 0) {
            alg_op(72, 6, 1, n);
            sl_bp_eval_y_to_ug(1, a, p);
            sl_bp_eval_y_to_ug(2, a, p);
            sl_ug_gcd_mod(n, p);
            let dg = n - 1;
            while (dg >= 0 && alg_op(72, 6, 12, dg + 1) == 0) { dg = dg - 1; }
            if (dg == 0) {
                sdg = 0;
                hit_const = 1;
            } else {
                if (dg > 0) {
                    let ga = sl_bpy_eval_mod(goff, glen, a, p);
                    if (ga != 0) {
                        if (dg < sdg) {
                            sdg = dg;
                            alg_op(72, 6, 13, 0);
                            scount = 0;
                        }
                        if (dg == sdg) {
                            scount = scount + 1;
                            alg_op(72, 6, 14, a);
                            let i = 1;
                            while (i <= n) {
                                alg_op(72, 6, 16, sl_bp_mod(alg_op(72, 6, 12, i) * ga, p));
                                i = i + 1;
                            }
                        }
                    }
                }
            }
        }
        a = a + 1;
    }
    if (hit_const == 0 && scount < need_pts) { return -1; }
    return sdg;
}

fn sl_bp_interpolate(n, p, sdg) {
    let dgy = alg_op(72, 1, 9, 0);
    let m = dgy + 1;
    let len = (sdg + 1) * m;
    alg_op(72, 6, 18, len);
    let i = 0;
    while (i <= sdg) {
        let s = 1;
        while (s <= m) {
            let xs = alg_op(72, 6, 15, s);
            let den = 1;
            let t = 1;
            while (t <= m) {
                if (t != s) {
                    den = sl_bp_mod(den * (xs - alg_op(72, 6, 15, t)), p);
                }
                t = t + 1;
            }
            let invden = sl_bp_inv(den, p);
            let sval = alg_op(72, 6, 17, (s - 1) * n + i + 1);
            let scale = sl_bp_mod(sval * invden, p);
            alg_op(72, 6, 21, m + 1);
            t = 1;
            while (t <= m) {
                if (t != s) {
                    let ptx = alg_op(72, 6, 15, t);
                    let d = m - 1;
                    while (d >= 0) {
                        let prev = 0;
                        if (d > 0) { prev = alg_op(72, 6, 22, d); }
                        let cur_l = alg_op(72, 6, 22, d + 1);
                        alg_op(72, 1, 0, d + 1);
                        alg_op(72, 6, 23, sl_bp_mod(prev - sl_bp_mod(ptx * cur_l, p), p));
                        d = d - 1;
                    }
                }
                t = t + 1;
            }
            let j = 0;
            while (j <= dgy) {
                let cidx = i * m + j + 1;
                let old_c = alg_op(72, 6, 19, cidx);
                let add_c = sl_bp_mod(scale * alg_op(72, 6, 22, j + 1), p);
                alg_op(72, 1, 0, cidx);
                alg_op(72, 6, 20, sl_bp_mod(old_c + add_c, p));
                j = j + 1;
            }
            s = s + 1;
        }
        i = i + 1;
    }
    alg_op(72, 1, 0, sdg);
    alg_op(72, 3, 7, dgy);
    return 1;
}

fn sl_bp_clear_denoms(target) {
    let ax = alg_op(72, 1, 3, 0);
    let ay = alg_op(72, 1, 4, 0);
    let n_op = 1;
    let d_op = 2;
    if (target == 2) {
        ax = alg_op(72, 1, 5, 0);
        ay = alg_op(72, 1, 6, 0);
        n_op = 3;
        d_op = 4;
    }
    let len = (ax + 1) * (ay + 1);
    let lcm_s = "1";
    let gcd_s = "0";
    let i = 1;
    while (i <= len) {
        let nn = alg_op(72, 2, n_op, i);
        if (nn != 0) {
            let dds = alg_op(72, 1, 26, alg_op(72, 2, d_op, i));
            lcm_s = nt_mul(nt_div(lcm_s, nt_gcd(lcm_s, dds)), dds);
            gcd_s = nt_gcd(gcd_s, alg_op(72, 1, 26, nn));
        }
        i = i + 1;
    }
    if (nt_cmp(gcd_s, "0") != 0) {
        let max_s = "999999999999999";
        let min_s = "-999999999999999";
        i = 1;
        while (i <= len && alg_op(72, 1, 1, 0) == 1) {
            let nn = alg_op(72, 2, n_op, i);
            if (nn != 0) {
                let dds = alg_op(72, 1, 26, alg_op(72, 2, d_op, i));
                let vs = nt_div(nt_mul(alg_op(72, 1, 26, nn), nt_div(lcm_s, dds)), gcd_s);
                if (nt_cmp(vs, max_s) > 0 || nt_cmp(vs, min_s) < 0) {
                    alg_op(72, 1, 2, 0);
                } else {
                    alg_op(72, 1, 0, alg_op(72, 1, 25, vs));
                    alg_op(72, 4, target, i);
                }
            } else {
                alg_op(72, 1, 0, 0);
                alg_op(72, 4, target, i);
            }
            i = i + 1;
        }
    }
    return 1;
}

fn sl_bp_g_monic() {
    let gx = alg_op(72, 1, 7, 0);
    let gy = alg_op(72, 1, 8, 0);
    let gi = -1;
    let gj = -1;
    let i = gx;
    while (i >= 0 && gi < 0) {
        let j = gy;
        while (j >= 0 && gi < 0) {
            if (alg_op(72, 2, 5, i * (gy + 1) + j + 1) != 0) {
                gi = i;
                gj = j;
            }
            j = j - 1;
        }
        i = i - 1;
    }
    if (gi >= 0) {
        alg_op(72, 4, 7, gi * (gy + 1) + gj + 1);
        i = 0;
        while (i <= gx && alg_op(72, 1, 1, 0) == 1) {
            let j = 0;
            while (j <= gy && alg_op(72, 1, 1, 0) == 1) {
                let idx = i * (gy + 1) + j + 1;
                if (alg_op(72, 2, 5, idx) != 0) {
                    alg_op(72, 4, 8, idx);
                }
                j = j + 1;
            }
            i = i + 1;
        }
    }
    return 1;
}

fn sl_bp_set_g_from_bpy(off, len) {
    let n = sl_bpy_trim_len(off, len);
    if (n <= 0) {
        alg_op(72, 1, 0, 0);
        alg_op(72, 3, 1, 0);
        alg_op(72, 1, 0, 1);
        alg_op(72, 4, 3, 1);
    } else {
        alg_op(72, 1, 0, 0);
        alg_op(72, 3, 1, n - 1);
        let j = 0;
        while (j < n) {
            alg_op(72, 1, 0, alg_op(72, 5, 2, off + j));
            alg_op(72, 4, 3, j + 1);
            j = j + 1;
        }
    }
    return 1;
}

fn sl_bp_strip_g_content_x() {
    let gx = alg_op(72, 1, 7, 0);
    let gy = alg_op(72, 1, 8, 0);
    let cg_off = 0;
    let cg_len = 0;
    let i = 0;
    while (i <= gx) {
        let ro = alg_op(72, 5, 1, gy + 1);
        let j = 0;
        while (j <= gy) {
            alg_op(72, 1, 0, alg_op(72, 2, 5, i * (gy + 1) + j + 1));
            alg_op(72, 5, 3, ro + j);
            j = j + 1;
        }
        let rl = sl_bpy_trim_len(ro, gy + 1);
        if (rl > 0) {
            if (cg_len == 0) {
                sl_bpy_prim(ro, rl);
                cg_off = alg_op(72, 5, 5, 1);
                cg_len = alg_op(72, 5, 5, 2);
            } else {
                sl_bpy_gcd(cg_off, cg_len, ro, rl);
                cg_off = alg_op(72, 5, 5, 1);
                cg_len = alg_op(72, 5, 5, 2);
            }
        }
        i = i + 1;
    }
    if (cg_len > 0 && !(cg_len == 1 && alg_op(72, 5, 2, cg_off) == 1)) {
        let new_gy = gy - (cg_len - 1);
        if (new_gy < 0) { new_gy = 0; }
        alg_op(72, 3, 5, (gx + 1) * (new_gy + 1));
        i = 0;
        while (i <= gx && alg_op(72, 1, 1, 0) == 1) {
            let ro = alg_op(72, 5, 1, gy + 1);
            let j = 0;
            while (j <= gy) {
                alg_op(72, 1, 0, alg_op(72, 2, 5, i * (gy + 1) + j + 1));
                alg_op(72, 5, 3, ro + j);
                j = j + 1;
            }
            let rl = sl_bpy_trim_len(ro, gy + 1);
            if (rl > 0) {
                if (sl_bpy_exact_div(ro, rl, cg_off, cg_len) == 0) {
                    alg_op(72, 1, 2, 0);
                } else {
                    let qo = alg_op(72, 5, 5, 1);
                    let ql = alg_op(72, 5, 5, 2);
                    j = 0;
                    while (j < ql) {
                        alg_op(72, 1, 0, alg_op(72, 5, 2, qo + j));
                        alg_op(72, 4, 4, i * (new_gy + 1) + j + 1);
                        j = j + 1;
                    }
                }
            }
            i = i + 1;
        }
        if (alg_op(72, 1, 1, 0) == 1) {
            alg_op(72, 3, 6, new_gy);
        }
    }
    return 1;
}

fn sl_bp_mul_g_by_bpy(off, len) {
    let cl = sl_bpy_trim_len(off, len);
    if (cl > 0 && !(cl == 1 && alg_op(72, 5, 2, off) == 1)) {
        let gx = alg_op(72, 1, 7, 0);
        let gy = alg_op(72, 1, 8, 0);
        let new_gy = gy + cl - 1;
        alg_op(72, 3, 5, (gx + 1) * (new_gy + 1));
        let i = 0;
        while (i <= gx && alg_op(72, 1, 1, 0) == 1) {
            let ro = alg_op(72, 5, 1, gy + 1);
            let j = 0;
            while (j <= gy) {
                alg_op(72, 1, 0, alg_op(72, 2, 5, i * (gy + 1) + j + 1));
                alg_op(72, 5, 3, ro + j);
                j = j + 1;
            }
            let rl = sl_bpy_trim_len(ro, gy + 1);
            if (rl > 0) {
                sl_bpy_mul(ro, rl, off, cl);
                if (alg_op(72, 1, 1, 0) == 1) {
                    let mo = alg_op(72, 5, 5, 1);
                    let ml = alg_op(72, 5, 5, 2);
                    j = 0;
                    while (j < ml) {
                        alg_op(72, 1, 0, alg_op(72, 5, 2, mo + j));
                        alg_op(72, 4, 4, i * (new_gy + 1) + j + 1);
                        j = j + 1;
                    }
                }
            }
            i = i + 1;
        }
        if (alg_op(72, 1, 1, 0) == 1) {
            alg_op(72, 3, 6, new_gy);
        }
    }
    return 1;
}

fn sl_bp_q_div(target) {
    let ax = alg_op(72, 1, 3, 0);
    let ay = alg_op(72, 1, 4, 0);
    let n_op = 1;
    if (target == 2) {
        ax = alg_op(72, 1, 5, 0);
        ay = alg_op(72, 1, 6, 0);
        n_op = 3;
    }
    if (ax == 0 && ay == 0 && alg_op(72, 2, n_op, 1) == 0) {
        alg_op(72, 1, 0, 0);
        alg_op(72, 3, 2, 0);
        return 0;
    }
    let gx = alg_op(72, 1, 7, 0);
    let gy = alg_op(72, 1, 8, 0);
    if (gx > ax || gy > ay) {
        alg_op(72, 1, 2, 0);
        return 0;
    }
    let qx = ax - gx;
    let qy = ay - gy;
    alg_op(72, 1, 0, qx);
    alg_op(72, 3, 2, qy);
    alg_op(72, 3, 3, target);
    let maxs = (ax + 1) * (ay + 1) + 1;
    if (maxs < 400) { maxs = 400; }
    let steps = 0;
    let ok = 1;
    let done_zero = 0;
    let gi = -1;
    let gj = -1;
    let gx_scan = gx;
    while (gx_scan >= 0 && gi < 0) {
        let gy_scan = gy;
        while (gy_scan >= 0 && gi < 0) {
            if (alg_op(72, 2, 5, gx_scan * (gy + 1) + gy_scan + 1) != 0) {
                gi = gx_scan;
                gj = gy_scan;
            }
            gy_scan = gy_scan - 1;
        }
        gx_scan = gx_scan - 1;
    }
    if (gi < 0) {
        alg_op(72, 1, 2, 0);
        return 0;
    }
    let top_x = ax;
    while (done_zero == 0 && steps <= maxs && ok == 1) {
        let ri = -1;
        let rj = -1;
        let x = top_x;
        while (x >= 0 && ri < 0) {
            let y = ay;
            while (y >= 0 && ri < 0) {
                if (alg_op(72, 2, 7, x * (ay + 1) + y + 1) != 0) {
                    ri = x;
                    rj = y;
                }
                y = y - 1;
            }
            x = x - 1;
        }
        if (ri < 0) {
            done_zero = 1;
        } else {
            top_x = ri;
            if (ri < gi || rj < gj) {
                ok = 0;
            } else {
                alg_op(72, 1, 0, ri * (ay + 1) + rj + 1);
                if (alg_op(72, 4, 9, gi * (gy + 1) + gj + 1) == 0) {
                    ok = 0;
                } else {
                    let qi = ri - gi;
                    let qj = rj - gj;
                    alg_op(72, 4, 10, qi * (qy + 1) + qj + 1);
                    let a = 0;
                    while (a <= gx && ok == 1) {
                        let b = 0;
                        while (b <= gy && ok == 1) {
                            let gidx = a * (gy + 1) + b + 1;
                            if (alg_op(72, 2, 5, gidx) != 0) {
                                alg_op(72, 1, 0, (a + qi) * (ay + 1) + (b + qj) + 1);
                                if (alg_op(72, 4, 11, gidx) == 0) { ok = 0; }
                            }
                            b = b + 1;
                        }
                        a = a + 1;
                    }
                }
                steps = steps + 1;
            }
        }
    }
    if (ok == 0 || done_zero == 0) {
        alg_op(72, 1, 2, 0);
        return 0;
    }
    return 1;
}

fn sl_bp_normalize_quot_pair() {
    let nqx = alg_op(72, 1, 11, 0);
    let nqy = alg_op(72, 1, 12, 0);
    let dqx = alg_op(72, 1, 13, 0);
    let dqy = alg_op(72, 1, 14, 0);
    let all_int = 1;
    let gcd_s = "0";
    let len1 = (nqx + 1) * (nqy + 1);
    let i = 1;
    while (i <= len1 && all_int == 1) {
        let qn = alg_op(72, 2, 9, i);
        if (qn != 0) {
            if (alg_op(72, 2, 10, i) != 1) { all_int = 0; }
            else { gcd_s = nt_gcd(gcd_s, alg_op(72, 1, 26, qn)); }
        }
        i = i + 1;
    }
    let len2 = (dqx + 1) * (dqy + 1);
    i = 1;
    while (i <= len2 && all_int == 1) {
        let dn = alg_op(72, 2, 11, i);
        if (dn != 0) {
            if (alg_op(72, 2, 12, i) != 1) { all_int = 0; }
            else { gcd_s = nt_gcd(gcd_s, alg_op(72, 1, 26, dn)); }
        }
        i = i + 1;
    }
    if (all_int == 1 && nt_cmp(gcd_s, "0") != 0 && nt_cmp(gcd_s, "1") != 0) {
        let dsign = 1;
        let gi = -1;
        let xi = dqx;
        while (xi >= 0 && gi < 0) {
            let yj = dqy;
            while (yj >= 0 && gi < 0) {
                let v = alg_op(72, 2, 11, xi * (dqy + 1) + yj + 1);
                if (v != 0) {
                    gi = xi;
                    if (v < 0) { dsign = -1; }
                }
                yj = yj - 1;
            }
            xi = xi - 1;
        }
        if (alg_op(72, 1, 24, gcd_s) == 1) {
            let g_num = alg_op(72, 1, 25, gcd_s);
            if (dsign < 0) { g_num = 0 - g_num; }
            i = 1;
            while (i <= len1) {
                let qn = alg_op(72, 2, 9, i);
                if (qn != 0) {
                    alg_op(72, 1, 0, qn / g_num);
                    alg_op(72, 4, 5, i);
                }
                i = i + 1;
            }
            i = 1;
            while (i <= len2) {
                let dn = alg_op(72, 2, 11, i);
                if (dn != 0) {
                    alg_op(72, 1, 0, dn / g_num);
                    alg_op(72, 4, 6, i);
                }
                i = i + 1;
            }
        } else {
            i = 1;
            while (i <= len1) {
                let qn = alg_op(72, 2, 9, i);
                if (qn != 0) {
                    let qn1 = alg_op(72, 1, 25, nt_div(alg_op(72, 1, 26, qn), gcd_s));
                    if (dsign < 0) { qn1 = 0 - qn1; }
                    alg_op(72, 1, 0, qn1);
                    alg_op(72, 4, 5, i);
                }
                i = i + 1;
            }
            i = 1;
            while (i <= len2) {
                let dn = alg_op(72, 2, 11, i);
                if (dn != 0) {
                    let qn2 = alg_op(72, 1, 25, nt_div(alg_op(72, 1, 26, dn), gcd_s));
                    if (dsign < 0) { qn2 = 0 - qn2; }
                    alg_op(72, 1, 0, qn2);
                    alg_op(72, 4, 6, i);
                }
                i = i + 1;
            }
        }
    }
    return 1;
}

fn sl_bp_gcd_q() {
    alg_op(72, 1, 18, 0);
    sl_bp_clear_denoms(1);
    sl_bp_clear_denoms(2);
    alg_op(72, 1, 22, 1);
    alg_op(72, 1, 22, 2);
    if (alg_op(72, 1, 1, 0) == 0) {
        alg_op(72, 1, 19, 0);
        return 0;
    }
    let ax = alg_op(72, 1, 3, 0);
    let ay = alg_op(72, 1, 4, 0);
    let bx = alg_op(72, 1, 5, 0);
    let by = alg_op(72, 1, 6, 0);
    let a_zero = 0;
    if (ax == 0 && ay == 0 && alg_op(72, 2, 1, 1) == 0) { a_zero = 1; }
    let b_zero = 0;
    if (bx == 0 && by == 0 && alg_op(72, 2, 3, 1) == 0) { b_zero = 1; }
    if (a_zero == 1 && b_zero == 1) {
        alg_op(72, 1, 0, 0);
        alg_op(72, 3, 1, 0);
        alg_op(72, 1, 19, 0);
        return 0;
    }
    if (a_zero == 1 || b_zero == 1) {
        if (a_zero == 1) { alg_op(72, 3, 4, 2); }
        else { alg_op(72, 3, 4, 1); }
        sl_bp_g_monic();
        alg_op(72, 1, 19, 0);
        return 0;
    }
    let ca_off = 0;
    let ca_len = 0;
    let row = 0;
    if (ay == 0) {
        ca_off = alg_op(72, 5, 1, 1);
        alg_op(72, 1, 0, 1);
        alg_op(72, 5, 3, ca_off);
        ca_len = 1;
    } else {
        while (row <= ax && alg_op(72, 1, 1, 0) == 1) {
            let rl = sl_bp_row_to_bpy(1, row);
            let ro = alg_op(72, 5, 5, 1);
            if (rl > 0) {
                if (ca_len == 0) {
                    sl_bpy_prim(ro, rl);
                    ca_off = alg_op(72, 5, 5, 1);
                    ca_len = alg_op(72, 5, 5, 2);
                } else {
                    sl_bpy_gcd(ca_off, ca_len, ro, rl);
                    ca_off = alg_op(72, 5, 5, 1);
                    ca_len = alg_op(72, 5, 5, 2);
                }
            }
            row = row + 1;
        }
    }
    if (alg_op(72, 1, 1, 0) == 1 && ca_len > 0 && !(ca_len == 1 && alg_op(72, 5, 2, ca_off) == 1)) {
        row = 0;
        while (row <= ax && alg_op(72, 1, 1, 0) == 1) {
            let rl = sl_bp_row_to_bpy(1, row);
            let ro = alg_op(72, 5, 5, 1);
            if (rl > 0) {
                if (sl_bpy_exact_div(ro, rl, ca_off, ca_len) == 0) {
                    alg_op(72, 1, 2, 0);
                } else {
                    let qo = alg_op(72, 5, 5, 1);
                    let ql = alg_op(72, 5, 5, 2);
                    let j = 0;
                    while (j <= ay) {
                        let v = 0;
                        if (j < ql) { v = alg_op(72, 5, 2, qo + j); }
                        alg_op(72, 1, 0, v);
                        alg_op(72, 4, 1, row * (ay + 1) + j + 1);
                        j = j + 1;
                    }
                }
            }
            row = row + 1;
        }
        alg_op(72, 1, 22, 1);
    }
    let cb_off = 0;
    let cb_len = 0;
    row = 0;
    if (by == 0) {
        cb_off = alg_op(72, 5, 1, 1);
        alg_op(72, 1, 0, 1);
        alg_op(72, 5, 3, cb_off);
        cb_len = 1;
    } else {
        while (row <= bx && alg_op(72, 1, 1, 0) == 1) {
            let rl = sl_bp_row_to_bpy(2, row);
            let ro = alg_op(72, 5, 5, 1);
            if (rl > 0) {
                if (cb_len == 0) {
                    sl_bpy_prim(ro, rl);
                    cb_off = alg_op(72, 5, 5, 1);
                    cb_len = alg_op(72, 5, 5, 2);
                } else {
                    sl_bpy_gcd(cb_off, cb_len, ro, rl);
                    cb_off = alg_op(72, 5, 5, 1);
                    cb_len = alg_op(72, 5, 5, 2);
                }
            }
            row = row + 1;
        }
    }
    if (alg_op(72, 1, 1, 0) == 1 && cb_len > 0 && !(cb_len == 1 && alg_op(72, 5, 2, cb_off) == 1)) {
        row = 0;
        while (row <= bx && alg_op(72, 1, 1, 0) == 1) {
            let rl = sl_bp_row_to_bpy(2, row);
            let ro = alg_op(72, 5, 5, 1);
            if (rl > 0) {
                if (sl_bpy_exact_div(ro, rl, cb_off, cb_len) == 0) {
                    alg_op(72, 1, 2, 0);
                } else {
                    let qo = alg_op(72, 5, 5, 1);
                    let ql = alg_op(72, 5, 5, 2);
                    let j = 0;
                    while (j <= by) {
                        let v = 0;
                        if (j < ql) { v = alg_op(72, 5, 2, qo + j); }
                        alg_op(72, 1, 0, v);
                        alg_op(72, 4, 2, row * (by + 1) + j + 1);
                        j = j + 1;
                    }
                }
            }
            row = row + 1;
        }
        alg_op(72, 1, 22, 2);
    }
    if (alg_op(72, 1, 1, 0) == 0) {
        alg_op(72, 1, 19, 0);
        return 0;
    }
    sl_bpy_gcd(ca_off, ca_len, cb_off, cb_len);
    let cg_off = alg_op(72, 5, 5, 1);
    let cg_len = alg_op(72, 5, 5, 2);
    if (alg_op(72, 1, 1, 0) == 0) {
        alg_op(72, 1, 19, 0);
        return 0;
    }
    ax = alg_op(72, 1, 3, 0);
    ay = alg_op(72, 1, 4, 0);
    bx = alg_op(72, 1, 5, 0);
    by = alg_op(72, 1, 6, 0);
    if (ax == 0 || bx == 0) {
        sl_bp_set_g_from_bpy(cg_off, cg_len);
        alg_op(72, 1, 19, 0);
        sl_bp_q_div(1);
        if (alg_op(72, 1, 1, 0) == 1) { sl_bp_q_div(2); }
        if (alg_op(72, 1, 1, 0) == 1) { sl_bp_g_monic(); }
        return 0;
    }
    let la_len = sl_bp_row_to_bpy(1, ax);
    let la_off = alg_op(72, 5, 5, 1);
    let lb_len = sl_bp_row_to_bpy(2, bx);
    let lb_off = alg_op(72, 5, 5, 1);
    sl_bpy_gcd(la_off, la_len, lb_off, lb_len);
    let gamma_off = alg_op(72, 5, 5, 1);
    let gamma_len = alg_op(72, 5, 5, 2);
    if (alg_op(72, 1, 1, 0) == 0 || la_len == 0 || lb_len == 0 || gamma_len == 0) {
        alg_op(72, 1, 19, 0);
        alg_op(72, 1, 2, 0);
        return 0;
    }
    let min_ay = ay;
    if (by < min_ay) { min_ay = by; }
    let gamma_deg = gamma_len - 1;
    if (gamma_deg < 0) { gamma_deg = 0; }
    alg_op(72, 1, 10, min_ay + gamma_deg);
    let need = ax;
    if (bx > need) { need = bx; }
    need = need + 1;
    alg_op(72, 1, 20, 0);
    let crt_m_str = "1";
    let crt_gx = 1000000;
    let crt_gy = 1000000;
    alg_op(72, 5, 10, 0);
    alg_op(72, 5, 19, 0);
    let have_prev = 0;
    let small_thresh = 100000;
    let found = 0;
    let triv_one = 0;
    let nprimes = alg_op(72, 1, 15, 0);
    let pi = 1;
    let max_s = "999999999999999";
    let min_s = "-999999999999999";
    while (pi <= nprimes && found == 0 && triv_one == 0) {
        let p = alg_op(72, 1, 15, pi);
        let lca_lead = alg_op(72, 5, 2, la_off + la_len - 1);
        let lcb_lead = alg_op(72, 5, 2, lb_off + lb_len - 1);
        if (lca_lead % p != 0 && lcb_lead % p != 0) {
            let mod_ok = 1;
            let cur_ay = alg_op(72, 1, 4, 0);
            let cur_by = alg_op(72, 1, 6, 0);
            let cur_ax = alg_op(72, 1, 3, 0);
            let cur_bx = alg_op(72, 1, 5, 0);
            if (cur_ay == 0 && cur_by == 0) {
                alg_op(72, 6, 1, need);
                let xi = 0;
                while (xi < need) {
                    alg_op(72, 1, 0, xi + 1);
                    if (xi <= cur_ax) { alg_op(72, 6, 2, sl_bp_mod(alg_op(72, 2, 1, xi + 1), p)); }
                    if (xi <= cur_bx) { alg_op(72, 6, 4, sl_bp_mod(alg_op(72, 2, 3, xi + 1), p)); }
                    xi = xi + 1;
                }
                sl_ug_gcd_mod(need, p);
                let dg = need - 1;
                while (dg >= 0 && alg_op(72, 6, 12, dg + 1) == 0) { dg = dg - 1; }
                if (dg == 0) {
                    triv_one = 1;
                    mod_ok = 0;
                } else {
                    if (dg < 0) {
                        mod_ok = 0;
                    } else {
                        let g0 = sl_bp_mod(alg_op(72, 5, 2, gamma_off), p);
                        alg_op(72, 1, 0, dg);
                        alg_op(72, 3, 1, 0);
                        xi = 0;
                        while (xi <= dg) {
                            alg_op(72, 1, 0, sl_bp_mod(alg_op(72, 6, 12, xi + 1) * g0, p));
                            alg_op(72, 4, 3, xi + 1);
                            xi = xi + 1;
                        }
                        alg_op(72, 1, 23, 0);
                    }
                }
            } else {
                alg_op(72, 1, 2, 1);
                let sdg = sl_bp_sample_prime_gb(p, need, la_off, la_len, lb_off, lb_len, gamma_off, gamma_len);
                if (sdg < 0 || alg_op(72, 1, 1, 0) == 0) {
                    alg_op(72, 1, 2, 1);
                    mod_ok = 0;
                } else {
                    if (sdg == 0) {
                        triv_one = 1;
                        mod_ok = 0;
                    } else {
                        sl_bp_interpolate(need, p, sdg);
                    }
                }
            }
            if (mod_ok == 1 && triv_one == 0) {
                let gx = alg_op(72, 1, 7, 0);
                let gy = alg_op(72, 1, 8, 0);
                let is_smaller = 0;
                if (gx < crt_gx || (gx == crt_gx && gy < crt_gy)) { is_smaller = 1; }
                let is_equal = 0;
                if (gx == crt_gx && gy == crt_gy) { is_equal = 1; }
                if (is_smaller == 1) {
                    crt_gx = gx;
                    crt_gy = gy;
                    crt_m_str = alg_op(72, 1, 26, p);
                    have_prev = 0;
                    alg_op(72, 5, 19, 0);
                    alg_op(72, 5, 10, 0);
                    let ci = 1;
                    let tot_c = (crt_gx + 1) * (crt_gy + 1);
                    while (ci <= tot_c) {
                        alg_op(72, 5, 11, alg_op(72, 1, 26, alg_op(72, 2, 5, ci)));
                        ci = ci + 1;
                    }
                } else {
                    if (is_equal == 1) {
                        let p_str = alg_op(72, 1, 26, p);
                        let m_mod_p = alg_op(72, 1, 25, nt_mod(crt_m_str, p_str));
                        let inv = sl_bp_inv(m_mod_p, p);
                        let ci = 1;
                        let tot_c = (crt_gx + 1) * (crt_gy + 1);
                        while (ci <= tot_c) {
                            let cur_s = alg_op(72, 5, 12, ci);
                            let cp = alg_op(72, 1, 25, nt_mod(cur_s, p_str));
                            let kk = sl_bp_mod((alg_op(72, 2, 5, ci) - cp) * inv, p);
                            let nxt_s = nt_add(cur_s, nt_mul(crt_m_str, alg_op(72, 1, 26, kk)));
                            alg_op(72, 1, 0, ci);
                            alg_op(72, 5, 13, nxt_s);
                            ci = ci + 1;
                        }
                        crt_m_str = nt_mul(crt_m_str, p_str);
                    }
                }
                if (is_smaller == 1 || is_equal == 1) {
                    let half_m = nt_div(crt_m_str, "2");
                    alg_op(72, 5, 14, 0);
                    let fit = 1;
                    let all_small = 1;
                    let ci = 1;
                    let tlen = (crt_gx + 1) * (crt_gy + 1);
                    while (ci <= tlen && fit == 1) {
                        let vs = alg_op(72, 5, 12, ci);
                        if (nt_cmp(vs, half_m) > 0) { vs = nt_sub(vs, crt_m_str); }
                        if (nt_cmp(vs, max_s) > 0 || nt_cmp(vs, min_s) < 0) {
                            fit = 0;
                        } else {
                            let vnum = alg_op(72, 1, 25, vs);
                            if (sl_ap_abs(vnum) > small_thresh) { all_small = 0; }
                            alg_op(72, 5, 15, vnum);
                        }
                        ci = ci + 1;
                    }
                    let stable = 0;
                    if (fit == 1) {
                        if (have_prev == 1 && alg_op(72, 5, 17, tlen) == 1) {
                            stable = 1;
                        } else {
                            if (is_smaller == 1 && all_small == 1) { stable = 1; }
                            else { if (pi == nprimes) { stable = 1; } }
                        }
                        alg_op(72, 5, 18, 0);
                        have_prev = 1;
                    }
                    if (fit == 1 && stable == 1) {
                        alg_op(72, 1, 0, crt_gx);
                        alg_op(72, 3, 1, crt_gy);
                        ci = 1;
                        while (ci <= tlen) {
                            alg_op(72, 1, 0, alg_op(72, 5, 16, ci));
                            alg_op(72, 4, 3, ci);
                            ci = ci + 1;
                        }
                        alg_op(72, 1, 2, 1);
                        sl_bp_strip_g_content_x();
                        if (alg_op(72, 1, 1, 0) == 1) { sl_bp_mul_g_by_bpy(cg_off, cg_len); }
                        if (alg_op(72, 1, 1, 0) == 1) {
                            alg_op(72, 1, 19, 0);
                            sl_bp_q_div(1);
                            if (alg_op(72, 1, 1, 0) == 1) { sl_bp_q_div(2); }
                            if (alg_op(72, 1, 1, 0) == 1) {
                                sl_bp_g_monic();
                                if (alg_op(72, 1, 1, 0) == 1) { found = 1; }
                            }
                            if (found == 0) {
                                alg_op(72, 1, 21, 0);
                            }
                        }
                        alg_op(72, 1, 2, 1);
                    }
                }
            }
        }
        pi = pi + 1;
    }
    if (triv_one == 1) {
        alg_op(72, 1, 2, 1);
        sl_bp_set_g_from_bpy(cg_off, cg_len);
        alg_op(72, 1, 19, 0);
        sl_bp_q_div(1);
        if (alg_op(72, 1, 1, 0) == 1) { sl_bp_q_div(2); }
        if (alg_op(72, 1, 1, 0) == 1) { sl_bp_g_monic(); }
    } else {
        if (found == 0) {
            alg_op(72, 1, 19, 0);
            alg_op(72, 1, 2, 0);
        }
    }
    return 1;
}

fn sl_bp_q_mul() {
    let ax = alg_op(72, 1, 3, 0);
    let ay = alg_op(72, 1, 4, 0);
    let bx = alg_op(72, 1, 5, 0);
    let by = alg_op(72, 1, 6, 0);
    let hy = alg_op(72, 3, 8, 0);
    let ia = 0;
    while (ia <= ax && alg_op(72, 1, 1, 0) == 1) {
        let ja = 0;
        while (ja <= ay && alg_op(72, 1, 1, 0) == 1) {
            let aidx = ia * (ay + 1) + ja + 1;
            if (alg_op(72, 2, 1, aidx) != 0) {
                alg_op(72, 4, 12, aidx);
                let ib = 0;
                while (ib <= bx && alg_op(72, 1, 1, 0) == 1) {
                    let jb = 0;
                    while (jb <= by && alg_op(72, 1, 1, 0) == 1) {
                        let bidx = ib * (by + 1) + jb + 1;
                        if (alg_op(72, 2, 3, bidx) != 0) {
                            alg_op(72, 1, 0, (ia + ib) * (hy + 1) + (ja + jb) + 1);
                            alg_op(72, 4, 13, bidx);
                        }
                        jb = jb + 1;
                    }
                    ib = ib + 1;
                }
            }
            ja = ja + 1;
        }
        ia = ia + 1;
    }
    alg_op(72, 3, 9, 0);
    return 1;
}

fn sl_bp_q_monic() {
    let qx = alg_op(72, 1, 27, 0);
    let qy = alg_op(72, 1, 28, 0);
    let gi = -1;
    let gj = -1;
    let i = qx;
    while (i >= 0 && gi < 0) {
        let j = qy;
        while (j >= 0 && gi < 0) {
            if (alg_op(72, 2, 13, i * (qy + 1) + j + 1) != 0) {
                gi = i;
                gj = j;
            }
            j = j - 1;
        }
        i = i - 1;
    }
    if (gi >= 0) {
        alg_op(72, 4, 14, gi * (qy + 1) + gj + 1);
        i = 0;
        while (i <= qx && alg_op(72, 1, 1, 0) == 1) {
            let j = 0;
            while (j <= qy && alg_op(72, 1, 1, 0) == 1) {
                let idx = i * (qy + 1) + j + 1;
                if (alg_op(72, 2, 13, idx) != 0) {
                    alg_op(72, 4, 15, idx);
                }
                j = j + 1;
            }
            i = i + 1;
        }
    }
    return 1;
}

fn sl_ng_is_degen() {
    let ax = alg_op(72, 1, 3, 0);
    let bx = alg_op(72, 1, 5, 0);
    if (ax < alg_op(71, 5, 3, 1) || bx < alg_op(71, 5, 3, 2)) { return 1; }
    let ay = alg_op(72, 1, 4, 0);
    let pay = -1;
    let j = ay;
    while (j >= 0 && pay < 0) {
        if (alg_op(72, 2, 1, ax * (ay + 1) + j + 1) != 0) { pay = j; }
        j = j - 1;
    }
    if (pay < alg_op(71, 5, 3, 3)) { return 1; }
    let by = alg_op(72, 1, 6, 0);
    let pby = -1;
    j = by;
    while (j >= 0 && pby < 0) {
        if (alg_op(72, 2, 3, bx * (by + 1) + j + 1) != 0) { pby = j; }
        j = j - 1;
    }
    if (pby < alg_op(71, 5, 3, 4)) { return 1; }
    return 0;
}

fn sl_ng_store_bp_point(point, mode) {
    let mx = alg_op(71, 1, 3, 0);
    let my = alg_op(71, 1, 4, 0);
    let grid = alg_op(71, 1, 2, 0);
    let qx = alg_op(72, 1, 27, 0);
    let qy = alg_op(72, 1, 28, 0);
    let gx = alg_op(72, 1, 7, 0);
    let gy = alg_op(72, 1, 8, 0);
    let mi = 0;
    while (mi <= mx) {
        let mj = 0;
        while (mj <= my) {
            let mono = mi * (my + 1) + mj;
            let idx = mono * grid + point + 1;
            alg_op(72, 1, 0, idx);
            let src = 0;
            if (mode == 2 || mode == 3) {
                if (mi <= qx && mj <= qy) { src = mi * (qy + 1) + mj + 1; }
            } else {
                if (mi <= gx && mj <= gy) { src = 0 - (mi * (gy + 1) + mj + 1); }
            }
            alg_op(71, 5, 5, src);
            mj = mj + 1;
        }
        mi = mi + 1;
    }
    return 1;
}

fn sl_ng_prep_dgy() {
    let ay = alg_op(72, 1, 4, 0);
    let by = alg_op(72, 1, 6, 0);
    let dgy = ay;
    if (by < dgy) { dgy = by; }
    alg_op(72, 1, 10, dgy);
    return dgy;
}

fn sl_ng_run(mode) {
    if (alg_op(71, 5, 0, mode) == 0) { return 0; }
    let ex = alg_op(71, 1, 1, 0);
    let grid = alg_op(71, 1, 2, 0);
    let mx = alg_op(71, 1, 3, 0);
    let my = alg_op(71, 1, 4, 0);
    let mono_count = (mx + 1) * (my + 1);
    if (ex == 1) {
        alg_op(71, 5, 4, 2);
        let collected = 0;
        let min_gx = 1000000;
        let min_gy = 1000000;
        let coord = 1;
        let limit = grid * 6 + 32;
        let aborted = 0;
        while (coord <= limit && collected < grid && aborted == 0) {
            if (alg_op(71, 5, 1, coord) == 1 && sl_ng_is_degen() == 0) {
                sl_ng_prep_dgy();
                if (mode == 3) {
                    alg_op(72, 3, 4, 2);
                    sl_bp_q_div(1);
                    if (alg_op(72, 1, 1, 0) == 0) {
                        aborted = 1;
                    } else {
                        alg_op(72, 1, 0, coord);
                        alg_op(71, 5, 4, 1);
                        sl_ng_store_bp_point(collected, 3);
                        collected = collected + 1;
                    }
                } else {
                    sl_bp_gcd_q();
                    if (alg_op(72, 1, 1, 0) == 1) {
                        let gx = alg_op(72, 1, 7, 0);
                        let gy = alg_op(72, 1, 8, 0);
                        let is_less = 0;
                        if (gx < min_gx || (gx == min_gx && gy < min_gy)) { is_less = 1; }
                        let is_eq = 0;
                        if (gx == min_gx && gy == min_gy) { is_eq = 1; }
                        if (is_less == 1) {
                            min_gx = gx;
                            min_gy = gy;
                            alg_op(71, 5, 4, 0);
                            collected = 0;
                            is_eq = 1;
                        }
                        if (is_eq == 1) {
                            let pt_ok = 1;
                            if (mode == 2) {
                                sl_bp_q_mul();
                                sl_bp_q_div(1);
                                if (alg_op(72, 1, 1, 0) == 0) { pt_ok = 0; }
                            }
                            if (pt_ok == 1) {
                                alg_op(72, 1, 0, coord);
                                alg_op(71, 5, 4, 1);
                                sl_ng_store_bp_point(collected, mode);
                                collected = collected + 1;
                            }
                        }
                    }
                }
            }
            coord = coord + 1;
        }
        if (aborted == 1 || collected < grid) { alg_op(71, 1, 8, 0); }
    } else {
        let grid_ok = 0;
        let off = 0;
        while (off < 8 && grid_ok == 0) {
            let batch_ok = 1;
            let ref_gx = -1;
            let ref_gy = -1;
            let point = 0;
            while (point < grid && batch_ok == 1) {
                alg_op(72, 1, 0, off);
                if (alg_op(71, 5, 2, point) == 0 || sl_ng_is_degen() == 1) {
                    batch_ok = 0;
                } else {
                    sl_ng_prep_dgy();
                    if (mode == 3) {
                        alg_op(72, 3, 4, 2);
                        sl_bp_q_div(1);
                        if (alg_op(72, 1, 1, 0) == 0) { batch_ok = 0; }
                    } else {
                        sl_bp_gcd_q();
                        if (alg_op(72, 1, 1, 0) == 0) {
                            batch_ok = 0;
                        } else {
                            let gx = alg_op(72, 1, 7, 0);
                            let gy = alg_op(72, 1, 8, 0);
                            if (ref_gx < 0) {
                                ref_gx = gx;
                                ref_gy = gy;
                            } else {
                                if (gx != ref_gx || gy != ref_gy) { batch_ok = 0; }
                            }
                            if (batch_ok == 1 && mode == 2) {
                                sl_bp_q_mul();
                                sl_bp_q_div(1);
                                if (alg_op(72, 1, 1, 0) == 0) { batch_ok = 0; }
                            }
                        }
                    }
                    if (batch_ok == 1) {
                        sl_ng_store_bp_point(point, mode);
                    }
                }
                point = point + 1;
            }
            if (batch_ok == 1 && mode != 3) {
                alg_op(72, 1, 0, off + alg_op(71, 1, 9, 1) + 1);
                if (alg_op(71, 5, 2, 0) == 1 && sl_ng_is_degen() == 0) {
                    sl_ng_prep_dgy();
                    sl_bp_gcd_q();
                    if (alg_op(72, 1, 1, 0) == 1) {
                        let gx = alg_op(72, 1, 7, 0);
                        let gy = alg_op(72, 1, 8, 0);
                        if (gx < ref_gx || (gx == ref_gx && gy < ref_gy)) { batch_ok = 0; }
                    }
                }
            }
            if (batch_ok == 1) {
                grid_ok = 1;
                let d = 1;
                while (d <= ex) {
                    alg_op(71, 5, 4, 3);
                    let dm = alg_op(71, 1, 9, d);
                    let q = 1;
                    while (q <= dm) {
                        alg_op(72, 1, 0, q + off);
                        alg_op(71, 5, 4, 1);
                        q = q + 1;
                    }
                    d = d + 1;
                }
            }
            off = off + 1;
        }
        if (grid_ok == 0) { alg_op(71, 1, 8, 0); }
    }
    if (alg_op(71, 1, 7, 0) == 1) {
        let mono = 0;
        while (mono < mono_count && alg_op(71, 1, 7, 0) == 1) {
            sl_ng_interp_mono(mono);
            mono = mono + 1;
        }
    }
    return 1;
}

fn sl_ngf_collect(n, which) {
    if (n == 0) { return 0; }
    if (nk(n) == K_MUL) {
        sl_ngf_collect(na(n), which);
        sl_ngf_collect(nb(n), which);
        return 1;
    }
    if (nk(n) != K_NUM) {
        alg_op(72, 1, 0, n);
        alg_op(71, 6, 6, which);
    }
    return 1;
}

fn sl_ng_factor_gcd(p, q) {
    let fp = alg_op(71, 6, 5, p);
    if (fp == 0) { return 0; }
    let fq = alg_op(71, 6, 5, q);
    if (fq == 0) { return 0; }
    alg_op(71, 6, 6, 0);
    sl_ngf_collect(fp, 1);
    sl_ngf_collect(fq, 2);
    let na_len = alg_op(71, 6, 6, 3);
    let nb_len = alg_op(71, 6, 6, 4);
    let result = 0;
    let i = 1;
    while (i <= na_len) {
        alg_op(72, 1, 0, i);
        let fa = alg_op(71, 6, 6, 5);
        let j = 1;
        let found = 0;
        while (j <= nb_len && found == 0) {
            alg_op(72, 1, 0, j);
            if (alg_op(71, 6, 6, 7) == 0) {
                let fb = alg_op(71, 6, 6, 6);
                if (alg_op(6, fb, fa, 0) == 1) { found = j; }
            }
            j = j + 1;
        }
        if (found > 0) {
            alg_op(72, 1, 0, found);
            alg_op(71, 6, 6, 8);
            if (result == 0) { result = fa; }
            else { result = mkmul(result, fa); }
        }
        i = i + 1;
    }
    if (result == 0) { result = mknum(1, 1); }
    let sr = alg_op(7, 2, result, 0);
    if (sr != 0) { return sr; }
    return result;
}

fn sl_ng_verify_div(p, q, g) {
    if (g == 0) { return 0; }
    alg_op(71, 2, 4, p);
    alg_op(71, 4, 7, q);
    return alg_op(71, 6, 1, g);
}

fn sl_ng_gcd_exact(p, q) {
    alg_op(72, 1, 0, p);
    let sr = alg_op(71, 6, 0, q);
    if (sr != 0 && sl_ng_verify_div(p, q, sr) == 1) { return sr; }
    alg_op(72, 1, 0, q);
    if (alg_op(71, 6, 2, p) > 2) {
        let mv1 = alg_op(71, 6, 3, 1);
        let mv2 = alg_op(71, 6, 3, 2);
        alg_op(71, 4, 15, 0);
        alg_op(71, 4, 16, p);
        sl_ng_split_content(p, mv1, mv2);
        let cp = alg_op(71, 6, 7, 1);
        let p_prim = alg_op(71, 6, 7, 2);
        alg_op(71, 4, 15, 0);
        alg_op(71, 4, 16, q);
        sl_ng_split_content(q, mv1, mv2);
        let cq = alg_op(71, 6, 7, 1);
        let q_prim = alg_op(71, 6, 7, 2);
        let cg = 0;
        if (cp != 0 && cq != 0 && isone(cp) == 0 && isone(cq) == 0) {
            alg_op(72, 1, 0, cp);
            cg = alg_op(71, 6, 4, cq);
        }
        if (cg == 0) { cg = mknum(1, 1); }
        let g_prim = 0;
        alg_op(72, 1, 0, q_prim);
        if (alg_op(71, 6, 2, p_prim) <= 2) {
            alg_op(72, 1, 0, p_prim);
            g_prim = alg_op(71, 6, 4, q_prim);
        } else {
            alg_op(72, 1, 0, p_prim);
            let sr2 = alg_op(71, 6, 0, q_prim);
            if (sr2 != 0 && sl_ng_verify_div(p_prim, q_prim, sr2) == 1) {
                g_prim = sr2;
            }
            if (g_prim == 0) {
                alg_op(72, 1, 0, q_prim);
                if (alg_op(71, 6, 2, p_prim) > 2 && alg_op(71, 1, 7, 0) == 1) {
                    sl_ng_run(1);
                    if (alg_op(71, 1, 7, 0) == 1) {
                        let built = sl_ng_build_ast();
                        if (built != 0) {
                            let srb = alg_op(7, 2, built, 0);
                            if (srb != 0 && sl_ng_verify_div(p_prim, q_prim, srb) == 1) {
                                g_prim = srb;
                            }
                        }
                    }
                }
            }
        }
        if (g_prim != 0) {
            let comb = g_prim;
            if (isone(cg) == 0) {
                if (isone(g_prim) == 1) { comb = cg; }
                else { comb = mkmul(cg, g_prim); }
            }
            let exc = alg_op(7, 1, comb, 0);
            if (exc != 0) { comb = exc; }
            let src = alg_op(7, 2, comb, 0);
            if (src == 0) { src = comb; }
            if (sl_ng_verify_div(p, q, src) == 1) { return src; }
        }
    }
    let fg = sl_ng_factor_gcd(p, q);
    if (fg != 0 && sl_ng_verify_div(p, q, fg) == 1) { return fg; }
    return 0;
}

fn sl_sym_acc_power(p, xstr, cn, cd, sgn) {
    let cns = alg_op(73, 4, cn, 0);
    let j = 0;
    while (j <= p) {
        let fe = sym_faul_coef(p, j);
        let fns = alg_op(73, 4, nnum(fe), 0);
        let fd = nden(fe);
        let exp = p + 1 - j;
        let pw = alg_op(73, 5, xstr, exp);
        let tn = nt_mul(nt_mul(pw, cns), fns);
        if (sgn < 0) { tn = alg_op(73, 6, tn, 0); }
        alg_op(73, 2, tn, cd * fd);
        j = j + 1;
    }
    return 1;
}

fn sl_sym_acc_power_bounds(p, b, e, cn, cd) {
    let sgn = 1;
    if (p % 2 == 1) { sgn = -1; }
    let es = alg_op(73, 4, e, 0);
    if (b >= 0) {
        sl_sym_acc_power(p, es, cn, cd, 1);
        if (b > 0) {
            sl_sym_acc_power(p, alg_op(73, 4, b - 1, 0), cn, cd, -1);
        }
    } else {
        let m1 = alg_op(73, 4, 0 - b, 0);
        if (e < 0) {
            sl_sym_acc_power(p, m1, cn, cd, sgn);
            sl_sym_acc_power(p, alg_op(73, 4, 0 - e - 1, 0), cn, cd, 0 - sgn);
        } else {
            sl_sym_acc_power(p, m1, cn, cd, sgn);
            sl_sym_acc_power(p, es, cn, cd, 1);
        }
    }
    return 1;
}

fn sl_symsum_numeric(e, b, en) {
    if (nk(b) != K_NUM || nk(en) != K_NUM || nden(b) != 1 || nden(en) != 1) { return 0; }
    if (sym_prep(e, alg_op(73, 7, 0, 0)) == 0) { return 0; }
    let d = sym_deg();
    if (d > 16) { return 0; }
    let k = 0;
    while (k <= d) {
        let c = sym_coef(k);
        if (iszero(c) == 0 && nk(c) != K_NUM) { return 0; }
        k = k + 1;
    }
    let bv = alg_op(73, 8, nnum(b), 0);
    let ev = alg_op(73, 8, nnum(en), 0);
    alg_op(73, 1, 0, 0);
    k = 0;
    while (k <= d) {
        let c = sym_coef(k);
        if (iszero(c) == 0) {
            let cn = nnum(c);
            let cd = nden(c);
            if (k == 0) {
                let tn = nt_mul(alg_op(73, 4, cn, 0), alg_op(73, 4, ev - bv + 1, 0));
                alg_op(73, 2, tn, alg_op(73, 4, cd, 0));
            } else {
                sl_sym_acc_power_bounds(k, bv, ev, cn, cd);
            }
        }
        k = k + 1;
    }
    return alg_op(73, 3, 0, 0);
}

fn sl_symsum_mixed(e, b, en) {
    if (nk(b) != K_NUM || nk(en) != K_NUM || nden(b) != 1 || nden(en) != 1) { return 0; }
    if (sym_prep(e, alg_op(73, 7, 0, 0)) == 0) { return 0; }
    let d = sym_deg();
    if (d > 16) { return 0; }
    let bv = alg_op(73, 8, nnum(b), 0);
    let ev = alg_op(73, 8, nnum(en), 0);
    let total = mknum(0, 1);
    let k = 0;
    while (k <= d) {
        let c = sym_coef(k);
        if (iszero(c) == 0) {
            let val = 0;
            if (k == 0) {
                val = mknum(ev - bv + 1, 1);
            } else {
                alg_op(73, 1, 0, 0);
                sl_sym_acc_power_bounds(k, bv, ev, 1, 1);
                val = alg_op(73, 3, 0, 0);
            }
            if (val == 0) { return 0; }
            total = mkadd(total, mkmul(c, val));
        }
        k = k + 1;
    }
    return total;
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
    if (op == 17) { return sl_gamma_float(a); }
    if (op == 18) { return sl_psi_float(a, b); }
    if (op == 19) { return sl_gamma_complex(a, b); }
    if (op == 20) { return sl_fold_gamma_nodes(a); }
    if (op == 21) { return sl_specfunc_eval_float(a, b); }
    if (op == 22) { return sl_frn_walk(a); }
    if (op == 23) { return sl_df_end_sing(a, b, c); }
    if (op == 24) { return sl_df_pole_diverges(a, b, c); }
    if (op == 25) { return sl_df_guard(a, b, c); }
    if (op == 26) { return sl_df_periodic_ok(b, c); }
    if (op == 27) { return sl_approx_int_gk(a, b, c); }
    if (op == 28) { return sl_rn_gauss(a, b, c); }
    if (op == 29) { return sl_rmp_add(a, b, c); }
    if (op == 30) { return sl_rmp_mul(a, b); }
    if (op == 31) { return sl_rmp_pow(a, b); }
    if (op == 32) { return sl_sys_eq_nonlin(a); }
    if (op == 33) { return sl_sys_has_neg_pow(a); }
    if (op == 34) { return sl_solve_needs_expand(a); }
    if (op == 35) { return sl_sys_has_unknown(a); }
    if (op == 36) { return sl_sys_is_poly_mode(a, b); }
    if (op == 37) { return sl_sys_has_top_high_pow(a, b); }
    if (op == 38) { return sl_sys_is_poly_or_surd_sum(a); }
    if (op == 39) { return sl_sys_iso(a, b); }
    if (op == 40) { return sl_sys_iso_tier(a, b, c); }
    if (op == 41) { return sl_sys_sylvester_res(a, b, c); }
    if (op == 42) { return sl_solve_merge(a, b); }
    if (op == 43) { return sl_ng_interp_mono(a); }
    if (op == 44) { return sl_ng_build_ast(); }
    if (op == 45) { return sl_ng_split_content(a, b, c); }
    if (op == 46) { return sl_bp_gcd_q(); }
    if (op == 47) { return sl_bp_q_div(a); }
    if (op == 48) { return sl_bp_normalize_quot_pair(); }
    if (op == 49) { return sl_bp_q_mul(); }
    if (op == 50) { return sl_bp_q_monic(); }
    if (op == 51) { return sl_ng_run(a); }
    if (op == 52) { return sl_ng_gcd_exact(a, b); }
    if (op == 53) { return sl_symsum_numeric(a, b, c); }
    if (op == 54) { return sl_symsum_mixed(a, b, c); }
    if (op == 55) { return sl_sys_lin_coef(a, b); }
    if (op == 56) { return sl_gb_walk_sum(a); }
    if (op == 57) { return sl_det_big(a, b); }
    if (op == 58) { return sl_mf_dispatch(a, b, c); }
    if (op == 59) { return sl_ro_make(a, b); }
    if (op == 60) { return sl_ro_pow(a, b); }
    if (op == 61) { return sl_ro_sign(a); }
    if (op == 62) { return sl_ro_approx(a, b); }
    if (op == 63) { return sl_ro_cmp_atoms(a, b); }
    if (op == 64) { return sl_ro_subst_approx_walk(a); }
    if (op == 65) { return sl_diff_expr(a, b); }
    if (op == 66) { return sl_combine_powers_entry(a, b); }
    if (op == 67) { return sl_det_nxn(a); }
    if (op == 68) { return sl_alg_cont_op(a, b, c); }
    if (op == 69) { return sl_surd_power(a, b); }
    if (op == 70) { return sl_cx_real_sign_iv(a); }
    if (op == 71) { return sl_mk_bf_op(a, b, c); }
    if (op == 72) { return sl_sign_rec(a); }
    if (op == 73) { return sl_sg_is_out_of_unit(a); }
    if (op == 74) { return sl_w3b_aux(a, b, c); }
    if (op == 75) { return sl_psi_complex(a, b, c); }
    return 0;
}

# ---- rootOf exact algebraic number & Q[alpha]/(P(alpha)) engine ---------

fn ro_mark() { return nt_modmul(0, 0, -1); }
fn ro_rel(m) { return nt_modmul(m, 0, -2); }
fn ro_pnew(sz) { return nt_modmul(sz, 0, -3); }
fn ro_plen_get(p) { return nt_modmul(p, 0, -4); }
fn ro_pn_get(p, i) { return nt_modmul(p, i, -5); }
fn ro_pd_get(p, i) { return nt_modmul(p, i, -6); }

fn ro_pset(p, i, vn, vd) {
    nt_modmul(vn, vd, -7);
    return nt_modmul(p, i, -8);
}

fn ro_ptrim(p) { return nt_modmul(p, 0, -9); }

fn sl_ro_pcopy(p) {
    let len = ro_plen_get(p);
    let out = ro_pnew(len);
    let i = 0;
    while (i < len) {
        ro_pset(out, i, ro_pn_get(p, i), ro_pd_get(p, i));
        i = i + 1;
    }
    return out;
}

fn sl_ro_pp_pos(p) {
    let d = ro_ptrim(p);
    if (d < 0) { return p; }
    let g = "0";
    let i = 0;
    while (i <= d) {
        let ci = ro_pn_get(p, i);
        if (nt_cmp(ci, "0") != 0) {
            g = nt_gcd(g, nt_abs(ci));
        }
        i = i + 1;
    }
    if (nt_cmp(g, "1") > 0) {
        i = 0;
        while (i <= d) {
            ro_pset(p, i, nt_div(ro_pn_get(p, i), g), "1");
            i = i + 1;
        }
    }
    return p;
}

fn sl_ro_primitive_z(p) {
    let d = ro_ptrim(p);
    if (d < 0) { return 0; }
    let lcm_d = "1";
    let i = 0;
    while (i <= d) {
        let di = ro_pd_get(p, i);
        if (nt_cmp(di, "1") != 0) {
            lcm_d = nt_mul(nt_div(lcm_d, nt_gcd(lcm_d, di)), di);
        }
        i = i + 1;
    }
    let pz = ro_pnew(d + 1);
    let g = "0";
    i = 0;
    while (i <= d) {
        let num = nt_mul(ro_pn_get(p, i), nt_div(lcm_d, ro_pd_get(p, i)));
        ro_pset(pz, i, num, "1");
        if (nt_cmp(num, "0") != 0) {
            g = nt_gcd(g, nt_abs(num));
        }
        i = i + 1;
    }
    let flip = 0;
    if (nt_cmp(ro_pn_get(pz, d), "0") < 0) { flip = 1; }
    if (nt_cmp(g, "1") > 0 || flip == 1) {
        i = 0;
        while (i <= d) {
            let v = ro_pn_get(pz, i);
            if (nt_cmp(g, "1") > 0) { v = nt_div(v, g); }
            if (flip == 1) { v = nt_sub("0", v); }
            ro_pset(pz, i, v, "1");
            i = i + 1;
        }
    }
    return pz;
}

fn sl_ro_zderiv_pp(pz) {
    let d = ro_ptrim(pz);
    if (d <= 0) {
        let z = ro_pnew(1);
        return z;
    }
    let dp = ro_pnew(d);
    let j = 1;
    while (j <= d) {
        let c = nt_mul(alg_op(63, 8, j, 0), ro_pn_get(pz, j));
        ro_pset(dp, j - 1, c, "1");
        j = j + 1;
    }
    return sl_ro_pp_pos(dp);
}

fn sl_ro_prem_pos(a, b) {
    let db = ro_ptrim(b);
    let rem = sl_ro_pcopy(a);
    if (db < 0) { return rem; }
    if (db == 0) {
        let z = ro_pnew(1);
        return z;
    }
    let lb = ro_pn_get(b, db);
    let abs_b = nt_abs(lb);
    let b_neg = 0;
    if (nt_cmp(lb, "0") < 0) { b_neg = 1; }
    let dr = ro_ptrim(rem);
    while (dr >= db) {
        let r_lc = ro_pn_get(rem, dr);
        let g = nt_gcd(nt_abs(r_lc), abs_b);
        let mult_pos = nt_div(abs_b, g);
        let q_fac = nt_div(r_lc, g);
        if (b_neg == 1) { q_fac = nt_sub("0", q_fac); }
        let sh = dr - db;
        let i = 0;
        while (i < dr) {
            let tr = nt_mul(mult_pos, ro_pn_get(rem, i));
            if (i >= sh) {
                tr = nt_sub(tr, nt_mul(q_fac, ro_pn_get(b, i - sh)));
            }
            ro_pset(rem, i, tr, "1");
            i = i + 1;
        }
        ro_pset(rem, dr, "0", "1");
        sl_ro_pp_pos(rem);
        dr = ro_ptrim(rem);
    }
    return rem;
}

fn sl_ro_sturm_build(pz) {
    let d = ro_ptrim(pz);
    let meta = ro_pnew(d + 3);
    let s0 = sl_ro_pcopy(pz);
    ro_pset(meta, 1, alg_op(63, 8, s0, 0), "1");
    if (d <= 0) {
        ro_pset(meta, 0, "1", "1");
        return meta;
    }
    let s1 = sl_ro_zderiv_pp(s0);
    if (ro_ptrim(s1) < 0) {
        ro_pset(meta, 0, "1", "1");
        return meta;
    }
    ro_pset(meta, 2, alg_op(63, 8, s1, 0), "1");
    let cnt = 2;
    let sprev = s0;
    let scur = s1;
    while (ro_ptrim(scur) >= 1) {
        let rem = sl_ro_prem_pos(sprev, scur);
        let dr = ro_ptrim(rem);
        if (dr < 0) {
            ro_pset(meta, 0, alg_op(63, 8, cnt, 0), "1");
            return meta;
        }
        let k = 0;
        while (k <= dr) {
            ro_pset(rem, k, nt_sub("0", ro_pn_get(rem, k)), "1");
            k = k + 1;
        }
        sl_ro_pp_pos(rem);
        cnt = cnt + 1;
        ro_pset(meta, cnt, alg_op(63, 8, rem, 0), "1");
        sprev = scur;
        scur = rem;
    }
    ro_pset(meta, 0, alg_op(63, 8, cnt, 0), "1");
    return meta;
}

fn sl_ro_sturm_var_inf(meta, sgn_inf) {
    let cnt = ro_pn_get(meta, 0) + 0;
    let v = 0;
    let prev = 0;
    let i = 1;
    while (i <= cnt) {
        let sp = ro_pn_get(meta, i) + 0;
        let d = ro_ptrim(sp);
        if (d >= 0) {
            let s = nt_cmp(ro_pn_get(sp, d), "0");
            if (sgn_inf < 0 && (d % 2) == 1) { s = 0 - s; }
            if (s != 0) {
                if (prev != 0 && s != prev) { v = v + 1; }
                prev = s;
            }
        }
        i = i + 1;
    }
    return v;
}

fn sl_ro_poly_eval_rat_sgn(p, pn, pd) {
    let d = ro_ptrim(p);
    if (d < 0) { return 0; }
    if (nt_cmp(pn, "0") == 0) {
        return nt_cmp(ro_pn_get(p, 0), "0");
    }
    if (nt_cmp(pd, "1") == 0) {
        let acc = ro_pn_get(p, d);
        let j = d - 1;
        while (j >= 0) {
            acc = nt_add(nt_mul(acc, pn), ro_pn_get(p, j));
            j = j - 1;
        }
        return nt_cmp(acc, "0");
    }
    let acc2 = ro_pn_get(p, d);
    let qpow = "1";
    let j2 = d - 1;
    while (j2 >= 0) {
        qpow = nt_mul(qpow, pd);
        acc2 = nt_add(nt_mul(acc2, pn), nt_mul(ro_pn_get(p, j2), qpow));
        j2 = j2 - 1;
    }
    return nt_cmp(acc2, "0");
}

fn sl_ro_sturm_var_rat(meta, pn, pd) {
    let cnt = ro_pn_get(meta, 0) + 0;
    let v = 0;
    let prev = 0;
    let i = 1;
    while (i <= cnt) {
        let sp = ro_pn_get(meta, i) + 0;
        let s = sl_ro_poly_eval_rat_sgn(sp, pn, pd);
        if (s != 0) {
            if (prev != 0 && s != prev) { v = v + 1; }
            prev = s;
        }
        i = i + 1;
    }
    return v;
}

fn sl_ro_count_le(meta, vinf, pn, pd) {
    return vinf - sl_ro_sturm_var_rat(meta, pn, pd);
}

fn sl_ro_bound_pow2(meta, vinf, r_real) {
    let bnd = "1";
    let guard = 0;
    while (guard < 1200 && (sl_ro_count_le(meta, vinf, nt_sub("0", bnd), "1") > 0 || sl_ro_count_le(meta, vinf, bnd, "1") < r_real)) {
        bnd = nt_mul("2", bnd);
        guard = guard + 1;
    }
    return bnd;
}

fn sl_ro_cmp_sqfree_roots(m1, vinf1, r1, k1, m2, vinf2, k2) {
    let bnd = sl_ro_bound_pow2(m1, vinf1, r1);
    let ln = nt_sub("0", bnd);
    let un = bnd;
    let den = "1";
    let step = 0;
    while (step < 1200) {
        if (sl_ro_count_le(m2, vinf2, un, den) < k2) { return -1; }
        if (sl_ro_count_le(m2, vinf2, ln, den) >= k2) { return 1; }
        let mn = nt_add(ln, un);
        ln = nt_mul("2", ln);
        un = nt_mul("2", un);
        den = nt_mul("2", den);
        if (sl_ro_count_le(m1, vinf1, mn, den) >= k1) {
            un = mn;
        } else {
            ln = mn;
        }
        step = step + 1;
    }
    return 0;
}

fn sl_ro_upoly_add(a, b, sign_b) {
    let la = ro_plen_get(a);
    let lb = ro_plen_get(b);
    let mx = la;
    if (lb > mx) { mx = lb; }
    let out = ro_pnew(mx);
    let i = 0;
    while (i < mx) {
        let an = "0";
        let ad = "1";
        if (i < la) { an = ro_pn_get(a, i); ad = ro_pd_get(a, i); }
        let bn = "0";
        let bd = "1";
        if (i < lb) { bn = ro_pn_get(b, i); bd = ro_pd_get(b, i); }
        if (sign_b < 0 && nt_cmp(bn, "0") != 0) { bn = nt_sub("0", bn); }
        let rn = nt_add(nt_mul(an, bd), nt_mul(bn, ad));
        let rd = nt_mul(ad, bd);
        ro_pset(out, i, rn, rd);
        i = i + 1;
    }
    ro_ptrim(out);
    return out;
}

fn sl_ro_upoly_mul_raw(a, b) {
    let da = ro_ptrim(a);
    let db = ro_ptrim(b);
    if (da < 0 || db < 0) { return ro_pnew(1); }
    let out = ro_pnew(da + db + 1);
    let i = 0;
    while (i <= da) {
        let an = ro_pn_get(a, i);
        if (nt_cmp(an, "0") != 0) {
            let ad = ro_pd_get(a, i);
            let j = 0;
            while (j <= db) {
                let bn = ro_pn_get(b, j);
                if (nt_cmp(bn, "0") != 0) {
                    let bd = ro_pd_get(b, j);
                    let pn = nt_mul(an, bn);
                    let pd = nt_mul(ad, bd);
                    let on = ro_pn_get(out, i + j);
                    let od = ro_pd_get(out, i + j);
                    ro_pset(out, i + j, nt_add(nt_mul(on, pd), nt_mul(pn, od)), nt_mul(od, pd));
                }
                j = j + 1;
            }
        }
        i = i + 1;
    }
    ro_ptrim(out);
    return out;
}

fn sl_ro_upoly_divrem(a, b, q_out) {
    let rem = sl_ro_pcopy(a);
    let db = ro_ptrim(b);
    if (db < 0) { return rem; }
    let lbn = ro_pn_get(b, db);
    let lbd = ro_pd_get(b, db);
    let dr = ro_ptrim(rem);
    while (dr >= db) {
        let rn0 = ro_pn_get(rem, dr);
        let rd0 = ro_pd_get(rem, dr);
        let fn_s = nt_mul(rn0, lbd);
        let fd_s = nt_mul(rd0, lbn);
        let sh = dr - db;
        if (q_out > 0) {
            ro_pset(q_out, sh, fn_s, fd_s);
            fn_s = ro_pn_get(q_out, sh);
            fd_s = ro_pd_get(q_out, sh);
        }
        let i = 0;
        while (i < db) {
            let bi_n = ro_pn_get(b, i);
            if (nt_cmp(bi_n, "0") != 0) {
                let bi_d = ro_pd_get(b, i);
                let pn = nt_mul(fn_s, bi_n);
                let pd = nt_mul(fd_s, bi_d);
                let cur_n = ro_pn_get(rem, i + sh);
                let cur_d = ro_pd_get(rem, i + sh);
                ro_pset(rem, i + sh, nt_sub(nt_mul(cur_n, pd), nt_mul(pn, cur_d)), nt_mul(cur_d, pd));
            }
            i = i + 1;
        }
        ro_pset(rem, dr, "0", "1");
        dr = ro_ptrim(rem);
    }
    if (q_out > 0) { ro_ptrim(q_out); }
    return rem;
}

fn sl_ro_upoly_mul_mod(a, b, pmod) {
    let prod = sl_ro_upoly_mul_raw(a, b);
    return sl_ro_upoly_divrem(prod, pmod, 0);
}

fn sl_ro_upoly_gcd(a, b) {
    let x = sl_ro_pcopy(a);
    let y = sl_ro_pcopy(b);
    while (ro_ptrim(y) >= 0) {
        let r = sl_ro_upoly_divrem(x, y, 0);
        x = y;
        y = r;
    }
    return sl_ro_primitive_z(x);
}

fn sl_ro_big_sqfree_factors(pz) {
    let d0 = ro_ptrim(pz);
    if (d0 <= 0) { return 0; }
    let f_cur = sl_ro_pcopy(pz);
    let dp = sl_ro_zderiv_pp(f_cur);
    let g = sl_ro_upoly_gcd(f_cur, dp);
    let dg = ro_ptrim(g);
    if (dg <= 0) {
        let mpid0 = ro_pnew(1);
        ro_pset(mpid0, 0, "1", "1");
        sl_ro_pcopy(pz);
        return 1;
    }
    let u_q = ro_pnew(d0 - dg + 1);
    sl_ro_upoly_divrem(f_cur, g, u_q);
    let u = sl_ro_primitive_z(u_q);
    let tmp_f = ro_pnew(d0 + 1);
    let tmp_m = ro_pnew(d0 + 1);
    let cnt = 0;
    let mult = 1;
    while (ro_ptrim(u) >= 1) {
        let h = sl_ro_upoly_gcd(u, g);
        let du = ro_ptrim(u);
        let dh = ro_ptrim(h);
        if (du > dh) {
            let dm_q = ro_pnew(du - dh + 1);
            sl_ro_upoly_divrem(u, h, dm_q);
            let dm = sl_ro_primitive_z(dm_q);
            ro_pset(tmp_f, cnt, alg_op(63, 8, dm, 0), "1");
            ro_pset(tmp_m, cnt, alg_op(63, 8, mult, 0), "1");
            cnt = cnt + 1;
        }
        u = h;
        let dg_cur = ro_ptrim(g);
        if (dh >= 1 && dg_cur >= dh) {
            let ng_q = ro_pnew(dg_cur - dh + 1);
            sl_ro_upoly_divrem(g, h, ng_q);
            g = sl_ro_primitive_z(ng_q);
        }
        mult = mult + 1;
    }
    if (cnt <= 0) { return 0; }
    let mpid = ro_pnew(cnt);
    let i = 0;
    while (i < cnt) {
        ro_pset(mpid, i, ro_pn_get(tmp_m, i), "1");
        i = i + 1;
    }
    i = 0;
    while (i < cnt) {
        sl_ro_pcopy(ro_pn_get(tmp_f, i) + 0);
        i = i + 1;
    }
    return cnt;
}

fn sl_ro_upoly_inv(b_poly, p_poly) {
    let r0 = sl_ro_pcopy(p_poly);
    let r1 = sl_ro_upoly_divrem(b_poly, p_poly, 0);
    if (ro_ptrim(r1) < 0) { return 0; }
    let t0 = ro_pnew(1);
    let t1 = ro_pnew(1);
    ro_pset(t1, 0, "1", "1");
    while (ro_ptrim(r1) > 0) {
        let d0 = ro_ptrim(r0);
        let d1 = ro_ptrim(r1);
        let q = ro_pnew(d0 - d1 + 1);
        let r2 = sl_ro_upoly_divrem(r0, r1, q);
        if (ro_ptrim(r2) < 0) { return -1; }
        let qt1 = sl_ro_upoly_mul_mod(q, t1, p_poly);
        let t2 = sl_ro_upoly_divrem(sl_ro_upoly_add(t0, qt1, -1), p_poly, 0);
        r0 = r1;
        r1 = r2;
        t0 = t1;
        t1 = t2;
    }
    if (ro_ptrim(r1) != 0) { return -1; }
    let cn = ro_pn_get(r1, 0);
    let cd = ro_pd_get(r1, 0);
    let dt = ro_ptrim(t1);
    let out = ro_pnew(dt + 1);
    let i = 0;
    while (i <= dt) {
        ro_pset(out, i, nt_mul(ro_pn_get(t1, i), cd), nt_mul(ro_pd_get(t1, i), cn));
        i = i + 1;
    }
    ro_ptrim(out);
    return out;
}

fn sl_ro_upoly_pow_mod(base_in, exp_in, p_poly) {
    let base_p = base_in;
    let e = exp_in;
    if (e == 0) {
        let u0 = ro_pnew(1);
        ro_pset(u0, 0, "1", "1");
        return u0;
    }
    if (e < 0) {
        base_p = sl_ro_upoly_inv(base_p, p_poly);
        if (base_p <= 0) { return base_p; }
        e = 0 - e;
    } else {
        base_p = sl_ro_upoly_divrem(base_p, p_poly, 0);
    }
    let acc = ro_pnew(1);
    ro_pset(acc, 0, "1", "1");
    while (e > 0) {
        if ((e % 2) == 1) {
            acc = sl_ro_upoly_mul_mod(acc, base_p, p_poly);
        }
        e = (e - (e % 2)) / 2;
        if (e > 0) {
            base_p = sl_ro_upoly_mul_mod(base_p, base_p, p_poly);
        }
    }
    return acc;
}

fn sl_ro_pow(ro_node, exp_int) {
    if (ro_node == 0 || nk(ro_node) != K_ROOTOF) { return 0; }
    let mark = ro_mark();
    let p_poly = nt_modmul(na(ro_node), 0, -14);
    let n = ro_ptrim(p_poly);
    let base_p = 0;
    let e = exp_int;
    if (e >= 0) {
        base_p = ro_pnew(2);
        ro_pset(base_p, 1, "1", "1");
    } else {
        base_p = ro_pnew(n);
        let a0 = ro_pn_get(p_poly, 0);
        let j = 0;
        while (j < n) {
            ro_pset(base_p, j, nt_sub("0", ro_pn_get(p_poly, j + 1)), a0);
            j = j + 1;
        }
        ro_ptrim(base_p);
        e = 0 - e;
    }
    let res_p = sl_ro_upoly_pow_mod(base_p, e, p_poly);
    let ast = 0;
    if (res_p > 0) {
        ast = nt_modmul(res_p, ro_node, -15);
    }
    ro_rel(mark);
    return ast;
}

fn sl_ro_find_unique(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_ROOTOF) { return n; }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_PSI) {
        let r1 = sl_ro_find_unique(na(n));
        if (r1 == -1) { return -1; }
        let r2 = sl_ro_find_unique(nb(n));
        if (r2 == -1) { return -1; }
        if (r1 == 0) { return r2; }
        if (r2 == 0) { return r1; }
        if (same(r1, r2) == 1) { return r1; }
        return -1;
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN || k == K_SGN || k == K_APPROX) {
        return sl_ro_find_unique(na(n));
    }
    return 0;
}

fn sl_ro_ast_to_modpoly(node, alpha, p_poly) {
    if (node == 0) { return 0; }
    if (same(node, alpha) == 1) {
        let px = ro_pnew(2);
        ro_pset(px, 1, "1", "1");
        return px;
    }
    if (nt_modmul(node, 0, -10) == 1) {
        let rd = nt_modmul(0, 0, -11);
        let rn = nt_modmul(0, 0, -11);
        let pc = ro_pnew(1);
        ro_pset(pc, 0, rn, rd);
        return pc;
    }
    let k = nk(node);
    if (k == K_ADD) {
        let pa = sl_ro_ast_to_modpoly(na(node), alpha, p_poly);
        if (pa <= 0) { return pa; }
        let pb = sl_ro_ast_to_modpoly(nb(node), alpha, p_poly);
        if (pb <= 0) { return pb; }
        return sl_ro_upoly_divrem(sl_ro_upoly_add(pa, pb, 1), p_poly, 0);
    }
    if (k == K_MUL) {
        let ma = sl_ro_ast_to_modpoly(na(node), alpha, p_poly);
        if (ma <= 0) { return ma; }
        let mb = sl_ro_ast_to_modpoly(nb(node), alpha, p_poly);
        if (mb <= 0) { return mb; }
        return sl_ro_upoly_mul_mod(ma, mb, p_poly);
    }
    if (k == K_POW && nden(node) == 1) {
        let bp = sl_ro_ast_to_modpoly(na(node), alpha, p_poly);
        if (bp <= 0) { return bp; }
        let e = nnum(node);
        if (e == 0 && ro_ptrim(bp) < 0) { return -2; }
        let pp = sl_ro_upoly_pow_mod(bp, e, p_poly);
        if (pp == 0) { return -2; }
        if (pp < 0) { return 0; }
        return pp;
    }
    return 0;
}

fn sl_ro_den_rationalize(den) {
    let alpha = sl_ro_find_unique(den);
    if (alpha <= 0) { return 0; }
    let mark = ro_mark();
    let p_poly = nt_modmul(na(alpha), 0, -14);
    let b_poly = sl_ro_ast_to_modpoly(den, alpha, p_poly);
    if (b_poly == -2) {
        ro_rel(mark);
        return alg_op(5, 0, 0, 0);
    }
    if (b_poly <= 0) {
        ro_rel(mark);
        return 0;
    }
    if (ro_ptrim(b_poly) < 0) {
        ro_rel(mark);
        return alg_op(5, 0, 0, 0);
    }
    let inv_p = sl_ro_upoly_inv(b_poly, p_poly);
    let out = 0;
    if (inv_p > 0) {
        out = nt_modmul(inv_p, alpha, -15);
    }
    ro_rel(mark);
    return out;
}

fn sl_ro_sign(ro_node) {
    if (ro_node == 0 || nk(ro_node) != K_ROOTOF) { return 4; }
    let k = nnum(ro_node);
    let r_real = nden(ro_node);
    if (k > r_real) { return 5; }
    let mark = ro_mark();
    let pz = nt_modmul(na(ro_node), 0, -14);
    let meta = sl_ro_sturm_build(pz);
    let vinf = sl_ro_sturm_var_inf(meta, -1);
    let r_neg = sl_ro_count_le(meta, vinf, "0", "1");
    ro_rel(mark);
    if (k <= r_neg) { return -1; }
    return 1;
}

fn sl_ro_cmp_atoms(a, b) {
    if (a == 0 || b == 0) { return 99; }
    let ka = nk(a);
    let kb = nk(b);
    if (ka == K_ROOTOF && nnum(a) > nden(a)) { return 99; }
    if (kb == K_ROOTOF && nnum(b) > nden(b)) { return 99; }
    if (ka == K_ROOTOF && kb == K_ROOTOF) {
        if (alg_op(6, na(a), na(b), 0) == 1) {
            if (nnum(a) < nnum(b)) { return -1; }
            if (nnum(a) > nnum(b)) { return 1; }
            return 0;
        }
        let mark = ro_mark();
        let p1 = nt_modmul(na(a), 0, -14);
        let p2 = nt_modmul(na(b), 0, -14);
        let m1 = sl_ro_sturm_build(p1);
        let m2 = sl_ro_sturm_build(p2);
        let v1 = sl_ro_sturm_var_inf(m1, -1);
        let v2 = sl_ro_sturm_var_inf(m2, -1);
        let c = sl_ro_cmp_sqfree_roots(m1, v1, nden(a), nnum(a), m2, v2, nnum(b));
        ro_rel(mark);
        if (c == -1 || c == 1) { return c; }
        return 99;
    }
    if (ka == K_ROOTOF) {
        if (nt_modmul(b, 0, -10) == 0) { return 99; }
        let qd = nt_modmul(0, 0, -11);
        let qn = nt_modmul(0, 0, -11);
        let mark2 = ro_mark();
        let pz = nt_modmul(na(a), 0, -14);
        let meta = sl_ro_sturm_build(pz);
        let vinf = sl_ro_sturm_var_inf(meta, -1);
        let cle = sl_ro_count_le(meta, vinf, qn, qd);
        ro_rel(mark2);
        if (nnum(a) <= cle) { return -1; }
        return 1;
    }
    if (kb == K_ROOTOF) {
        let rev = sl_ro_cmp_atoms(b, a);
        if (rev == -1 || rev == 1 || rev == 0) { return 0 - rev; }
    }
    return 99;
}

fn sl_ro_rat_to_double(ns, ds) {
    if (nt_cmp(ns, "0") == 0) { return 0; }
    let mn = nt_modmul(ns, 0, -20);
    let en = nt_modmul(ns, 1, -20);
    let md = nt_modmul(ds, 0, -20);
    let ed = nt_modmul(ds, 1, -20);
    let ratio = mn / md;
    let de = en - ed;
    if (de > 307) { return ratio * alg_op(63, 25, 1, 307); }
    if (de < -322) { return 0; }
    if (de == 0) { return ratio; }
    return alg_op(63, 25, ratio, de);
}

fn sl_ro_rat_to_bf(ns, ds) {
    if (nt_cmp(ns, "0") == 0) { return alg_op(63, 3, "0", 0); }
    let mn = nt_modmul(ns, 0, -20);
    let en = nt_modmul(ns, 1, -20);
    let md = nt_modmul(ds, 0, -20);
    let ed = nt_modmul(ds, 1, -20);
    let mm = mn / md;
    let ee = en - ed;
    while (sl_ap_abs(mm) >= 10) { mm = mm / 10; ee = ee + 1; }
    while (sl_ap_abs(mm) < 1 && mm != 0) { mm = mm * 10; ee = ee - 1; }
    return alg_op(63, 22, mm, alg_op(63, 8, ee, 0));
}

fn sl_ro_horner_t6(deg, x, deriv) {
    if (deriv == 0) {
        let acc = cs_op(7, 3, 6, deg + 1);
        let j = deg - 1;
        while (j >= 0) {
            acc = acc * x + cs_op(7, 3, 6, j + 1);
            j = j - 1;
        }
        return acc;
    }
    let dacc = deg * cs_op(7, 3, 6, deg + 1);
    let k = deg - 1;
    while (k >= 1) {
        dacc = dacc * x + k * cs_op(7, 3, 6, k + 1);
        k = k - 1;
    }
    return dacc;
}

fn sl_ro_real_eval_core(pz, r_real, k, want_bf) {
    let deg = ro_ptrim(pz);
    let meta = sl_ro_sturm_build(pz);
    let vinf = sl_ro_sturm_var_inf(meta, -1);
    let bnd = sl_ro_bound_pow2(meta, vinf, r_real);
    let ln = nt_sub("0", bnd);
    let un = bnd;
    let den = "1";
    let cl = 0;
    let cu = r_real;
    let guard = 0;
    while ((cu - cl > 1 || (nt_cmp(ln, "0") < 0 && nt_cmp(un, "0") > 0)) && guard < 240) {
        let mn = nt_add(ln, un);
        ln = nt_mul("2", ln);
        un = nt_mul("2", un);
        den = nt_mul("2", den);
        if (nt_cmp(mn, "0") == 0 && sl_ro_poly_eval_rat_sgn(pz, "0", "1") == 0) {
            if (want_bf == 1) { return alg_op(63, 3, "0", 0); }
            return 0;
        }
        let cm = sl_ro_count_le(meta, vinf, mn, den);
        if (cm >= k) { un = mn; cu = cm; }
        else { ln = mn; cl = cm; }
        guard = guard + 1;
    }
    let pre = 0;
    while (pre < 16) {
        let mn2 = nt_add(ln, un);
        ln = nt_mul("2", ln);
        un = nt_mul("2", un);
        den = nt_mul("2", den);
        if (sl_ro_count_le(meta, vinf, mn2, den) >= k) { un = mn2; }
        else { ln = mn2; }
        pre = pre + 1;
    }
    let ex_u = nt_modmul(un, 1, -20) - nt_modmul(den, 1, -20);
    let use_sturm_full = 0;
    if (ex_u > 80 || ex_u < -80) { use_sturm_full = 1; }
    let xl = 0;
    let xu = 0;
    let fl = 0;
    let fu = 0;
    if (use_sturm_full == 0) {
        let max_e = 0;
        let i = 0;
        while (i <= deg) {
            let ci = ro_pn_get(pz, i);
            if (nt_cmp(ci, "0") != 0) {
                let ei = nt_modmul(ci, 1, -20);
                if (ei > max_e) { max_e = ei; }
            }
            i = i + 1;
        }
        cs_op(7, 1, 6, 0);
        i = 0;
        while (i <= deg) {
            let ci2 = ro_pn_get(pz, i);
            let cv = 0;
            if (nt_cmp(ci2, "0") != 0) {
                let mi = nt_modmul(ci2, 0, -20);
                let de = nt_modmul(ci2, 1, -20) - max_e;
                if (de >= -320) {
                    if (de == 0) { cv = mi; }
                    else { cv = alg_op(63, 25, mi, de); }
                }
            }
            cs_op(7, 2, 6, 0);
            cs_op(7, 5, cv, 0);
            i = i + 1;
        }
        xl = sl_ro_rat_to_double(ln, den);
        xu = sl_ro_rat_to_double(un, den);
        fl = sl_ro_horner_t6(deg, xl, 0);
        fu = sl_ro_horner_t6(deg, xu, 0);
        if (alg_op(64, 8, 5, fl) == 0 || alg_op(64, 8, 5, fu) == 0) {
            use_sturm_full = 1;
        } else {
            if ((fl > 0 && fu > 0) || (fl < 0 && fu < 0)) {
                use_sturm_full = 1;
            }
        }
    }
    if (use_sturm_full == 1) {
        let bs = 0;
        while (bs < 54) {
            let mn3 = nt_add(ln, un);
            ln = nt_mul("2", ln);
            un = nt_mul("2", un);
            den = nt_mul("2", den);
            if (sl_ro_count_le(meta, vinf, mn3, den) >= k) { un = mn3; }
            else { ln = mn3; }
            bs = bs + 1;
        }
        let mid_n = nt_add(ln, un);
        let mid_d = nt_mul("2", den);
        if (want_bf == 1) { return sl_ro_rat_to_bf(mid_n, mid_d); }
        return sl_ro_rat_to_double(mid_n, mid_d);
    }
    if (fl == 0) {
        if (want_bf == 1) { return alg_op(63, 1, xl, 0); }
        return xl;
    }
    if (fu == 0) {
        if (want_bf == 1) { return alg_op(63, 1, xu, 0); }
        return xu;
    }
    let x = (xl + xu) / 2;
    let it = 0;
    while (it < 48) {
        let fx = sl_ro_horner_t6(deg, x, 0);
        if (fx == 0) { it = 48; }
        else {
            if ((fl < 0 && fx < 0) || (fl > 0 && fx > 0)) { xl = x; fl = fx; }
            else { xu = x; fu = fx; }
            if (xu - xl <= ((1 / 1000000000000000) / 10) * (1 + sl_ap_abs(x))) {
                x = (xl + xu) / 2;
                it = 48;
            } else {
                let dfx = sl_ro_horner_t6(deg, x, 1);
                let use_n = 0;
                let nx = x;
                if (dfx != 0) {
                    nx = x - fx / dfx;
                    if (nx > xl && nx < xu) { use_n = 1; }
                }
                if (use_n == 1) { x = nx; }
                else { x = (xl + xu) / 2; }
                it = it + 1;
            }
        }
    }
    if (want_bf == 1) { return alg_op(63, 1, x, 0); }
    return x;
}

fn sl_ro_a2_cx_before(r1, i1, r2, i2) {
    let tol = (1 / 100000000000) * (1 + sl_ap_abs(r1) + sl_ap_abs(r2));
    if (r1 < r2 - tol) { return 1; }
    if (r1 > r2 + tol) { return 0; }
    let a1 = sl_ap_abs(i1);
    let a2 = sl_ap_abs(i2);
    let itol = (1 / 100000000000) * (1 + a1 + a2);
    if (a1 < a2 - itol) { return 1; }
    if (a1 > a2 + itol) { return 0; }
    if (i1 > 0 && i2 < 0) { return 1; }
    return 0;
}

fn sl_ro_complex_pairs_to_t5(pz, r_real) {
    let deg = ro_ptrim(pz);
    let c_pair = (deg - r_real) / 2;
    if (c_pair <= 0) { return 0; }
    let real_vals = ro_pnew(r_real + 1);
    let m = 1;
    while (m <= r_real) {
        let rv = sl_ro_real_eval_core(pz, r_real, m, 0);
        ro_pset(real_vals, m - 1, alg_op(63, 14, rv, 1), alg_op(63, 14, rv, 2));
        m = m + 1;
    }
    let lead_s = ro_pn_get(pz, deg);
    let ml = nt_modmul(lead_s, 0, -20);
    let el = nt_modmul(lead_s, 1, -20);
    cs_op(7, 1, 1, 0);
    let has_odd = 0;
    let i = 0;
    while (i <= deg) {
        let ci = ro_pn_get(pz, i);
        let cv = 0;
        if (nt_cmp(ci, "0") != 0) {
            if ((i % 2) == 1) { has_odd = 1; }
            let mi = nt_modmul(ci, 0, -20);
            let de = nt_modmul(ci, 1, -20) - el;
            let rat = mi / ml;
            if (de >= -320) {
                if (de > 307) { return 0; }
                if (de == 0) { cv = rat; }
                else { cv = alg_op(63, 25, rat, de); }
            }
        }
        cs_op(7, 2, 1, 0);
        cs_op(7, 5, cv, 0);
        i = i + 1;
    }
    let scale_r = sl_cs_calc_scale(deg);
    sl_cs_build_scaled(deg, scale_r);
    sl_cs_dk_solve_scaled(deg, scale_r);
    i = 1;
    while (i <= deg) {
        sl_cs_refine_newton(deg, i);
        i = i + 1;
    }
    let used = ro_pnew(deg);
    m = 1;
    while (m <= r_real) {
        let rx = sl_ro_rat_to_double(ro_pn_get(real_vals, m - 1), ro_pd_get(real_vals, m - 1));
        let best_p = 0;
        let best_d = -1;
        let p = 1;
        while (p <= deg) {
            if (nt_cmp(ro_pn_get(used, p - 1), "0") == 0) {
                let dr = cs_op(7, 3, 3, p) - rx;
                let di = cs_op(7, 4, 3, p);
                let dd = dr * dr + di * di;
                if (best_d < 0 || dd < best_d) { best_d = dd; best_p = p; }
            }
            p = p + 1;
        }
        if (best_p > 0) { ro_pset(used, best_p - 1, "1", "1"); }
        m = m + 1;
    }
    let tmp_r = ro_pnew(deg);
    let p2 = 1;
    while (p2 <= deg) {
        ro_pset(tmp_r, p2 - 1, "0", "1");
        p2 = p2 + 1;
    }
    cs_op(7, 1, 5, 0);
    let pairs = 0;
    let a = 1;
    while (a <= deg && pairs < c_pair) {
        if (nt_cmp(ro_pn_get(used, a - 1), "0") == 0) {
            ro_pset(used, a - 1, "1", "1");
            let ar = cs_op(7, 3, 3, a);
            let ai = cs_op(7, 4, 3, a);
            let best_q = 0;
            let best_dq = -1;
            let q = a + 1;
            while (q <= deg) {
                if (nt_cmp(ro_pn_get(used, q - 1), "0") == 0) {
                    let qr = cs_op(7, 3, 3, q);
                    let qi = cs_op(7, 4, 3, q);
                    let dqr = ar - qr;
                    let dqi = ai + qi;
                    let ddq = dqr * dqr + dqi * dqi;
                    if (best_dq < 0 || ddq < best_dq) { best_dq = ddq; best_q = q; }
                }
                q = q + 1;
            }
            let um = ar;
            let vm = sl_ap_abs(ai);
            if (best_q > 0) {
                ro_pset(used, best_q - 1, "1", "1");
                um = (ar + cs_op(7, 3, 3, best_q)) / 2;
                vm = (sl_ap_abs(ai) + sl_ap_abs(cs_op(7, 4, 3, best_q))) / 2;
            }
            cs_op(7, 2, 5, 0);
            cs_op(7, 5, um, vm);
            pairs = pairs + 1;
        }
        a = a + 1;
    }
    i = 1;
    while (i <= pairs) {
        cs_op(7, 2, 3, 1);
        cs_op(7, 5, cs_op(7, 3, 5, i), cs_op(7, 4, 5, i));
        sl_cs_refine_newton(deg, 1);
        let nr = cs_op(7, 3, 3, 1);
        let ni = sl_ap_abs(cs_op(7, 4, 3, 1));
        if (has_odd == 0 && sl_ap_abs(nr) <= (1 / 1000000000000) * (1 + ni)) {
            nr = 0;
        }
        cs_op(7, 2, 5, i);
        cs_op(7, 5, nr, ni);
        i = i + 1;
    }
    let s = 2;
    while (s <= pairs) {
        let xr = cs_op(7, 3, 5, s);
        let xi = cs_op(7, 4, 5, s);
        let j = s - 1;
        let mov = 1;
        while (j >= 1 && mov == 1) {
            let jr = cs_op(7, 3, 5, j);
            let ji = cs_op(7, 4, 5, j);
            if (sl_ro_a2_cx_before(xr, xi, jr, ji) == 1) {
                cs_op(7, 2, 5, j + 1);
                cs_op(7, 5, jr, ji);
                j = j - 1;
            } else {
                mov = 0;
            }
        }
        cs_op(7, 2, 5, j + 1);
        cs_op(7, 5, xr, xi);
        s = s + 1;
    }
    return pairs;
}

fn sl_ro_approx(ro_node, mode) {
    if (ro_node == 0 || nk(ro_node) != K_ROOTOF) { return 0; }
    nt_modmul(1000000, 0, -37);
    let k = nnum(ro_node);
    let r_real = nden(ro_node);
    let mark = ro_mark();
    let pz = nt_modmul(na(ro_node), 0, -14);
    if (k <= r_real) {
        if (mode == 2) {
            let dv = sl_ro_real_eval_core(pz, r_real, k, 0);
            ro_rel(mark);
            return dv;
        }
        if (mode == 3) {
            let bfn = sl_ro_real_eval_core(pz, r_real, k, 1);
            ro_rel(mark);
            return bfn;
        }
        let dv0 = sl_ro_real_eval_core(pz, r_real, k, 0);
        if (alg_op(64, 8, 5, dv0) == 1 && (dv0 == 0 || (sl_ap_abs(dv0) >= alg_op(63, 25, 1, -20) && sl_ap_abs(dv0) < alg_op(63, 25, 1, 20)))) {
            ro_rel(mark);
            return alg_op(64, 6, dv0, 0);
        }
        let bf0 = sl_ro_real_eval_core(pz, r_real, k, 1);
        ro_rel(mark);
        return bf0;
    }
    if (mode == 2 || mode == 3) {
        ro_rel(mark);
        alg_op(64, 1, 1, 0);
        return 0;
    }
    let np = sl_ro_complex_pairs_to_t5(pz, r_real);
    let idx = k - r_real;
    let pair_i = (idx + 1 - ((idx + 1) % 2)) / 2;
    if (np <= 0 || pair_i < 1 || pair_i > np) {
        ro_rel(mark);
        alg_op(64, 1, 1, 0);
        return 0;
    }
    let ur = cs_op(7, 3, 5, pair_i);
    let vi = cs_op(7, 4, 5, pair_i);
    if ((idx % 2) == 0) { vi = 0 - vi; }
    ro_rel(mark);
    let re_nd = cs_op(7, 8, 6, ur);
    let im_nd = cs_op(7, 8, 6, vi);
    return cs_op(3, 5, re_nd, im_nd);
}

fn sl_ro_subst_approx_walk(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_ROOTOF) { return sl_ro_approx(n, 0); }
    if (k == K_ADD) { return mkadd(sl_ro_subst_approx_walk(na(n)), sl_ro_subst_approx_walk(nb(n))); }
    if (k == K_MUL) { return mkmul(sl_ro_subst_approx_walk(na(n)), sl_ro_subst_approx_walk(nb(n))); }
    if (k == K_POW) { return mkpow(sl_ro_subst_approx_walk(na(n)), nnum(n)); }
    if (k == K_POWE) { return mkpowexpr(sl_ro_subst_approx_walk(na(n)), sl_ro_subst_approx_walk(nb(n))); }
    if (k >= K_SIN && k <= K_ATAN) { return alg_op(1, k, sl_ro_subst_approx_walk(na(n)), 0); }
    if (k == K_UNKNOWN) { return alg_op(3, n, sl_ro_subst_approx_walk(na(n)), 0); }
    if (k == K_PSI) { return alg_op(68, sl_ro_subst_approx_walk(na(n)), sl_ro_subst_approx_walk(nb(n)), 0); }
    return n;
}

fn sl_ro_quad_root(pid, k) {
    let q0 = ro_pn_get(pid, 0);
    let q1 = ro_pn_get(pid, 1);
    let q2 = ro_pn_get(pid, 2);
    let two_q2 = nt_mul("2", q2);
    let neg_q1 = nt_sub("0", q1);
    let disc = nt_sub(nt_mul(q1, q1), nt_mul("4", nt_mul(q2, q0)));
    if (nt_cmp(disc, "0") == 0) {
        return nt_modmul(neg_q1, two_q2, -18);
    }
    let d_neg = 0;
    if (nt_cmp(disc, "0") < 0) { d_neg = 1; }
    let adisc = nt_abs(disc);
    let ex_rt = nt_modmul(adisc, 0, -19);
    if (d_neg == 0) {
        if (nt_len(ex_rt) > 0) {
            if (k == 1) { return nt_modmul(nt_sub(neg_q1, ex_rt), two_q2, -18); }
            return nt_modmul(nt_add(neg_q1, ex_rt), two_q2, -18);
        }
        let sq = mksqrt(nt_node(adisc));
        if (k == 1) { sq = mkneg(sq); }
        let num = mkadd(nt_node(neg_q1), sq);
        let inv = mkpow(nt_node(two_q2), -1);
        let prod = mkmul(num, inv);
        let ex = alg_op(7, 1, prod, 0);
        if (ex != 0) { prod = ex; }
        let sm = simp(prod);
        if (sm != 0) { return sm; }
        return prod;
    }
    let re_node = nt_modmul(neg_q1, two_q2, -18);
    let imp = 0;
    if (nt_len(ex_rt) > 0) {
        imp = nt_modmul(ex_rt, two_q2, -18);
    } else {
        let sq2 = mksqrt(nt_node(adisc));
        imp = mkmul(sq2, mkpow(nt_node(two_q2), -1));
        let sm2 = simp(imp);
        if (sm2 != 0) { imp = sm2; }
    }
    if (k == 1) {
        return cs_op(3, 5, re_node, imp);
    }
    return cs_op(3, 5, re_node, mkneg(imp));
}

fn sl_ro_emit_factor_root(q_pid, deg_q, r_q, k_loc) {
    if (deg_q == 1) {
        return nt_modmul(nt_sub("0", ro_pn_get(q_pid, 0)), ro_pn_get(q_pid, 1), -18);
    }
    if (deg_q == 2) {
        return sl_ro_quad_root(q_pid, k_loc);
    }
    let vnode = nt_modmul(q_pid, 0, -13);
    if (vnode == 0) { return 0; }
    return nt_modmul(vnode, k_loc * 1000 + r_q, -12);
}

fn ro_raw_set(p, i, va, vb) {
    nt_modmul(va, vb, -34);
    return nt_modmul(p, i, -35);
}

# ---- Symbolic differentiation (op 65) -----------------------------------

fn sl_diff_rec(n, v, memo, cap) {
    if (n == 0) { return 0; }
    if (n < cap && ro_pd_get(memo, n) == 2) {
        return ro_pn_get(memo, n);
    }
    let k = nk(n);
    let d = 0;
    if (k == K_NUM || k == K_PI || k == K_E || k == K_EULERGAMMA || k == K_ROOTOF || k == K_FLOAT || k == K_I || k == K_BIG || k == K_BIGFLOAT) {
        d = mknum(0, 1);
    } else {
    if (alg_op(63, 18, n, 0) == 1) {
        let clen = nden(n);
        let cmark = ro_mark();
        let cbuf = ro_pnew(clen + 1);
        let ci = 1;
        while (ci <= clen) {
            let dce = sl_diff_rec(alg_op(8, 4, n, ci), v, memo, cap);
            if (dce == 0) { ro_rel(cmark); return 0; }
            ro_raw_set(cbuf, ci - 1, dce, 1);
            ci = ci + 1;
        }
        alg_op(8, 1, k, 0);
        ci = 1;
        while (ci <= clen) {
            alg_op(8, 2, ro_pn_get(cbuf, ci - 1), 0);
            ci = ci + 1;
        }
        ro_rel(cmark);
        d = alg_op(8, 3, 0, 0);
    } else {
    if (k == K_VAR) {
        if (isvar(n, v) == 1) { d = mknum(1, 1); }
        else {
            if (nnum(n) > 0) {
                d = sp_op(17, 16, n, v);
                if (d == 0) { return 0; }
            } else {
                d = mknum(0, 1);
            }
        }
    } else {
    if (k == K_ADD) {
        let da = sl_diff_rec(na(n), v, memo, cap);
        if (da == 0) { return 0; }
        let db = sl_diff_rec(nb(n), v, memo, cap);
        if (db == 0) { return 0; }
        d = mkadd(da, db);
    } else {
    if (k == K_MUL) {
        let da2 = sl_diff_rec(na(n), v, memo, cap);
        if (da2 == 0) { return 0; }
        let db2 = sl_diff_rec(nb(n), v, memo, cap);
        if (db2 == 0) { return 0; }
        d = mkadd(mkmul(da2, nb(n)), mkmul(na(n), db2));
    } else {
    if (k == K_POW) {
        let du0 = sl_diff_rec(na(n), v, memo, cap);
        if (du0 == 0) { return 0; }
        let e = nnum(n);
        if (e == 0) { d = mknum(0, 1); }
        else { d = mkmul(mkmul(mknum(e, 1), mkpow(na(n), e - 1)), du0); }
    } else {
    if (k == K_POWE) {
        let ba = na(n);
        let be = nb(n);
        let dba = sl_diff_rec(ba, v, memo, cap);
        if (dba == 0) { return 0; }
        let dbe = sl_diff_rec(be, v, memo, cap);
        if (dbe == 0) { return 0; }
        if (nk(be) == K_NUM) {
            let em1 = mknum(nnum(be) - nden(be), nden(be));
            d = mkmul(mkmul(mknum(nnum(be), nden(be)), mkpowexpr(ba, em1)), dba);
        } else {
            let pw = mkpowexpr(ba, be);
            let lna = alg_op(1, K_LN, ba, 0);
            let t1 = mkmul(dbe, lna);
            let t2 = mkmul(mkmul(be, dba), mkpow(ba, -1));
            d = mkmul(pw, mkadd(t1, t2));
        }
    } else {
    if (k == K_SIN) {
        let du = sl_diff_rec(na(n), v, memo, cap);
        if (du == 0) { return 0; }
        d = mkmul(alg_op(1, K_COS, na(n), 0), du);
    } else {
    if (k == K_COS) {
        let du = sl_diff_rec(na(n), v, memo, cap);
        if (du == 0) { return 0; }
        d = mkmul(mkneg(alg_op(1, K_SIN, na(n), 0)), du);
    } else {
    if (k == K_TAN) {
        let du = sl_diff_rec(na(n), v, memo, cap);
        if (du == 0) { return 0; }
        d = mkmul(mkpow(alg_op(1, K_COS, na(n), 0), -2), du);
    } else {
    if (k == K_EXP) {
        let du = sl_diff_rec(na(n), v, memo, cap);
        if (du == 0) { return 0; }
        d = mkmul(alg_op(1, K_EXP, na(n), 0), du);
    } else {
    if (k == K_LN) {
        let arg_ln = na(n);
        if (nk(arg_ln) == K_ABS) { arg_ln = na(arg_ln); }
        let du = sl_diff_rec(arg_ln, v, memo, cap);
        if (du == 0) { return 0; }
        d = mkmul(mkpow(arg_ln, -1), du);
    } else {
    if (k == K_LOG) {
        let arg_lg = na(n);
        if (nk(arg_lg) == K_ABS) { arg_lg = na(arg_lg); }
        let du = sl_diff_rec(arg_lg, v, memo, cap);
        if (du == 0) { return 0; }
        let ln10 = alg_op(1, K_LN, mknum(10, 1), 0);
        d = mkmul(mkmul(mkpow(arg_lg, -1), mkpow(ln10, -1)), du);
    } else {
    if (k == K_SQRT) {
        let du = sl_diff_rec(na(n), v, memo, cap);
        if (du == 0) { return 0; }
        let inv = mkpow(alg_op(1, K_SQRT, na(n), 0), -1);
        d = mkmul(mkmul(mknum(1, 2), inv), du);
    } else {
    if (k == K_ABS) {
        let du = sl_diff_rec(na(n), v, memo, cap);
        if (du == 0) { return 0; }
        let inv = mkpow(alg_op(1, K_ABS, na(n), 0), -1);
        d = mkmul(mkmul(na(n), inv), du);
    } else {
    if (k == K_ASIN || k == K_ACOS) {
        let du = sl_diff_rec(na(n), v, memo, cap);
        if (du == 0) { return 0; }
        let sq = alg_op(1, K_SQRT, mkadd(mknum(1, 1), mkneg(mkpow(na(n), 2))), 0);
        d = mkmul(mkpow(sq, -1), du);
        if (k == K_ACOS) { d = mkneg(d); }
    } else {
    if (k == K_ATAN) {
        let du = sl_diff_rec(na(n), v, memo, cap);
        if (du == 0) { return 0; }
        d = mkmul(mkpow(mkadd(mknum(1, 1), mkpow(na(n), 2)), -1), du);
    } else {
    if (k == K_UNKNOWN && nt_modmul(1, ntxt(n), -28) == 1) {
        let u = na(n);
        let du = sl_diff_rec(u, v, memo, cap);
        if (du == 0) { return 0; }
        let nm = ntxt(n);
        if (iszero(du)) {
            d = mknum(0, 1);
        } else {
        if (nm == "sinh") {
            d = mkmul(nt_modmul("cosh", u, -25), du);
        } else {
        if (nm == "cosh") {
            d = mkmul(nt_modmul("sinh", u, -25), du);
        } else {
        if (nm == "tanh") {
            d = mkmul(mkpow(nt_modmul("cosh", u, -25), -2), du);
        } else {
        if (nm == "asinh") {
            let sq = alg_op(1, K_SQRT, mkadd(mkpow(u, 2), mknum(1, 1)), 0);
            d = mkmul(mkpow(sq, -1), du);
        } else {
        if (nm == "acosh") {
            let sq = alg_op(1, K_SQRT, mkadd(mkpow(u, 2), mknum(-1, 1)), 0);
            d = mkmul(mkpow(sq, -1), du);
        } else {
        if (nm == "atanh") {
            d = mkmul(mkpow(mkadd(mknum(1, 1), mkneg(mkpow(u, 2))), -1), du);
        } else {
        if (nm == "gamma") {
            let g = nt_modmul("gamma", u, -25);
            let ps = nt_modmul(u, mknum(0, 1), -26);
            d = mkmul(mkmul(g, ps), du);
        } else {
        if (nm == "factorial") {
            let u1 = mkadd(u, mknum(1, 1));
            let g = nt_modmul("gamma", u1, -25);
            let ps = nt_modmul(u1, mknum(0, 1), -26);
            d = mkmul(mkmul(g, ps), du);
        } else {
            solve_err("diff 无法求导");
            return 0;
        }}}}}}}}}
    } else {
    if (k == K_PSI) {
        let u = na(n);
        let o = nb(n);
        let du = sl_diff_rec(u, v, memo, cap);
        if (du == 0) { return 0; }
        let do2 = sl_diff_rec(o, v, memo, cap);
        if (do2 == 0) { return 0; }
        if (iszero(do2) == 0) {
            solve_err("diff 无法求导");
            return 0;
        }
        if (iszero(du)) { d = mknum(0, 1); }
        else { d = mkmul(nt_modmul(u, mkadd(o, mknum(1, 1)), -26), du); }
    } else {
        solve_err("diff 无法求导");
        return 0;
    }}}}}}}}}}}}}}}}}}}
    if (d == 0) {
        solve_err("diff 无法求导");
        return 0;
    }
    if (n < cap) {
        ro_raw_set(memo, n, d, 2);
    }
    return d;
}

fn sl_diff_expr(root, v) {
    if (root == 0) { return 0; }
    let mark = ro_mark();
    let cap = nt_modmul(0, 0, -24) + 1;
    let memo = ro_pnew(cap);
    let res = sl_diff_rec(root, v, memo, cap);
    ro_rel(mark);
    return res;
}

# ---- combine_powers (op 66) ---------------------------------------------

fn sl_cp_is_int(node) {
    if (node != 0 && nk(node) == K_NUM && nden(node) == 1) { return 1; }
    return 0;
}

fn sl_cp_pos_walk(x, m) {
    if (x == 0) { return 0; }
    let k = nk(x);
    if (m == 1) {
        if (k == K_NUM || k == K_FLOAT || k == K_BIGFLOAT) {
            if (nnum(x) > 0) { return 1; }
            return 0;
        }
        if (k == K_BIG) { return nt_modmul(10, x, -28); }
        if (k == K_PI || k == K_E || k == K_EULERGAMMA) { return 1; }
        if (k == K_ROOTOF) {
            if (nnum(x) > nden(x)) { return 0; }
            if (sign(x) == 1) { return 1; }
            return 0;
        }
        if (k == K_MUL) {
            if (sl_cp_pos_walk(na(x), 1) == 0) { return 0; }
            return sl_cp_pos_walk(nb(x), 1);
        }
        if (k == K_POW || k == K_SQRT) { return sl_cp_pos_walk(na(x), 1); }
        if (k == K_POWE) {
            if (sl_cp_pos_walk(na(x), 1) == 0) { return 0; }
            return sl_cp_pos_walk(nb(x), 0);
        }
        if (k == K_EXP) { return sl_cp_pos_walk(na(x), 0); }
        if (k == K_ADD) {
            if (sign(x) != 1) { return 0; }
            if (sl_cp_pos_walk(na(x), 0) == 0) { return 0; }
            return sl_cp_pos_walk(nb(x), 0);
        }
        return 0;
    }
    if (k == K_NUM || k == K_FLOAT || k == K_BIGFLOAT || k == K_BIG || k == K_PI || k == K_E || k == K_EULERGAMMA || k == K_BOOL) {
        return 1;
    }
    if (k == K_ROOTOF) {
        if (nnum(x) <= nden(x)) { return 1; }
        return 0;
    }
    if (k == K_ADD || k == K_MUL) {
        if (sl_cp_pos_walk(na(x), 0) == 0) { return 0; }
        return sl_cp_pos_walk(nb(x), 0);
    }
    if (k == K_POW) {
        if (nnum(x) < 0 && iszero(na(x))) { return 0; }
        return sl_cp_pos_walk(na(x), 0);
    }
    if (k == K_POWE) {
        if (sl_cp_pos_walk(na(x), 1) == 0) { return 0; }
        return sl_cp_pos_walk(nb(x), 0);
    }
    if (k == K_SQRT) { return sl_cp_pos_walk(na(x), 1); }
    if (k == K_SIN || k == K_COS || k == K_TAN || k == K_ATAN || k == K_EXP || k == K_ABS || k == K_SGN) {
        return sl_cp_pos_walk(na(x), 0);
    }
    return 0;
}

fn sl_cp_is_pos_real(node) {
    return sl_cp_pos_walk(node, 1);
}

fn sl_cp_add(base, ex, st) {
    let arr = ro_pn_get(st, 0);
    let cnt = ro_pn_get(st, 1);
    let cap = ro_pd_get(st, 1);
    let i = 0;
    while (i < cnt) {
        if (nt_modmul(ro_pn_get(arr, i), base, -27) == 1) {
            ro_raw_set(arr, i, base, mkadd(ro_pd_get(arr, i), ex));
            return 0;
        }
        i = i + 1;
    }
    if (cnt >= cap) {
        let ncap = cap * 2;
        let narr = ro_pnew(ncap);
        let j = 0;
        while (j < cnt) {
            ro_raw_set(narr, j, ro_pn_get(arr, j), ro_pd_get(arr, j));
            j = j + 1;
        }
        arr = narr;
        cap = ncap;
        ro_raw_set(st, 0, arr, 0);
    }
    ro_raw_set(arr, cnt, base, ex);
    ro_raw_set(st, 1, cnt + 1, cap);
    return 0;
}

fn sl_cp_collect(n, ex, st) {
    let k = nk(n);
    if (k == K_MUL) {
        if (sl_cp_is_int(ex) == 1 || (sl_cp_is_pos_real(na(n)) == 1 && sl_cp_is_pos_real(nb(n)) == 1)) {
            sl_cp_collect(na(n), ex, st);
            sl_cp_collect(nb(n), ex, st);
            return 0;
        }
        return sl_cp_add(n, ex, st);
    }
    if (k == K_POW) {
        let b = na(n);
        if (sl_cp_is_int(ex) == 1 || sl_cp_is_pos_real(b) == 1) {
            let ne = mkmul(ex, mknum(nnum(n), 1));
            let bk = nk(b);
            if (bk == K_MUL || bk == K_POWE || bk == K_POW) {
                return sl_cp_collect(b, ne, st);
            }
            return sl_cp_add(b, ne, st);
        }
        return sl_cp_add(n, ex, st);
    }
    if (k == K_POWE) {
        let b2 = na(n);
        let e2 = nb(n);
        if (isone(ex) || sl_cp_is_int(ex) == 1 || sl_cp_is_pos_real(b2) == 1) {
            let ne2 = mkmul(ex, e2);
            let bk2 = nk(b2);
            if (bk2 == K_MUL || bk2 == K_POWE || bk2 == K_POW) {
                return sl_cp_collect(b2, ne2, st);
            }
            return sl_cp_add(b2, ne2, st);
        }
        return sl_cp_add(n, ex, st);
    }
    return sl_cp_add(n, ex, st);
}

fn sl_combine_powers_term(root) {
    if (root == 0) { return 0; }
    let mark = ro_mark();
    let arr = ro_pnew(16);
    let st = ro_pnew(2);
    ro_raw_set(st, 0, arr, 0);
    ro_raw_set(st, 1, 0, 16);
    sl_cp_collect(root, mknum(1, 1), st);
    arr = ro_pn_get(st, 0);
    let cnt = ro_pn_get(st, 1);
    let out = 0;
    let i = 0;
    while (i < cnt) {
        let ex = ro_pd_get(arr, i);
        if (iszero(ex) == 0) {
            let bs = ro_pn_get(arr, i);
            let f = bs;
            if (isone(ex) == 0) {
                f = mkpowexpr(bs, ex);
            }
            if (out == 0) { out = f; }
            else { out = mkmul(out, f); }
        }
        i = i + 1;
    }
    ro_rel(mark);
    if (out == 0) { return mknum(1, 1); }
    return out;
}

fn sl_cp_walk_dag(n, memo, cap) {
    if (n == 0) { return 0; }
    if (n < cap && ro_pd_get(memo, n) == 2) {
        return ro_pn_get(memo, n);
    }
    let k = nk(n);
    let r = 0;
    if (k == K_ADD) {
        let la = sl_cp_walk_dag(na(n), memo, cap);
        let lb = sl_cp_walk_dag(nb(n), memo, cap);
        r = mkadd(la, lb);
    } else {
    if (alg_op(63, 18, n, 0) == 1) {
        let cn = nden(n);
        let m2 = ro_mark();
        let buf = ro_pnew(cn + 1);
        let i = 1;
        while (i <= cn) {
            let el = alg_op(8, 4, n, i);
            ro_raw_set(buf, i - 1, sl_cp_walk_dag(el, memo, cap), 1);
            i = i + 1;
        }
        alg_op(8, 1, k, 0);
        i = 0;
        while (i < cn) {
            alg_op(8, 2, ro_pn_get(buf, i), 0);
            i = i + 1;
        }
        r = alg_op(8, 3, 0, 0);
        ro_rel(m2);
    } else {
        r = sl_combine_powers_term(n);
    }}
    if (n < cap && r != 0) {
        ro_raw_set(memo, n, r, 2);
    }
    return r;
}

fn sl_combine_powers_entry(root, mode) {
    if (root == 0) { return 0; }
    if (mode == 2) { return sl_cp_is_pos_real(root); }
    if (mode == 1) { return sl_combine_powers_term(root); }
    if (nk(root) != K_ADD && alg_op(63, 18, root, 0) == 0) {
        return sl_combine_powers_term(root);
    }
    let mark = ro_mark();
    let cap = nt_modmul(0, 0, -24) + 1;
    let memo = ro_pnew(cap);
    let res = sl_cp_walk_dag(root, memo, cap);
    ro_rel(mark);
    return res;
}

# ---- Container & vector/matrix operations (op 68) -----------------------

fn sl_alg_cont_unbox(x) {
    if (nt_modmul(2, x, -28) == 1) {
        return nt_modmul(3, x, -28);
    }
    return x;
}

fn sl_alg_cont_dot_rec(xa, xb) {
    let ca = alg_op(63, 18, xa, 0);
    let cb = alg_op(63, 18, xb, 0);
    if (ca == 1 && cb == 1) {
        if (nk(xa) != nk(xb)) {
            solve_err("容器形状不匹配");
            return 0;
        }
        let n = nden(xa);
        if (n != nden(xb)) {
            solve_err("向量长度不匹配");
            return 0;
        }
        let sum = mknum(0, 1);
        let j = 1;
        while (j <= n) {
            let t = sl_alg_cont_dot_rec(alg_op(8, 4, xa, j), alg_op(8, 4, xb, j));
            if (t == 0) { return 0; }
            sum = mkadd(sum, t);
            j = j + 1;
        }
        return sum;
    }
    if (ca == 1 || cb == 1) {
        solve_err("容器形状不匹配");
        return 0;
    }
    if (alg_op(62, 1, xb, 0) == 1) {
        let xb_c = sp_op(20, 3, sp_op(19, 2, "conj", xb), 1);
        if (xb_c == 0) { xb_c = xb; }
        let prd = mkmul(xa, xb_c);
        if (prd != 0 && alg_op(62, 1, prd, 0) == 1) {
            let prd_n = sp_op(20, 3, prd, 1);
            if (prd_n != 0) { return prd_n; }
        }
        return prd;
    }
    return mkmul(xa, xb);
}

fn sl_alg_cont_op(sub, a, b) {
    if (sub == 1) {
        let cn = nden(a);
        let mark = ro_mark();
        let buf = ro_pnew(cn + 1);
        let i = 1;
        while (i <= cn) {
            let v = mkneg(alg_op(8, 4, a, i));
            if (v == 0) { ro_rel(mark); return 0; }
            ro_raw_set(buf, i - 1, v, 1);
            i = i + 1;
        }
        alg_op(8, 1, nk(a), 0);
        i = 0;
        while (i < cn) { alg_op(8, 2, ro_pn_get(buf, i), 0); i = i + 1; }
        let out = alg_op(8, 3, 0, 0);
        ro_rel(mark);
        return out;
    }
    if (sub == 2 || sub == 4) {
        if (nk(a) != nk(b) || nden(a) != nden(b)) {
            solve_err("容器形状不匹配");
            return 0;
        }
        let cn = nden(a);
        let mark = ro_mark();
        let buf = ro_pnew(cn + 1);
        let i = 1;
        while (i <= cn) {
            let v = 0;
            if (sub == 2) { v = mkadd(alg_op(8, 4, a, i), alg_op(8, 4, b, i)); }
            else { v = mkmul(alg_op(8, 4, a, i), alg_op(8, 4, b, i)); }
            if (v == 0) { ro_rel(mark); return 0; }
            ro_raw_set(buf, i - 1, v, 1);
            i = i + 1;
        }
        alg_op(8, 1, nk(a), 0);
        i = 0;
        while (i < cn) { alg_op(8, 2, ro_pn_get(buf, i), 0); i = i + 1; }
        let out = alg_op(8, 3, 0, 0);
        ro_rel(mark);
        return out;
    }
    if (sub == 3) {
        let cn = nden(b);
        let mark = ro_mark();
        let buf = ro_pnew(cn + 1);
        let i = 1;
        while (i <= cn) {
            let v = mkmul(a, alg_op(8, 4, b, i));
            if (v == 0) { ro_rel(mark); return 0; }
            ro_raw_set(buf, i - 1, v, 1);
            i = i + 1;
        }
        alg_op(8, 1, nk(b), 0);
        i = 0;
        while (i < cn) { alg_op(8, 2, ro_pn_get(buf, i), 0); i = i + 1; }
        let out = alg_op(8, 3, 0, 0);
        ro_rel(mark);
        return out;
    }
    if (sub == 5) {
        let ca = sl_alg_cont_unbox(a);
        let cb = sl_alg_cont_unbox(b);
        if (nk(ca) != K_VEC || nk(cb) != K_VEC || nden(ca) != 3 || nden(cb) != 3) {
            solve_err("cross 需要两个三维向量");
            return 0;
        }
        let a1 = alg_op(8, 4, ca, 1);
        let a2 = alg_op(8, 4, ca, 2);
        let a3 = alg_op(8, 4, ca, 3);
        let b1 = alg_op(8, 4, cb, 1);
        let b2 = alg_op(8, 4, cb, 2);
        let b3 = alg_op(8, 4, cb, 3);
        let c1 = mkadd(mkmul(a2, b3), mkneg(mkmul(a3, b2)));
        let c2 = mkadd(mkmul(a3, b1), mkneg(mkmul(a1, b3)));
        let c3 = mkadd(mkmul(a1, b2), mkneg(mkmul(a2, b1)));
        alg_op(8, 1, K_VEC, 0);
        alg_op(8, 2, c1, 0);
        alg_op(8, 2, c2, 0);
        alg_op(8, 2, c3, 0);
        return alg_op(8, 3, 0, 0);
    }
    if (sub == 6) {
        let cc = sl_alg_cont_unbox(a);
        if (nt_modmul(6, cc, -28) == 0) {
            solve_err("transpose 需要矩阵");
            return 0;
        }
        let rows = nden(cc);
        let cols = nden(alg_op(8, 4, cc, 1));
        let i = 1;
        while (i <= rows) {
            if (nden(alg_op(8, 4, cc, i)) != cols) {
                solve_err("矩阵行长度不一致");
                return 0;
            }
            i = i + 1;
        }
        let mark = ro_mark();
        let cbuf = ro_pnew(cols + 1);
        let j = 1;
        while (j <= cols) {
            alg_op(8, 1, K_VEC, 0);
            i = 1;
            while (i <= rows) {
                let row = alg_op(8, 4, cc, i);
                alg_op(8, 2, alg_op(8, 4, row, j), 0);
                i = i + 1;
            }
            ro_raw_set(cbuf, j - 1, alg_op(8, 3, 0, 0), 1);
            j = j + 1;
        }
        alg_op(8, 1, K_VEC, 0);
        j = 0;
        while (j < cols) { alg_op(8, 2, ro_pn_get(cbuf, j), 0); j = j + 1; }
        let out = alg_op(8, 3, 0, 0);
        ro_rel(mark);
        return out;
    }
    if (sub == 7) {
        let cc = sl_alg_cont_unbox(a);
        if (nt_modmul(6, cc, -28) == 0) {
            solve_err("det 需要方阵");
            return 0;
        }
        let n = nden(cc);
        let i = 1;
        while (i <= n) {
            if (nden(alg_op(8, 4, cc, i)) != n) {
                solve_err("det 需要方阵");
                return 0;
            }
            i = i + 1;
        }
        let d = 0;
        if (nt_modmul(8, cc, -28) == 1) { d = nt_modmul(7, cc, -28); }
        else { d = sl_det_nxn(cc); }
        if (d == 0) {
            solve_err("det 需要方阵");
            return 0;
        }
        return d;
    }
    if (sub == 8) {
        let ca = sl_alg_cont_unbox(a);
        let cb = sl_alg_cont_unbox(b);
        if (alg_op(63, 18, ca, 0) == 0 || alg_op(63, 18, cb, 0) == 0) {
            solve_err("cat 需要两个容器");
            return 0;
        }
        let kd = K_LIST;
        if (nk(ca) == K_VEC && nk(cb) == K_VEC) { kd = K_VEC; }
        alg_op(8, 1, kd, 0);
        let j = 1;
        while (j <= nden(ca)) { alg_op(8, 2, alg_op(8, 4, ca, j), 0); j = j + 1; }
        j = 1;
        while (j <= nden(cb)) { alg_op(8, 2, alg_op(8, 4, cb, j), 0); j = j + 1; }
        return alg_op(8, 3, 0, 0);
    }
    if (sub == 9) {
        let ca = sl_alg_cont_unbox(a);
        let cb = sl_alg_cont_unbox(b);
        if (alg_op(63, 18, ca, 0) == 0 || alg_op(63, 18, cb, 0) == 0 || nk(ca) != nk(cb)) {
            solve_err("容器形状不匹配");
            return 0;
        }
        if (nden(ca) != nden(cb)) {
            solve_err("向量长度不匹配");
            return 0;
        }
        return sl_alg_cont_dot_rec(ca, cb);
    }
    if (sub == 10) {
        if (nt_modmul(4, a, -28) == 0) {
            solve_err("矩阵行长度不一致");
            return 0;
        }
        let rows = nden(a);
        let cols = nden(alg_op(8, 4, a, 1));
        if (cols != nden(b)) {
            solve_err("矩阵与向量尺寸不匹配");
            return 0;
        }
        let mark = ro_mark();
        let buf = ro_pnew(rows + 1);
        let i = 1;
        while (i <= rows) {
            let row = alg_op(8, 4, a, i);
            let sum = mknum(0, 1);
            let j = 1;
            while (j <= cols) {
                let p = mkmul(alg_op(8, 4, row, j), alg_op(8, 4, b, j));
                if (p == 0) { ro_rel(mark); return 0; }
                sum = mkadd(sum, p);
                j = j + 1;
            }
            ro_raw_set(buf, i - 1, sum, 1);
            i = i + 1;
        }
        alg_op(8, 1, K_VEC, 0);
        i = 0;
        while (i < rows) { alg_op(8, 2, ro_pn_get(buf, i), 0); i = i + 1; }
        let out = alg_op(8, 3, 0, 0);
        ro_rel(mark);
        return out;
    }
    if (sub == 11) {
        if (nt_modmul(4, a, -28) == 0 || nt_modmul(4, b, -28) == 0) {
            solve_err("矩阵行长度不一致");
            return 0;
        }
        let rows = nden(a);
        let cols = nden(alg_op(8, 4, a, 1));
        let brows = nden(b);
        let bcols = nden(alg_op(8, 4, b, 1));
        if (cols != brows) {
            solve_err("矩阵尺寸不匹配");
            return 0;
        }
        let mark = ro_mark();
        let rbuf = ro_pnew(rows + 1);
        let cbuf = ro_pnew(bcols + 1);
        let i = 1;
        while (i <= rows) {
            let row = alg_op(8, 4, a, i);
            let j = 1;
            while (j <= bcols) {
                let sum = mknum(0, 1);
                let k = 1;
                while (k <= cols) {
                    let brow = alg_op(8, 4, b, k);
                    let p = mkmul(alg_op(8, 4, row, k), alg_op(8, 4, brow, j));
                    if (p == 0) { ro_rel(mark); return 0; }
                    sum = mkadd(sum, p);
                    k = k + 1;
                }
                ro_raw_set(cbuf, j - 1, sum, 1);
                j = j + 1;
            }
            alg_op(8, 1, K_VEC, 0);
            j = 0;
            while (j < bcols) { alg_op(8, 2, ro_pn_get(cbuf, j), 0); j = j + 1; }
            ro_raw_set(rbuf, i - 1, alg_op(8, 3, 0, 0), 1);
            i = i + 1;
        }
        alg_op(8, 1, K_VEC, 0);
        i = 0;
        while (i < rows) { alg_op(8, 2, ro_pn_get(rbuf, i), 0); i = i + 1; }
        let out = alg_op(8, 3, 0, 0);
        ro_rel(mark);
        return out;
    }
    if (sub == 12) {
        if (nk(a) == K_VEC && nk(b) == K_VEC) {
            let ra = nt_modmul(4, a, -28);
            let rb = nt_modmul(4, b, -28);
            if ((nt_modmul(5, a, -28) == 1 && ra == 0) || (nt_modmul(5, b, -28) == 1 && rb == 0)) {
                solve_err("矩阵行长度不一致");
                return 0;
            }
            if (ra == 1 && rb == 1) { return sl_alg_cont_op(11, a, b); }
            if (ra == 1) { return sl_alg_cont_op(10, a, b); }
            if (rb == 1) {
                solve_err("不支持向量乘矩阵");
                return 0;
            }
            return sl_alg_cont_op(9, a, b);
        }
        if (nk(a) == K_LIST && nk(b) == K_LIST) {
            return sl_alg_cont_op(4, a, b);
        }
        solve_err("容器乘法不支持");
        return 0;
    }
    if (sub == 13) {
        let rows = nden(a);
        let cols = nden(alg_op(8, 4, a, 1));
        if (rows != cols) {
            solve_err("矩阵尺寸不匹配");
            return 0;
        }
        if (b == 0) {
            let mark = ro_mark();
            let rbuf = ro_pnew(rows + 1);
            let i = 1;
            while (i <= rows) {
                alg_op(8, 1, K_VEC, 0);
                let j = 1;
                while (j <= rows) {
                    if (i == j) { alg_op(8, 2, mknum(1, 1), 0); }
                    else { alg_op(8, 2, mknum(0, 1), 0); }
                    j = j + 1;
                }
                ro_raw_set(rbuf, i - 1, alg_op(8, 3, 0, 0), 1);
                i = i + 1;
            }
            alg_op(8, 1, K_VEC, 0);
            i = 0;
            while (i < rows) { alg_op(8, 2, ro_pn_get(rbuf, i), 0); i = i + 1; }
            let id_m = alg_op(8, 3, 0, 0);
            ro_rel(mark);
            return id_m;
        }
        let base_m = a;
        let exp_e = b;
        if (exp_e < 0) {
            base_m = linalg_main(4, a, 0);
            if (base_m == 0) { return 0; }
            exp_e = 0 - exp_e;
        }
        if (exp_e == 1) { return base_m; }
        let acc = 0;
        let cur_m = base_m;
        while (exp_e > 0) {
            if (exp_e % 2 == 1) {
                if (acc == 0) { acc = cur_m; }
                else {
                    acc = sl_alg_cont_op(11, acc, cur_m);
                    if (acc == 0) { return 0; }
                }
                exp_e = (exp_e - 1) / 2;
            } else {
                exp_e = exp_e / 2;
            }
            if (exp_e > 0) {
                cur_m = sl_alg_cont_op(11, cur_m, cur_m);
                if (cur_m == 0) { return 0; }
            }
        }
        return acc;
    }
    return 0;
}

# ---- Quadratic surd binary exponentiation (op 69) -----------------------

fn sl_nt_pow_u(b_str, e_int) {
    let acc = "1";
    let base = alg_op(63, 13, b_str, 1);
    let ee = e_int;
    while (ee > 0) {
        if ((ee % 2) == 1) { acc = nt_mul(acc, base); }
        ee = (ee - (ee % 2)) / 2;
        if (ee > 0) { base = nt_mul(base, base); }
    }
    return acc;
}

fn sl_surd_qnorm(q) {
    let qa = alg_op(63, 13, ro_pn_get(q, 0), 1);
    let qb = alg_op(63, 13, ro_pn_get(q, 1), 1);
    let qc = alg_op(63, 13, ro_pn_get(q, 2), 1);
    if (nt_cmp(qc, "0") < 0) {
        qc = nt_abs(qc);
        qa = nt_sub("0", qa);
        qb = nt_sub("0", qb);
    }
    if (nt_cmp(qc, "1") != 0) {
        let g = nt_gcd(nt_abs(qa), qc);
        if (nt_cmp(g, "1") != 0 && nt_cmp(g, "0") != 0) {
            g = nt_gcd(g, nt_abs(qb));
            if (nt_cmp(g, "1") != 0 && nt_cmp(g, "0") != 0) {
                qa = nt_div(qa, g);
                qb = nt_div(qb, g);
                qc = nt_div(qc, g);
            }
        }
    }
    ro_raw_set(q, 0, qa, 0);
    ro_raw_set(q, 1, qb, 0);
    ro_raw_set(q, 2, qc, 0);
    return 1;
}

fn sl_surd_rat_fac(f, rat_pid) {
    let fk = nk(f);
    let fn_s = "1";
    let fd_s = "1";
    let hit = 0;
    if (fk == K_NUM) {
        fn_s = alg_op(63, 8, nnum(f), 0);
        fd_s = alg_op(63, 8, nden(f), 0);
        hit = 1;
    } else {
    if (fk == K_BIG) {
        fn_s = alg_op(63, 13, ntxt(f), 1);
        fd_s = "1";
        hit = 1;
    } else {
    if (fk == K_POW && nden(f) == 1 && (nk(na(f)) == K_BIG || (nk(na(f)) == K_NUM && nden(na(f)) == 1))) {
        let btxt = "";
        if (nk(na(f)) == K_BIG) { btxt = alg_op(63, 13, ntxt(na(f)), 1); }
        else { btxt = alg_op(63, 8, nnum(na(f)), 0); }
        let pe = nnum(f);
        if (sl_ap_abs(pe) > 10000) { return 0; }
        if (pe > 0) { fn_s = sl_nt_pow_u(btxt, pe); fd_s = "1"; }
        else {
            if (pe < 0) { fn_s = "1"; fd_s = sl_nt_pow_u(btxt, 0 - pe); }
        }
        hit = 1;
    }}}
    if (hit == 0) { return 0; }
    let cn = ro_pn_get(rat_pid, 0);
    let cd = ro_pd_get(rat_pid, 0);
    ro_pset(rat_pid, 0, nt_mul(cn, fn_s), nt_mul(cd, fd_s));
    return 1;
}

fn sl_surd_scan_outer_mul(f0, sc_pid) {
    if (nk(f0) == K_MUL) {
        if (sl_surd_scan_outer_mul(na(f0), sc_pid) == 0) { return 0; }
        return sl_surd_scan_outer_mul(nb(f0), sc_pid);
    }
    if (sl_surd_rat_fac(f0, sc_pid) == 1) { return 1; }
    if (nk(f0) == K_ADD && ro_pn_get(sc_pid, 1) == 0) {
        ro_raw_set(sc_pid, 1, f0, 0);
        return 1;
    }
    return 0;
}

fn sl_surd_scan_term(y, t_pid) {
    let yk = nk(y);
    if (yk == K_MUL) {
        if (sl_surd_scan_term(na(y), t_pid) == 0) { return 0; }
        return sl_surd_scan_term(nb(y), t_pid);
    }
    if (sl_surd_rat_fac(y, t_pid) == 1) { return 1; }
    if (yk == K_SQRT && ro_pd_get(t_pid, 1) == 0 && nk(na(y)) == K_NUM && nden(na(y)) == 1 && nnum(na(y)) > 1) {
        ro_raw_set(t_pid, 1, nnum(na(y)), 1);
        return 1;
    }
    return 0;
}

fn sl_surd_scan_add(x, acc_pid, t_pid) {
    if (nk(x) == K_ADD) {
        if (sl_surd_scan_add(na(x), acc_pid, t_pid) == 0) { return 0; }
        return sl_surd_scan_add(nb(x), acc_pid, t_pid);
    }
    ro_pset(t_pid, 0, "1", "1");
    ro_raw_set(t_pid, 1, 0, 0);
    if (sl_surd_scan_term(x, t_pid) == 0) { return 0; }
    let tn = ro_pn_get(t_pid, 0);
    let td = ro_pd_get(t_pid, 0);
    let rad_d = ro_pn_get(t_pid, 1);
    let rad_cnt = ro_pd_get(t_pid, 1);
    if (rad_cnt == 0) {
        let an = ro_pn_get(acc_pid, 0);
        let ad = ro_pd_get(acc_pid, 0);
        ro_pset(acc_pid, 0, nt_add(nt_mul(an, td), nt_mul(tn, ad)), nt_mul(ad, td));
        return 1;
    }
    let cur_dd = ro_pn_get(acc_pid, 2);
    if (cur_dd == 0) { ro_raw_set(acc_pid, 2, rad_d, 0); }
    else { if (cur_dd != rad_d) { return 0; } }
    let bn = ro_pn_get(acc_pid, 1);
    let bd = ro_pd_get(acc_pid, 1);
    ro_pset(acc_pid, 1, nt_add(nt_mul(bn, td), nt_mul(tn, bd)), nt_mul(bd, td));
    return 1;
}

fn sl_surd_extract_quad(node, q_out) {
    let nk0 = nk(node);
    if (nk0 != K_ADD && nk0 != K_MUL) { return 0; }
    let mark = ro_mark();
    let sc = ro_pnew(2);
    ro_pset(sc, 0, "1", "1");
    ro_raw_set(sc, 1, 0, 0);
    let sum_nd = node;
    if (nk0 == K_MUL) {
        if (sl_surd_scan_outer_mul(node, sc) == 0) { ro_rel(mark); return 0; }
        sum_nd = ro_pn_get(sc, 1);
        if (sum_nd == 0 || nt_cmp(ro_pn_get(sc, 0), "0") == 0) { ro_rel(mark); return 0; }
    }
    let acc = ro_pnew(3);
    ro_pset(acc, 0, "0", "1");
    ro_pset(acc, 1, "0", "1");
    ro_raw_set(acc, 2, 0, 0);
    let tmp = ro_pnew(2);
    if (sl_surd_scan_add(sum_nd, acc, tmp) == 0) { ro_rel(mark); return 0; }
    let dd = ro_pn_get(acc, 2);
    let bn = ro_pn_get(acc, 1);
    if (dd <= 1 || nt_cmp(bn, "0") == 0) { ro_rel(mark); return 0; }
    let scn = ro_pn_get(sc, 0);
    let scd = ro_pd_get(sc, 0);
    if (nt_cmp(scn, "1") != 0 || nt_cmp(scd, "1") != 0) {
        ro_pset(acc, 0, nt_mul(ro_pn_get(acc, 0), scn), nt_mul(ro_pd_get(acc, 0), scd));
        ro_pset(acc, 1, nt_mul(bn, scn), nt_mul(ro_pd_get(acc, 1), scd));
    }
    let an = ro_pn_get(acc, 0);
    let ad = ro_pd_get(acc, 0);
    bn = ro_pn_get(acc, 1);
    let bd = ro_pd_get(acc, 1);
    if (nt_cmp(bn, "0") == 0) { ro_rel(mark); return 0; }
    let gab = nt_gcd(ad, bd);
    let lcm = nt_mul(nt_div(ad, gab), bd);
    let qa = nt_mul(an, nt_div(lcm, ad));
    let qb = nt_mul(bn, nt_div(lcm, bd));
    ro_raw_set(q_out, 0, qa, 0);
    ro_raw_set(q_out, 1, qb, 0);
    ro_raw_set(q_out, 2, lcm, 0);
    ro_raw_set(q_out, 3, dd, 0);
    sl_surd_qnorm(q_out);
    ro_rel(mark);
    return 1;
}

fn sl_surd_qmul(dst, q1, q2, dd, dstr) {
    let a1 = ro_pn_get(q1, 0);
    let b1 = ro_pn_get(q1, 1);
    let c1 = ro_pn_get(q1, 2);
    let a2 = ro_pn_get(q2, 0);
    let b2 = ro_pn_get(q2, 1);
    let c2 = ro_pn_get(q2, 2);
    if (dd <= 1000 && nt_len(a1) <= 6 && nt_len(b1) <= 6 && nt_len(c1) <= 7 && nt_len(a2) <= 6 && nt_len(b2) <= 6 && nt_len(c2) <= 7) {
        let va1 = a1 + 0;
        let vb1 = b1 + 0;
        let va2 = a2 + 0;
        let vb2 = b2 + 0;
        ro_raw_set(dst, 0, alg_op(63, 8, va1 * va2 + vb1 * vb2 * dd, 0), 0);
        ro_raw_set(dst, 1, alg_op(63, 8, va1 * vb2 + vb1 * va2, 0), 0);
        ro_raw_set(dst, 2, alg_op(63, 8, (c1 + 0) * (c2 + 0), 0), 0);
    } else {
        let qa = nt_add(nt_mul(a1, a2), nt_mul(nt_mul(b1, b2), dstr));
        let qb = nt_add(nt_mul(a1, b2), nt_mul(b1, a2));
        let qc = nt_mul(c1, c2);
        ro_raw_set(dst, 0, qa, 0);
        ro_raw_set(dst, 1, qb, 0);
        ro_raw_set(dst, 2, qc, 0);
    }
    return sl_surd_qnorm(dst);
}

fn sl_surd_power(base, e) {
    let mark = ro_mark();
    let qb = ro_pnew(4);
    if (sl_surd_extract_quad(base, qb) == 0) {
        ro_rel(mark);
        return 0;
    }
    let dd = ro_pn_get(qb, 3);
    let dstr = alg_op(63, 8, dd, 0);
    let ee = e;
    if (ee < 0) {
        let qa0 = ro_pn_get(qb, 0);
        let qb0 = ro_pn_get(qb, 1);
        let qc0 = ro_pn_get(qb, 2);
        let delta = nt_sub(nt_mul(qa0, qa0), nt_mul(nt_mul(qb0, qb0), dstr));
        if (nt_cmp(delta, "0") == 0) {
            ro_rel(mark);
            solve_err("除数为零");
            return 0;
        }
        ro_raw_set(qb, 0, nt_mul(qc0, qa0), 0);
        ro_raw_set(qb, 1, nt_sub("0", nt_mul(qc0, qb0)), 0);
        ro_raw_set(qb, 2, delta, 0);
        sl_surd_qnorm(qb);
        ee = 0 - ee;
    }
    let qr = ro_pnew(4);
    let has_r = 0;
    while (ee > 0) {
        if ((ee % 2) == 1) {
            if (has_r == 0) {
                ro_raw_set(qr, 0, ro_pn_get(qb, 0), 0);
                ro_raw_set(qr, 1, ro_pn_get(qb, 1), 0);
                ro_raw_set(qr, 2, ro_pn_get(qb, 2), 0);
                has_r = 1;
            } else {
                sl_surd_qmul(qr, qr, qb, dd, dstr);
            }
        }
        ee = (ee - (ee % 2)) / 2;
        if (ee > 0) {
            sl_surd_qmul(qb, qb, qb, dd, dstr);
        }
    }
    let ra = ro_pn_get(qr, 0);
    let rb = ro_pn_get(qr, 1);
    let rc = ro_pn_get(qr, 2);
    ro_rel(mark);
    if (nt_cmp(ra, "0") == 0 && nt_cmp(rb, "0") == 0) {
        return mknum(0, 1);
    }
    let result = 0;
    if (nt_cmp(ra, "0") != 0) {
        result = nt_modmul(ra, rc, -18);
    }
    if (nt_cmp(rb, "0") != 0) {
        let bt = nt_modmul(rb, rc, -18);
        let sv = alg_op(1, K_SQRT, mknum(dd, 1), 0);
        let term = mkmul(bt, sv);
        if (result == 0) { result = term; }
        else { result = mkadd(result, term); }
    }
    return result;
}

# ---- Interval real sign evaluator for constant expressions (op 70) ------

fn sl_cx_pow_iv(va, ra, e, out_p, eps) {
    if (e == 0) {
        ro_raw_set(out_p, 0, 1, 0);
        return 1;
    }
    let ava = sl_ap_abs(va);
    if (e < 0 && ava <= ra) { return 0; }
    nt_modmul(1, 0, -36);
    let v = nt_modmul(va, e, -32);
    if (nt_modmul(0, 0, -11) == 0) { return 0; }
    let r = 0;
    if (e > 0) {
        nt_modmul(1, 0, -36);
        let up = nt_modmul(ava + ra, e, -32);
        if (nt_modmul(0, 0, -11) == 0) { return 0; }
        let loa = ava - ra;
        if (loa < 0) { loa = 0; }
        nt_modmul(1, 0, -36);
        let lo = nt_modmul(loa, e, -32);
        if (nt_modmul(0, 0, -11) == 0) { return 0; }
        r = (up - lo) + eps * sl_ap_abs(v);
    } else {
        nt_modmul(1, 0, -36);
        let up2 = sl_ap_abs(nt_modmul(ava - ra, e, -32));
        if (nt_modmul(0, 0, -11) == 0) { return 0; }
        nt_modmul(1, 0, -36);
        let lo2 = sl_ap_abs(nt_modmul(ava + ra, e, -32));
        if (nt_modmul(0, 0, -11) == 0) { return 0; }
        r = (up2 - lo2) + eps * sl_ap_abs(v);
    }
    ro_raw_set(out_p, 0, v, r);
    return 1;
}

fn sl_cx_iv_rec(n, out_p, eps) {
    if (n == 0) { return 0; }
    let k = nk(n);
    let v = 0;
    let r = 0;
    if (k == K_NUM) {
        v = nnum(n) / nden(n);
        if (nden(n) == 1) { r = 0; } else { r = eps * sl_ap_abs(v); }
    } else {
    if (k == K_FLOAT) {
        v = nnum(n);
        if (nt_modmul(3, v, -31) == 1) { return 0; }
        r = eps * sl_ap_abs(v);
    } else {
    if (k == K_BIG || (k == K_VAR && alg_op(63, 16, n, 0) == 1)) {
        v = ntxt(n) + 0;
        if (nt_modmul(3, v, -31) == 1) { return 0; }
        r = eps * sl_ap_abs(v);
    } else {
    if (k == K_BIGFLOAT) {
        v = nnum(n) * alg_op(64, 8, 9, nden(n) * alg_op(64, 8, 2, 10));
        if (nt_modmul(3, v, -31) == 1 || (nnum(n) != 0 && v == 0)) { return 0; }
        r = eps * sl_ap_abs(v);
    } else {
    if (k == K_PI) {
        v = "3.141592653589793" + 0;
        r = "0.00000000000001" + 0;
    } else {
    if (k == K_E) {
        v = "2.718281828459045" + 0;
        r = "0.00000000000001" + 0;
    } else {
    if (k == K_EULERGAMMA) {
        v = "0.5772156649015329" + 0;
        r = "0.00000000000001" + 0;
    } else {
    if (k == K_ROOTOF) {
        if (nnum(n) > nden(n)) { return 0; }
        v = nt_modmul(1, n, -31);
        if (nt_modmul(0, 0, -11) == 0) { return 0; }
        r = ("0.0000000000001" + 0) * (sl_ap_abs(v) + 1);
    } else {
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        let m2 = ro_mark();
        let pa = ro_pnew(1);
        let pb = ro_pnew(1);
        if (sl_cx_iv_rec(na(n), pa, eps) == 0 || sl_cx_iv_rec(nb(n), pb, eps) == 0) {
            ro_rel(m2);
            return 0;
        }
        let va = ro_pn_get(pa, 0);
        let ra = ro_pd_get(pa, 0);
        let vb = ro_pn_get(pb, 0);
        let rb = ro_pd_get(pb, 0);
        ro_rel(m2);
        if (k == K_ADD) {
            v = va + vb;
            r = ra + rb + eps * (sl_ap_abs(va) + sl_ap_abs(vb) + sl_ap_abs(v));
        } else {
        if (k == K_MUL) {
            v = va * vb;
            if (va != 0 && vb != 0 && v == 0) { return 0; }
            r = sl_ap_abs(va) * rb + sl_ap_abs(vb) * ra + ra * rb + eps * sl_ap_abs(v);
        } else {
            let eb = nb(n);
            if (nk(eb) == K_NUM && nden(eb) == 1) {
                if (sl_cx_pow_iv(va, ra, nnum(eb), out_p, eps) == 0) { return 0; }
                v = ro_pn_get(out_p, 0);
                r = ro_pd_get(out_p, 0);
            } else {
                if (va - ra <= 0) { return 0; }
                nt_modmul(2, 0, -36);
                v = nt_modmul(va, vb, -32);
                if (nt_modmul(0, 0, -11) == 0) { return 0; }
                let lna = alg_op(64, 8, 2, va + ra);
                let lnb = alg_op(64, 8, 2, va - ra);
                let mln = sl_ap_abs(lna);
                if (sl_ap_abs(lnb) > mln) { mln = sl_ap_abs(lnb); }
                let dest = sl_ap_abs(vb) * (ra / (va - ra)) + rb * mln;
                if (dest > ("0.5" + 0)) { return 0; }
                r = sl_ap_abs(v) * (2 * dest + eps) + eps * sl_ap_abs(v);
            }
        }}
    } else {
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN) {
        let m1 = ro_mark();
        let pa = ro_pnew(1);
        if (sl_cx_iv_rec(na(n), pa, eps) == 0) { ro_rel(m1); return 0; }
        let va = ro_pn_get(pa, 0);
        let ra = ro_pd_get(pa, 0);
        ro_rel(m1);
        let tiny = "0.0000000001" + 0;
        if (k == K_POW) {
            if (sl_cx_pow_iv(va, ra, nnum(n), out_p, eps) == 0) { return 0; }
            v = ro_pn_get(out_p, 0);
            r = ro_pd_get(out_p, 0);
        } else {
        if (k == K_SGN) {
            if (sl_ap_abs(va) <= ra) { return 0; }
            if (va > 0) { v = 1; } else { v = -1; }
            r = 0;
        } else {
        if (k == K_SQRT) {
            if (va - ra < 0) { return 0; }
            v = alg_op(64, 8, 1, va);
            r = alg_op(64, 8, 1, va + ra) - alg_op(64, 8, 1, va - ra) + eps * v;
        } else {
        if (k == K_ABS) {
            v = sl_ap_abs(va);
            r = ra + eps * v;
        } else {
        if (k == K_EXP) {
            v = alg_op(64, 8, 9, va);
            if (v == 0 || ra > ("0.5" + 0)) { return 0; }
            r = alg_op(64, 8, 9, va + ra) - alg_op(64, 8, 9, va - ra) + eps * v;
        } else {
        if (k == K_LN) {
            if (va - ra <= 0) { return 0; }
            v = alg_op(64, 8, 2, va);
            r = alg_op(64, 8, 2, va + ra) - alg_op(64, 8, 2, va - ra) + eps * (sl_ap_abs(v) + 1);
        } else {
        if (k == K_LOG) {
            if (va - ra <= 0) { return 0; }
            v = alg_op(64, 8, 3, va);
            r = alg_op(64, 8, 3, va + ra) - alg_op(64, 8, 3, va - ra) + eps * (sl_ap_abs(v) + 1);
        } else {
        if (k == K_SIN || k == K_COS || k == K_ATAN) {
            v = nt_modmul(100 + k, va, -31);
            if (nt_modmul(0, 0, -11) == 0) { return 0; }
            r = ra + tiny;
        } else {
        if (k == K_TAN) {
            v = nt_modmul(100 + k, va, -31);
            if (nt_modmul(0, 0, -11) == 0 || nt_modmul(3, v, -31) == 1 || sl_ap_abs(v) > 100000000) { return 0; }
            let d_est = (1 + (sl_ap_abs(v) + 1) * (sl_ap_abs(v) + 1)) * ra;
            if (d_est > ("0.5" + 0)) { return 0; }
            r = d_est + tiny * (1 + v * v);
        } else {
        if (k == K_ASIN || k == K_ACOS) {
            let bnd = sl_ap_abs(va) + ra;
            if (bnd >= 1) { return 0; }
            v = nt_modmul(100 + k, va, -31);
            if (nt_modmul(0, 0, -11) == 0) { return 0; }
            r = ra / alg_op(64, 8, 1, 1 - bnd * bnd) + tiny;
        } else {
            return 0;
        }}}}}}}}}}
    } else {
        return 0;
    }}}}}}}}}}
    if (nt_modmul(3, v, -31) == 1 || nt_modmul(3, r, -31) == 1) { return 0; }
    ro_raw_set(out_p, 0, v, r);
    return 1;
}

fn sl_cx_real_sign_iv(id) {
    let mark = ro_mark();
    let out_p = ro_pnew(1);
    let eps = "0.000000000001" + 0;
    let ok = sl_cx_iv_rec(id, out_p, eps);
    if (ok == 1) {
        let fv = ro_pn_get(out_p, 0);
        let fr = ro_pd_get(out_p, 0);
        ro_rel(mark);
        if (fv + fr < 0) { return -1; }
        if (fv - fr > 0) { return 1; }
        return 4;
    }
    ro_rel(mark);
    let bf = nt_modmul(2, id, -31);
    if (bf != 0 && nk(bf) == K_BIGFLOAT && nt_modmul(3, nnum(bf), -31) == 0) {
        if (nnum(bf) < 0) { return -1; }
        if (nnum(bf) > 0) { return 1; }
    }
    return 4;
}

# ---- BigFloat arithmetic (op 71) ----------------------------------------

fn sl_bf_norm_pair(p) {
    let m = ro_pn_get(p, 0);
    let es = ro_pd_get(p, 0);
    if (alg_op(64, 8, 5, m) == 0) {
        solve_err("数值不是有限数");
        return 0;
    }
    if (m == 0) {
        ro_raw_set(p, 0, 0, "0");
        return 1;
    }
    let de = 0;
    while (sl_ap_abs(m) >= 10) { m = m / 10; de = de + 1; }
    while (sl_ap_abs(m) < 1) { m = m * 10; de = de - 1; }
    if (de != 0) {
        es = alg_op(63, 13, nt_add(es, alg_op(63, 8, de, 0)), 1);
    }
    ro_raw_set(p, 0, m, es);
    return 1;
}

fn sl_mk_bf_op(sub, a, b) {
    let mark = ro_mark();
    let p1 = ro_pnew(1);
    if (sub == 1) {
        nt_modmul(1, a, -29);
        nt_modmul(2, b, -29);
        let m1 = nt_modmul(3, 1, -29);
        let es1 = nt_modmul(3, 3, -29);
        let m2 = nt_modmul(3, 4, -29);
        let es2 = nt_modmul(3, 6, -29);
        ro_raw_set(p1, 0, m1 * m2, alg_op(63, 13, nt_add(es1, es2), 1));
        if (sl_bf_norm_pair(p1) == 0) { ro_rel(mark); return 0; }
        let fm = ro_pn_get(p1, 0);
        let fes = ro_pd_get(p1, 0);
        ro_rel(mark);
        if (fm == 0) { return mknum(0, 1); }
        return nt_modmul(fm, fes, -30);
    }
    if (sub == 2) {
        nt_modmul(1, a, -29);
        nt_modmul(2, b, -29);
        let p2 = ro_pnew(1);
        ro_raw_set(p1, 0, nt_modmul(3, 1, -29), nt_modmul(3, 3, -29));
        ro_raw_set(p2, 0, nt_modmul(3, 4, -29), nt_modmul(3, 6, -29));
        if (sl_bf_norm_pair(p1) == 0 || sl_bf_norm_pair(p2) == 0) { ro_rel(mark); return 0; }
        let m1 = ro_pn_get(p1, 0);
        let es1 = ro_pd_get(p1, 0);
        let m2 = ro_pn_get(p2, 0);
        let es2 = ro_pd_get(p2, 0);
        if (m1 == 0 && m2 == 0) { ro_rel(mark); return mknum(0, 1); }
        if (m1 == 0) { ro_rel(mark); return nt_modmul(m2, es2, -30); }
        if (m2 == 0) { ro_rel(mark); return nt_modmul(m1, es1, -30); }
        let ce = nt_cmp(es1, es2);
        let e_max = es1;
        if (ce < 0) { e_max = es2; }
        let diff_s = alg_op(63, 13, nt_sub(es1, es2), 1);
        let abs_d = nt_abs(diff_s);
        if (nt_len(abs_d) > 2 || (abs_d + 0) > 22) {
            ro_rel(mark);
            if (ce >= 0) { return nt_modmul(m1, es1, -30); }
            return nt_modmul(m2, es2, -30);
        }
        let d = diff_s + 0;
        let t1 = m1;
        let t2 = m2;
        if (d < 0) { t1 = t1 / nt_modmul(4, 0 - d, -29); }
        else { if (d > 0) { t2 = t2 / nt_modmul(4, d, -29); } }
        ro_raw_set(p1, 0, t1 + t2, e_max);
        if (sl_bf_norm_pair(p1) == 0) { ro_rel(mark); return 0; }
        let fm = ro_pn_get(p1, 0);
        let fes = ro_pd_get(p1, 0);
        ro_rel(mark);
        if (fm == 0) { return mknum(0, 1); }
        return nt_modmul(fm, fes, -30);
    }
    if (sub == 3) {
        if (sl_ap_abs(b) > 100000) {
            ro_rel(mark);
            solve_err("指数过大");
            return 0;
        }
        nt_modmul(1, a, -29);
        let m0 = nt_modmul(3, 1, -29);
        let es0 = nt_modmul(3, 3, -29);
        if (m0 == 0) {
            ro_rel(mark);
            if (b <= 0) { return alg_op(5, 0, 0, 0); }
            return mknum(0, 1);
        }
        if (b == 0) { ro_rel(mark); return mknum(1, 1); }
        if (b == 1) { ro_rel(mark); return a; }
        let neg = 0;
        if (m0 < 0 && (sl_ap_abs(b) % 2) == 1) { neg = 1; }
        let bm = sl_ap_abs(m0);
        let bes = es0;
        let ee = b;
        if (ee < 0) {
            bm = 1 / bm;
            bes = alg_op(63, 13, nt_sub("0", bes), 1);
            while (bm < 1) { bm = bm * 10; bes = alg_op(63, 13, nt_sub(bes, "1"), 1); }
            while (bm >= 10) { bm = bm / 10; bes = alg_op(63, 13, nt_add(bes, "1"), 1); }
            ee = 0 - ee;
        }
        let rm = 1;
        let res = "0";
        while (ee > 0) {
            if ((ee % 2) == 1) {
                rm = rm * bm;
                res = alg_op(63, 13, nt_add(res, bes), 1);
                while (rm >= 10) { rm = rm / 10; res = alg_op(63, 13, nt_add(res, "1"), 1); }
            }
            ee = (ee - (ee % 2)) / 2;
            if (ee > 0) {
                bm = bm * bm;
                bes = alg_op(63, 13, nt_add(bes, bes), 1);
                while (bm >= 10) { bm = bm / 10; bes = alg_op(63, 13, nt_add(bes, "1"), 1); }
            }
        }
        if (neg == 1) { rm = 0 - rm; }
        ro_raw_set(p1, 0, rm, res);
        if (sl_bf_norm_pair(p1) == 0) { ro_rel(mark); return 0; }
        let fm = ro_pn_get(p1, 0);
        let fes = ro_pd_get(p1, 0);
        ro_rel(mark);
        if (fm == 0) { return mknum(0, 1); }
        return nt_modmul(fm, fes, -30);
    }
    ro_rel(mark);
    return 0;
}

# ---- Exact sign analysis (op 72 & 73) -----------------------------------

fn sl_sg_add(sa, sb) {
    if (sa == 5 || sb == 5) { return 5; }
    if (sa == 4 || sb == 4) { return 4; }
    if (sa == 0) { return sb; }
    if (sb == 0) { return sa; }
    if (sa == 1) {
        if (sb == 1 || sb == 2) { return 1; }
        return 4;
    }
    if (sa == -1) {
        if (sb == -1 || sb == 3) { return -1; }
        return 4;
    }
    if (sa == 2) {
        if (sb == 1) { return 1; }
        if (sb == 2) { return 2; }
        return 4;
    }
    if (sa == 3) {
        if (sb == -1) { return -1; }
        if (sb == 3) { return 3; }
        return 4;
    }
    return 4;
}

fn sl_sg_mul(sa, sb) {
    if (sa == 5 || sb == 5) { return 5; }
    if (sa == 0 || sb == 0) { return 0; }
    if (sa == 4 || sb == 4) { return 4; }
    let na0 = 0;
    if (sa == -1 || sa == 3) { na0 = 1; }
    let nb0 = 0;
    if (sb == -1 || sb == 3) { nb0 = 1; }
    let wa = 0;
    if (sa == 2 || sa == 3) { wa = 1; }
    let wb = 0;
    if (sb == 2 || sb == 3) { wb = 1; }
    if (wa == 1 || wb == 1) {
        if (na0 != nb0) { return 3; }
        return 2;
    }
    if (na0 != nb0) { return -1; }
    return 1;
}

fn sl_sg_pow_int(cs, e) {
    if (cs == 5) { return 5; }
    if (e == 0) {
        if (cs == 0 || cs == 4) { return 4; }
        return 1;
    }
    if ((e % 2) == 0) {
        if (cs == 0) {
            if (e > 0) { return 0; }
            return 4;
        }
        if (cs == 1 || cs == -1) { return 1; }
        return 2;
    }
    if (cs == 0 && e < 0) { return 4; }
    return cs;
}

fn sl_sg_trig_offset(c_node) {
    if (c_node == 0) { return 4; }
    let ck = nk(c_node);
    if (ck == K_NUM) {
        let c = nnum(c_node) / nden(c_node);
        if (c > 1) { return 1; }
        if (c == 1) { return 2; }
        if (c < -1) { return -1; }
        if (c == -1) { return 3; }
        return 4;
    }
    if (ck == K_FLOAT) {
        let c = nnum(c_node);
        if (nt_modmul(3, c, -31) == 1) { return 4; }
        if (c > 1) { return 1; }
        if (c == 1) { return 2; }
        if (c < -1) { return -1; }
        if (c == -1) { return 3; }
        return 4;
    }
    if (ck == K_PI || ck == K_E || ck == K_EULERGAMMA) { return 1; }
    if (ck == K_ROOTOF && nnum(c_node) <= nden(c_node)) {
        if (nt_modmul(7, c_node, -33) == 1) { return 1; }
        if (nt_modmul(8, c_node, -33) == -1) { return -1; }
        return 4;
    }
    if (ck == K_INF) {
        if (nnum(c_node) < 0) { return -1; }
        return 1;
    }
    if (ck == K_BIG || (ck == K_VAR && alg_op(63, 16, c_node, 0) == 1)) {
        let r12 = nt_modmul(12, c_node, -28);
        if (r12 == 0) { return 4; }
        return r12;
    }
    if (ck == K_BIGFLOAT) {
        let m = nnum(c_node);
        if (nt_modmul(3, m, -31) == 1 || m == 0) { return 4; }
        if (nden(c_node) > 0) {
            if (m > 0) { return 1; }
            return -1;
        }
        if (nden(c_node) == 0) {
            if (m > 1) { return 1; }
            if (m == 1) { return 2; }
            if (m < -1) { return -1; }
            if (m == -1) { return 3; }
        }
        return 4;
    }
    return 4;
}

fn sl_sg_is_out_of_unit(c) {
    if (c == 0) { return 0; }
    let ck = nk(c);
    if (ck == K_NUM) {
        if (sl_ap_abs(nnum(c)) > nden(c)) { return 1; }
        return 0;
    }
    if (ck == K_FLOAT) {
        let v = nnum(c);
        if (nt_modmul(3, v, -31) == 1 || sl_ap_abs(v) > 1) { return 1; }
        return 0;
    }
    if (ck == K_PI || ck == K_E || ck == K_EULERGAMMA || ck == K_INF) { return 1; }
    if (ck == K_ROOTOF && nnum(c) <= nden(c)) {
        if (nt_modmul(7, c, -33) == 1 || nt_modmul(8, c, -33) == -1) { return 1; }
        return 0;
    }
    if (ck == K_BIG || (ck == K_VAR && alg_op(63, 16, c, 0) == 1)) {
        if (nt_modmul(12, c, -28) != 0) { return 1; }
        return 0;
    }
    if (ck == K_BIGFLOAT) {
        let m = nnum(c);
        if (nt_modmul(3, m, -31) == 1) { return 1; }
        if (nden(c) > 0 && m != 0) { return 1; }
        if (nden(c) == 0 && sl_ap_abs(m) > 1) { return 1; }
        return 0;
    }
    return 0;
}

fn sl_sg_in_unit_real(c) {
    if (c == 0) { return 0; }
    let ck = nk(c);
    if (ck == K_NUM) {
        if (sl_ap_abs(nnum(c)) <= nden(c)) { return 1; }
        return 0;
    }
    if (ck == K_FLOAT) {
        let v = nnum(c);
        if (nt_modmul(3, v, -31) == 0 && sl_ap_abs(v) <= 1) { return 1; }
        return 0;
    }
    if (ck == K_BIGFLOAT) {
        let m = nnum(c);
        if (nt_modmul(3, m, -31) == 1) { return 0; }
        if (nden(c) < 0 || m == 0) { return 1; }
        if (nden(c) == 0 && sl_ap_abs(m) <= 1) { return 1; }
        return 0;
    }
    if (ck == K_SIN || ck == K_COS) { return 1; }
    if (ck == K_ROOTOF && nnum(c) <= nden(c)) {
        if (nt_modmul(7, c, -33) <= 0 && nt_modmul(8, c, -33) >= 0) { return 1; }
        return 0;
    }
    return 0;
}

fn sl_sign_rec(cur) {
    if (cur == 0) { return 4; }
    let k = nk(cur);
    if ((k == K_ADD || k == K_MUL || k == K_POWE) && na(cur) != 0 && nb(cur) != 0) {
        let sa = sl_sign_rec(na(cur));
        let sb = sl_sign_rec(nb(cur));
        let res = 4;
        if (k == K_ADD) {
            if (sa == 5 || sb == 5) { res = 5; }
            else {
            if (sa != 4 && sb != 4) { res = sl_sg_add(sa, sb); }
            else {
            if ((nk(na(cur)) == K_SIN || nk(na(cur)) == K_COS) && sa == 4) {
                res = sl_sg_trig_offset(nb(cur));
            } else {
            if ((nk(nb(cur)) == K_SIN || nk(nb(cur)) == K_COS) && sb == 4) {
                res = sl_sg_trig_offset(na(cur));
            }}}}
            if (res == 4 && (nk(na(cur)) == K_ROOTOF || nk(nb(cur)) == K_ROOTOF)) {
                let rcmp = 99;
                if (nk(na(cur)) == K_ROOTOF) {
                    rcmp = sl_ro_cmp_atoms(na(cur), mkmul(mknum(-1, 1), nb(cur)));
                } else {
                    rcmp = sl_ro_cmp_atoms(nb(cur), mkmul(mknum(-1, 1), na(cur)));
                }
                if (rcmp == -1 || rcmp == 0 || rcmp == 1) { res = rcmp; }
            }
            if (res == 4 && nt_modmul(0, 0, -33) > 0) {
                res = nt_modmul(1, cur, -33);
            }
            return res;
        }
        if (k == K_MUL) {
            return sl_sg_mul(sa, sb);
        }
        let en = nb(cur);
        if (sa == 5 || sb == 5) { return 5; }
        if (nk(en) == K_NUM && nden(en) == 1) {
            return sl_sg_pow_int(sa, nnum(en));
        }
        if (nt_modmul(0, 0, -33) > 0) {
            let ep = nt_modmul(2, en, -33);
            if (ep >= 2) {
                if (sa != 1 && sa != -1 && sb != 1) { return 4; }
                if (ep == 2) { return sl_sg_pow_int(sa, 2); }
                return sl_sg_pow_int(sa, 3);
            }
        }
        if (sa == 1) { return 1; }
        if (sa == 2) {
            if (sb == 1) { return 2; }
            return 4;
        }
        if (sa == 0) {
            if (sb == 1) { return 0; }
            return 4;
        }
        if (sa == -1 || sa == 3) { return 5; }
        return 4;
    }
    if (k == K_PSI && na(cur) != 0 && nb(cur) != 0) {
        return 4;
    }
    if ((k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_UNKNOWN || k == K_APPROX) && na(cur) != 0) {
        let cs = sl_sign_rec(na(cur));
        if (k == K_SQRT) {
            if (cs == 5 || cs == -1 || cs == 3 || cs == 4) { return 5; }
            if (cs == 0) { return 0; }
            if (cs == 1) { return 1; }
            return 2;
        }
        if (k == K_ABS) {
            if (nk(na(cur)) == K_UN) { return 4; }
            if (cs == 0) { return 0; }
            return 2;
        }
        if (k == K_EXP) {
            if (cs == 5) { return 5; }
            return 1;
        }
        if (k == K_LN || k == K_LOG) {
            if (cs != 1) { return 5; }
            let la = na(cur);
            let lak = nk(la);
            if (lak == K_NUM) {
                if (nnum(la) > nden(la)) { return 1; }
                if (nnum(la) < nden(la)) { return -1; }
                return 0;
            }
            if (lak == K_FLOAT && nt_modmul(3, nnum(la), -31) == 0) {
                if (nnum(la) > 1) { return 1; }
                if (nnum(la) < 1) { return -1; }
                return 0;
            }
            if (lak == K_PI || lak == K_E || lak == K_EULERGAMMA) { return 1; }
            if (lak == K_ROOTOF) { return nt_modmul(7, la, -33); }
            if (nt_modmul(0, 0, -33) > 0) { return nt_modmul(3, la, -33); }
            return 4;
        }
        if (k == K_ASIN || k == K_ACOS) {
            if (cs == 5) { return 5; }
            if (cs == 0 || sl_sg_in_unit_real(na(cur)) == 1) { return 4; }
            return 5;
        }
        if (k == K_ATAN) {
            if (cs == 5) { return 5; }
            if (cs == 1 || cs == -1 || cs == 0) { return cs; }
            return 4;
        }
        if (k == K_SIN || k == K_COS || k == K_TAN) {
            if (cs == 5) { return 5; }
            return 4;
        }
        if (k == K_SGN) {
            if (cs == 5) { return 5; }
            return cs;
        }
        if (k == K_APPROX) { return cs; }
        if (k == K_UNKNOWN) {
            let nm = ntxt(cur);
            if (nm != "re" && nm != "im" && nm != "arg" && cs == 5) { return 5; }
            if (nm == "cosh") { return 1; }
            if (nm == "sinh" || nm == "tanh" || nm == "asinh") { return cs; }
            if (nm == "acosh") {
                let dm1 = mkadd(na(cur), mknum(-1, 1));
                let s_dm1 = sl_sign_rec(dm1);
                if (s_dm1 == 1) { return 1; }
                if (s_dm1 == 0) { return 0; }
                if (s_dm1 == 2) { return 2; }
                if (nt_modmul(0, 0, -33) > 0) {
                    let acs = nt_modmul(3, na(cur), -33);
                    if (acs == 1) { return 1; }
                    if (acs == 2 || acs == 0) { return 2; }
                }
                return 5;
            }
            if (nm == "atanh") {
                let ua = na(cur);
                if (cs == 0) { return 0; }
                if (sl_sg_in_unit_real(ua) == 1 && sl_sg_is_out_of_unit(ua) == 0 && !(nk(ua) == K_NUM && sl_ap_abs(nnum(ua)) == 1 && nden(ua) == 1)) {
                    return cs;
                }
                if (nt_modmul(0, 0, -33) > 0 && nt_modmul(4, ua, -33) == 1) {
                    return cs;
                }
                return 5;
            }
            if (nm == "factorial" && nt_modmul(0, 0, -33) > 0 && nt_modmul(5, na(cur), -33) == 1) {
                return 1;
            }
            if (nm == "zeta" && cs == 1) {
                if (sl_sign_rec(mkadd(na(cur), mknum(-1, 1))) == 1) {
                    return 1;
                }
            }
            return 4;
        }
        if (k == K_POW) {
            if (cs == 5) { return 5; }
            if (nden(cur) == 1) { return sl_sg_pow_int(cs, nnum(cur)); }
            if (cs == 1) { return 1; }
            if (cs == 2) {
                if (nnum(cur) > 0) { return 2; }
                return 4;
            }
            if (cs == 0) {
                if (nnum(cur) > 0) { return 0; }
                return 4;
            }
            return 5;
        }
        return 4;
    }
    if (k == K_NUM) {
        if (nnum(cur) > 0) { return 1; }
        if (nnum(cur) < 0) { return -1; }
        return 0;
    }
    if (k == K_FLOAT) {
        let fv = nnum(cur);
        if (nt_modmul(3, fv, -31) == 1) { return 4; }
        if (fv > 0) { return 1; }
        if (fv < 0) { return -1; }
        return 0;
    }
    if (k == K_BIG) { return nt_modmul(11, cur, -28); }
    if (k == K_BIGFLOAT) {
        let m = nnum(cur);
        if (nt_modmul(3, m, -31) == 1) { return 4; }
        if (m > 0) { return 1; }
        if (m < 0) { return -1; }
        return 0;
    }
    if (k == K_PI || k == K_E || k == K_EULERGAMMA) { return 1; }
    if (k == K_INF) {
        if (nnum(cur) < 0) { return -1; }
        return 1;
    }
    if (k == K_I) { return 5; }
    if (k == K_ROOTOF) { return sl_ro_sign(cur); }
    if (k == K_VAR) {
        if (alg_op(63, 16, cur, 0) == 1) { return nt_modmul(11, cur, -28); }
        if (nt_modmul(0, 0, -33) > 0) { return nt_modmul(6, ntxt(cur), -33); }
        return 4;
    }
    return 4;
}

fn sl_det_div(a, b) {
    if (is_zero_strong(b) == 1) { return 0; }
    if (isone(b)) {
        let s0 = nt_modmul(a, 0, -23);
        if (is_zero_strong(s0) == 1) { return mknum(0, 1); }
        return s0;
    }
    let q = nt_modmul(a, mkpow(b, -1), -21);
    let s = nt_modmul(q, 0, -23);
    if (is_zero_strong(s) == 1) { return mknum(0, 1); }
    return s;
}

fn sl_det_nxn(mat) {
    let n = nden(mat);
    let mark = ro_mark();
    let dm = ro_pnew(n * n);
    let i = 1;
    while (i <= n) {
        let row = alg_op(8, 4, mat, i);
        let j = 1;
        while (j <= n) {
            ro_pset(dm, (i - 1) * n + j - 1, alg_op(63, 8, alg_op(8, 4, row, j), 0), "1");
            j = j + 1;
        }
        i = i + 1;
    }
    if (n == 1) {
        let r1 = ro_pn_get(dm, 0) + 0;
        ro_rel(mark);
        return r1;
    }
    let prev = mknum(1, 1);
    let sgn = 1;
    let k = 1;
    while (k < n) {
        let piv = ro_pn_get(dm, (k - 1) * n + k - 1) + 0;
        if (is_zero_strong(piv) == 1) {
            let p = k + 1;
            while (p <= n && is_zero_strong(ro_pn_get(dm, (p - 1) * n + k - 1) + 0) == 1) {
                p = p + 1;
            }
            if (p > n) {
                ro_rel(mark);
                return mknum(0, 1);
            }
            let j2 = 1;
            while (j2 <= n) {
                let ik = (k - 1) * n + j2 - 1;
                let ip = (p - 1) * n + j2 - 1;
                let tv = ro_pn_get(dm, ik);
                ro_pset(dm, ik, ro_pn_get(dm, ip), "1");
                ro_pset(dm, ip, tv, "1");
                j2 = j2 + 1;
            }
            sgn = 0 - sgn;
            piv = ro_pn_get(dm, (k - 1) * n + k - 1) + 0;
        }
        let r = k + 1;
        while (r <= n) {
            let c = k + 1;
            while (c <= n) {
                let a = ro_pn_get(dm, (r - 1) * n + c - 1) + 0;
                let b = ro_pn_get(dm, (r - 1) * n + k - 1) + 0;
                let cc = ro_pn_get(dm, (k - 1) * n + c - 1) + 0;
                let bc = nt_modmul(b, cc, -21);
                let num = nt_modmul(nt_modmul(a, piv, -21), mkneg(bc), -22);
                let v = sl_det_div(num, prev);
                if (v == 0) {
                    ro_rel(mark);
                    solve_err("数值溢出");
                    return 0;
                }
                ro_pset(dm, (r - 1) * n + c - 1, alg_op(63, 8, v, 0), "1");
                c = c + 1;
            }
            ro_pset(dm, (r - 1) * n + k - 1, alg_op(63, 8, mknum(0, 1), 0), "1");
            r = r + 1;
        }
        prev = piv;
        k = k + 1;
    }
    let d = ro_pn_get(dm, n * n - 1) + 0;
    ro_rel(mark);
    if (is_zero_strong(d) == 1) { return mknum(0, 1); }
    if (sgn < 0) { d = mkneg(d); }
    return d;
}

fn sl_ro_make(vec_arg, k_arg) {
    if (vec_arg == 0 || nk(vec_arg) != K_VEC) {
        return nt_modmul(1, 0, -17);
    }
    let len = nden(vec_arg);
    if (len < 2) {
        return nt_modmul(1, 0, -17);
    }
    let deg_in = len - 1;
    if (nt_modmul(k_arg, 0, -10) == 0) {
        return nt_modmul(1, 0, -17);
    }
    let kd = nt_modmul(0, 0, -11);
    let kn = nt_modmul(0, 0, -11);
    if (nt_cmp(kd, "1") != 0 || nt_cmp(kn, "1") < 0 || nt_cmp(kn, alg_op(63, 8, deg_in, 0)) > 0) {
        return nt_modmul(1, 0, -17);
    }
    let k = kn + 0;
    let mark = ro_mark();
    let p_in = ro_pnew(len);
    let i = 0;
    while (i < len) {
        let el = alg_op(8, 4, vec_arg, i + 1);
        if (nt_modmul(el, 0, -10) == 0) {
            let es = alg_op(7, 2, el, 0);
            if (es == 0 || nt_modmul(es, 0, -10) == 0) {
                ro_rel(mark);
                return nt_modmul(1, 0, -17);
            }
        }
        nt_modmul(p_in, i, -8);
        i = i + 1;
    }
    if (nt_cmp(ro_pn_get(p_in, deg_in), "0") == 0) {
        ro_rel(mark);
        return nt_modmul(1, 0, -17);
    }
    let pz = sl_ro_primitive_z(p_in);
    if (deg_in <= 2) {
        let low_out = sl_ro_emit_factor_root(pz, deg_in, 0, k);
        ro_rel(mark);
        return low_out;
    }
    let m0 = 0;
    while (m0 < deg_in && nt_cmp(ro_pn_get(pz, m0), "0") == 0) {
        m0 = m0 + 1;
    }
    if (m0 == deg_in) {
        ro_rel(mark);
        return mknum(0, 1);
    }
    let nz_len = len - m0;
    let p_nz = pz;
    if (m0 > 0) {
        p_nz = ro_pnew(nz_len);
        i = 0;
        while (i < nz_len) {
            ro_pset(p_nz, i, ro_pn_get(pz, i + m0), "1");
            i = i + 1;
        }
    }
    let nf = 0;
    if (nz_len == 2) {
        let mpid1 = ro_pnew(1);
        ro_pset(mpid1, 0, "1", "1");
        sl_ro_pcopy(p_nz);
        nf = 1;
    } else {
        nf = nt_modmul(p_nz, 0, -16);
        if (nf <= 0) {
            nf = sl_ro_big_sqfree_factors(p_nz);
        }
    }
    if (nf <= 0) {
        ro_rel(mark);
        return nt_modmul(1, 0, -17);
    }
    let f_top = ro_mark();
    let mpid = f_top - nf;
    if (m0 == 0 && nf == 1 && nt_cmp(ro_pn_get(mpid, 0), "1") == 0) {
        let q1 = mpid + 1;
        let dq1 = ro_ptrim(q1);
        let meta1 = sl_ro_sturm_build(q1);
        let r1 = sl_ro_sturm_var_inf(meta1, -1) - sl_ro_sturm_var_inf(meta1, 1);
        let out1 = sl_ro_emit_factor_root(q1, dq1, r1, k);
        ro_rel(mark);
        return out1;
    }
    let tot_f = nf;
    if (m0 > 0) { tot_f = nf + 1; }
    let f_pids = ro_pnew(tot_f);
    let f_mults = ro_pnew(tot_f);
    let f_degs = ro_pnew(tot_f);
    let f_metas = ro_pnew(tot_f);
    let f_vinfs = ro_pnew(tot_f);
    let f_reals = ro_pnew(tot_f);
    let idx = 0;
    if (m0 > 0) {
        let qx = ro_pnew(2);
        ro_pset(qx, 1, "1", "1");
        let mx = sl_ro_sturm_build(qx);
        ro_pset(f_pids, 0, alg_op(63, 8, qx, 0), "1");
        ro_pset(f_mults, 0, alg_op(63, 8, m0, 0), "1");
        ro_pset(f_degs, 0, "1", "1");
        ro_pset(f_metas, 0, alg_op(63, 8, mx, 0), "1");
        ro_pset(f_vinfs, 0, "1", "1");
        ro_pset(f_reals, 0, "1", "1");
        idx = 1;
    }
    let fi = 1;
    while (fi <= nf) {
        let qf = mpid + fi;
        let mf = ro_pn_get(mpid, fi - 1);
        let df = ro_ptrim(qf);
        let mtf = sl_ro_sturm_build(qf);
        let vif = sl_ro_sturm_var_inf(mtf, -1);
        let rrf = vif - sl_ro_sturm_var_inf(mtf, 1);
        ro_pset(f_pids, idx, alg_op(63, 8, qf, 0), "1");
        ro_pset(f_mults, idx, mf, "1");
        ro_pset(f_degs, idx, alg_op(63, 8, df, 0), "1");
        ro_pset(f_metas, idx, alg_op(63, 8, mtf, 0), "1");
        ro_pset(f_vinfs, idx, alg_op(63, 8, vif, 0), "1");
        ro_pset(f_reals, idx, alg_op(63, 8, rrf, 0), "1");
        idx = idx + 1;
        fi = fi + 1;
    }
    let r_tot = 0;
    i = 0;
    while (i < tot_f) {
        r_tot = r_tot + (ro_pn_get(f_mults, i) + 0) * (ro_pn_get(f_reals, i) + 0);
        i = i + 1;
    }
    if (k <= r_tot) {
        let cand_j = ro_pnew(deg_in + 1);
        let cand_t = ro_pnew(deg_in + 1);
        let ncand = 0;
        i = 0;
        while (i < tot_f) {
            let ri = ro_pn_get(f_reals, i) + 0;
            let t = 1;
            while (t <= ri) {
                ro_pset(cand_j, ncand, alg_op(63, 8, i, 0), "1");
                ro_pset(cand_t, ncand, alg_op(63, 8, t, 0), "1");
                ncand = ncand + 1;
                t = t + 1;
            }
            i = i + 1;
        }
        let s = 1;
        while (s < ncand) {
            let cj = ro_pn_get(cand_j, s) + 0;
            let ct = ro_pn_get(cand_t, s) + 0;
            let pos = s - 1;
            let mov = 1;
            while (pos >= 0 && mov == 1) {
                let pj = ro_pn_get(cand_j, pos) + 0;
                let pt = ro_pn_get(cand_t, pos) + 0;
                let cmp = 0;
                if (pj == cj) {
                    if (ct < pt) { cmp = -1; } else { cmp = 1; }
                } else {
                    cmp = sl_ro_cmp_sqfree_roots(ro_pn_get(f_metas, cj) + 0, ro_pn_get(f_vinfs, cj) + 0, ro_pn_get(f_reals, cj) + 0, ct, ro_pn_get(f_metas, pj) + 0, ro_pn_get(f_vinfs, pj) + 0, pt);
                }
                if (cmp < 0) {
                    ro_pset(cand_j, pos + 1, alg_op(63, 8, pj, 0), "1");
                    ro_pset(cand_t, pos + 1, alg_op(63, 8, pt, 0), "1");
                    pos = pos - 1;
                } else {
                    mov = 0;
                }
            }
            ro_pset(cand_j, pos + 1, alg_op(63, 8, cj, 0), "1");
            ro_pset(cand_t, pos + 1, alg_op(63, 8, ct, 0), "1");
            s = s + 1;
        }
        let acc = 0;
        let u = 0;
        while (u < ncand) {
            let uj = ro_pn_get(cand_j, u) + 0;
            let ut = ro_pn_get(cand_t, u) + 0;
            acc = acc + (ro_pn_get(f_mults, uj) + 0);
            if (acc >= k) {
                let r_out = sl_ro_emit_factor_root(ro_pn_get(f_pids, uj) + 0, ro_pn_get(f_degs, uj) + 0, ro_pn_get(f_reals, uj) + 0, ut);
                ro_rel(mark);
                return r_out;
            }
            u = u + 1;
        }
    }
    let k_cx = k - r_tot;
    let cx_j = ro_pnew(deg_in + 1);
    let cx_t = ro_pnew(deg_in + 1);
    let cx_re = ro_pnew(deg_in + 1);
    let cx_im = ro_pnew(deg_in + 1);
    let ncx = 0;
    i = 0;
    while (i < tot_f) {
        let di2 = ro_pn_get(f_degs, i) + 0;
        let ri2 = ro_pn_get(f_reals, i) + 0;
        if (di2 > ri2) {
            let qp = ro_pn_get(f_pids, i) + 0;
            if (di2 == 2) {
                let q0 = sl_ro_rat_to_double(ro_pn_get(qp, 0), "1");
                let q1b = sl_ro_rat_to_double(ro_pn_get(qp, 1), "1");
                let q2b = sl_ro_rat_to_double(ro_pn_get(qp, 2), "1");
                let re2 = (0 - q1b) / (2 * q2b);
                let im2 = alg_op(64, 8, 1, sl_ap_abs(4 * q2b * q0 - q1b * q1b)) / (2 * q2b);
                ro_pset(cx_j, ncx, alg_op(63, 8, i, 0), "1");
                ro_pset(cx_t, ncx, "1", "1");
                ro_pset(cx_re, ncx, alg_op(63, 14, re2, 1), alg_op(63, 14, re2, 2));
                ro_pset(cx_im, ncx, alg_op(63, 14, im2, 1), alg_op(63, 14, im2, 2));
                ncx = ncx + 1;
                ro_pset(cx_j, ncx, alg_op(63, 8, i, 0), "1");
                ro_pset(cx_t, ncx, "2", "1");
                ro_pset(cx_re, ncx, alg_op(63, 14, re2, 1), alg_op(63, 14, re2, 2));
                ro_pset(cx_im, ncx, alg_op(63, 14, 0 - im2, 1), alg_op(63, 14, 0 - im2, 2));
                ncx = ncx + 1;
            } else {
                let np2 = sl_ro_complex_pairs_to_t5(qp, ri2);
                let pm = 1;
                while (pm <= np2) {
                    let pr = cs_op(7, 3, 5, pm);
                    let pi2 = cs_op(7, 4, 5, pm);
                    ro_pset(cx_j, ncx, alg_op(63, 8, i, 0), "1");
                    ro_pset(cx_t, ncx, alg_op(63, 8, ri2 + 2 * pm - 1, 0), "1");
                    ro_pset(cx_re, ncx, alg_op(63, 14, pr, 1), alg_op(63, 14, pr, 2));
                    ro_pset(cx_im, ncx, alg_op(63, 14, pi2, 1), alg_op(63, 14, pi2, 2));
                    ncx = ncx + 1;
                    ro_pset(cx_j, ncx, alg_op(63, 8, i, 0), "1");
                    ro_pset(cx_t, ncx, alg_op(63, 8, ri2 + 2 * pm, 0), "1");
                    ro_pset(cx_re, ncx, alg_op(63, 14, pr, 1), alg_op(63, 14, pr, 2));
                    ro_pset(cx_im, ncx, alg_op(63, 14, 0 - pi2, 1), alg_op(63, 14, 0 - pi2, 2));
                    ncx = ncx + 1;
                    pm = pm + 1;
                }
            }
        }
        i = i + 1;
    }
    let cs = 1;
    while (cs < ncx) {
        let sj = ro_pn_get(cx_j, cs);
        let st = ro_pn_get(cx_t, cs);
        let srn = ro_pn_get(cx_re, cs);
        let srd = ro_pd_get(cx_re, cs);
        let sin = ro_pn_get(cx_im, cs);
        let sid = ro_pd_get(cx_im, cs);
        let srv = sl_ro_rat_to_double(srn, srd);
        let siv = sl_ro_rat_to_double(sin, sid);
        let cpos = cs - 1;
        let cmov = 1;
        while (cpos >= 0 && cmov == 1) {
            let prv = sl_ro_rat_to_double(ro_pn_get(cx_re, cpos), ro_pd_get(cx_re, cpos));
            let piv = sl_ro_rat_to_double(ro_pn_get(cx_im, cpos), ro_pd_get(cx_im, cpos));
            if (sl_ro_a2_cx_before(srv, siv, prv, piv) == 1) {
                ro_pset(cx_j, cpos + 1, ro_pn_get(cx_j, cpos), "1");
                ro_pset(cx_t, cpos + 1, ro_pn_get(cx_t, cpos), "1");
                ro_pset(cx_re, cpos + 1, ro_pn_get(cx_re, cpos), ro_pd_get(cx_re, cpos));
                ro_pset(cx_im, cpos + 1, ro_pn_get(cx_im, cpos), ro_pd_get(cx_im, cpos));
                cpos = cpos - 1;
            } else {
                cmov = 0;
            }
        }
        ro_pset(cx_j, cpos + 1, sj, "1");
        ro_pset(cx_t, cpos + 1, st, "1");
        ro_pset(cx_re, cpos + 1, srn, srd);
        ro_pset(cx_im, cpos + 1, sin, sid);
        cs = cs + 1;
    }
    let cacc = 0;
    let cu2 = 0;
    while (cu2 < ncx) {
        let cuj = ro_pn_get(cx_j, cu2) + 0;
        let cut = ro_pn_get(cx_t, cu2) + 0;
        cacc = cacc + (ro_pn_get(f_mults, cuj) + 0);
        if (cacc >= k_cx) {
            let cx_out = sl_ro_emit_factor_root(ro_pn_get(f_pids, cuj) + 0, ro_pn_get(f_degs, cuj) + 0, ro_pn_get(f_reals, cuj) + 0, cut);
            ro_rel(mark);
            return cx_out;
        }
        cu2 = cu2 + 1;
    }
    ro_rel(mark);
    return nt_modmul(1, 0, -17);
}

fn sl_ast_has_den_fac(n, fac) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_POW && nnum(n) < 0) {
        let b = na(n);
        if (same(b, fac) == 1 || same(b, mkneg(fac)) == 1) { return 1; }
        let fl = sl_lp_mul_collect(b);
        let cnt = la_op(15, 4, fl, 0);
        let i = 1;
        while (i <= cnt) {
            let fi = la_op(15, 5, fl, i);
            if (same(fi, fac) == 1 || same(fi, mkneg(fac)) == 1) { return 1; }
            if (nk(fi) == K_POW && nnum(fi) > 0 && (same(na(fi), fac) == 1 || same(na(fi), mkneg(fac)) == 1)) { return 1; }
            i = i + 1;
        }
        return sl_ast_has_den_fac(b, fac);
    }
    if (k == K_POWE) {
        if (sign(nb(n)) == -1) {
            let b2 = na(n);
            if (same(b2, fac) == 1 || same(b2, mkneg(fac)) == 1) { return 1; }
        }
        if (sl_ast_has_den_fac(na(n), fac) == 1) { return 1; }
        return sl_ast_has_den_fac(nb(n), fac);
    }
    if (k == K_ADD || k == K_MUL || k == K_CMP || k == K_PSI) {
        if (sl_ast_has_den_fac(na(n), fac) == 1) { return 1; }
        return sl_ast_has_den_fac(nb(n), fac);
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_UNKNOWN) {
        return sl_ast_has_den_fac(na(n), fac);
    }
    return 0;
}

fn sl_as_proves_nonzero(df) {
    let sg = sign(df);
    if (sg == 1 || sg == -1) { return 1; }
    let cmp0 = as_op(4, df, mknum(0, 1), 0);
    if (cmp0 == 1 || cmp0 == -1) { return 1; }
    if (nk(df) == K_VAR) {
        let vidx = as_op(17, 0, df, 0);
        if (vidx > 0) {
            let ncnt = as_op(18, 13, vidx, 0);
            let ni = 1;
            while (ni <= ncnt) {
                if (as_op(18, 14, ni, 0) == "0") { return 1; }
                ni = ni + 1;
            }
        }
    }
    return 0;
}

fn sl_check_new_param_den(n, f_in, r_out, vname) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if ((k == K_POW && nnum(n) < 0) || (k == K_POWE && sign(nb(n)) == -1)) {
        let den = na(n);
        let fl = sl_lp_mul_collect(den);
        let cnt = la_op(15, 4, fl, 0);
        let i = 1;
        while (i <= cnt) {
            let df = la_op(15, 5, fl, i);
            if (nk(df) == K_POW && nden(df) == 1 && nnum(df) > 0) { df = na(df); }
            if (sp_op(9, df, vname, 0) == 1 && sp_op(19, 7, df, 0) == 0) {
                if (sl_as_proves_nonzero(df) == 0) {
                    if (sl_ast_has_den_fac(f_in, df) == 0 && sl_ast_has_den_fac(r_out, df) == 0) {
                        return 1;
                    }
                }
            }
            i = i + 1;
        }
    }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_CMP || k == K_PSI) {
        if (sl_check_new_param_den(na(n), f_in, r_out, vname) == 1) { return 1; }
        return sl_check_new_param_den(nb(n), f_in, r_out, vname);
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_UNKNOWN) {
        return sl_check_new_param_den(na(n), f_in, r_out, vname);
    }
    return 0;
}

fn sl_w3b_aux(mode, a, b) {
    if (mode == 1) {
        let acnt = as_op(18, 1, 0, 0);
        let cur = a;
        let chg = 0;
        let i = 1;
        while (i <= acnt) {
            let lo = 2 * i - 1;
            let hi = 2 * i;
            if (as_op(17, 1, lo, 0) == 1 && as_op(17, 1, hi, 0) == 1 && as_op(17, 2, lo, 0) == 0 && as_op(17, 2, hi, 0) == 0) {
                if (as_op(18, 4, lo, 0) == as_op(18, 4, hi, 0)) {
                    let vnm = as_op(18, 2, i, 0);
                    if (sp_op(9, cur, vnm, 0) == 0) {
                        let val = as_op(18, 23, lo, 0);
                        if (val != 0) {
                            cur = sys_subst(cur, vnm, val);
                            chg = 1;
                        }
                    }
                }
            }
            i = i + 1;
        }
        if (chg == 1 && cur != 0) {
            cur = sp_op(10, cur, 0, 0);
            if (cur != 0 && (iszero(cur) == 1 || sign(cur) == 0)) { return 1; }
        }
        return 0;
    }
    if (mode == 2) {
        let cmp_ab = as_op(4, a, b, 0);
        if (cmp_ab == 0) { return 1; }
        if (cmp_ab != -1 && cmp_ab != 1) { return 0; }
        let lo_n = a;
        let hi_n = b;
        if (cmp_ab == 1) { lo_n = b; hi_n = a; }
        let tot = sp_op(17, 5, 0, 0);
        let ci = 1;
        while (ci <= tot) {
            let roots = sp_op(17, 5, ci, 0);
            if (roots == 0 || nk(roots) != K_LIST) { return 0; }
            let rcnt = la_op(15, 4, roots, 0);
            let ri = 1;
            while (ri <= rcnt) {
                let rn = la_op(15, 5, roots, ri);
                let c1 = as_op(4, lo_n, rn, 0);
                let c2 = as_op(4, rn, hi_n, 0);
                if (c1 == -1 && c2 == -1) { return 0; }
                if ((c1 != -1 && c1 != 0 && c1 != 1) || (c2 != -1 && c2 != 0 && c2 != 1)) { return 0; }
                ri = ri + 1;
            }
            ci = ci + 1;
        }
        return 1;
    }
    if (mode == 3) {
        let f_in = sp_op(17, 1, 2, 0);
        let F_anti = sp_op(17, 1, 3, 0);
        if (F_anti == 0 || a == 0) { return 0; }
        return sl_check_new_param_den(F_anti, f_in, a, b);
    }
    if (mode == 4) {
        return sl_cx_is_const_real_rec(a);
    }
    if (mode == 5) {
        return sl_cx_hyp_out_branch(a);
    }
    if (mode == 6) {
        return sl_udi_subst_walk(a);
    }
    return 0;
}

fn sl_eval_sgn(x) {
    if (x == 0) { return 4; }
    let s = sl_sign_rec(x);
    if (s == 5) { return 4; }
    if (s != 4) { return s; }
    if (sl_cx_is_const_real_rec(x) == 0) { return 4; }
    let iv = sl_cx_real_sign_iv(x);
    if (iv == 1 || iv == -1 || iv == 0) { return iv; }
    let fv = sp_op(17, 2, x, 0);
    if (sp_op(17, 3, 0, 0) == 1) {
        let tol = "0.000000000001" + 0;
        if (fv > tol) { return 1; }
        if (fv < 0 - tol) { return -1; }
        return 0;
    }
    return 4;
}

fn sl_cx_const_sgn(e) {
    if (e == 0) { return 4; }
    let s = sl_sign_rec(e);
    if (s == 5) { return 5; }
    if (s == 1 || s == -1 || s == 0) { return s; }
    return sl_cx_real_sign_iv(e);
}

fn sl_cx_is_known_sf(nm) {
    if (nm == "sinh" || nm == "cosh" || nm == "tanh" || nm == "asinh" || nm == "acosh" || nm == "atanh") { return 1; }
    if (nm == "factorial" || nm == "gamma" || nm == "psi" || nm == "zeta" || nm == "floor" || nm == "ceil") { return 1; }
    return 0;
}

fn sl_cx_is_const_real_rec(x) {
    if (x == 0) { return 0; }
    let k = nk(x);
    if (k == K_NUM || k == K_FLOAT || k == K_BIG || k == K_BIGFLOAT || k == K_PI || k == K_E || k == K_EULERGAMMA) { return 1; }
    if (k == K_ROOTOF) {
        if (nnum(x) > nden(x)) { return 0; }
        return 1;
    }
    if (k == K_VAR) {
        if (alg_op(63, 16, x, 0) == 1) { return 1; }
        return 0;
    }
    if (k == K_ADD || k == K_MUL) {
        if (sl_cx_is_const_real_rec(na(x)) == 0) { return 0; }
        return sl_cx_is_const_real_rec(nb(x));
    }
    if (k == K_POWE) {
        if (sl_cx_is_const_real_rec(na(x)) == 0 || sl_cx_is_const_real_rec(nb(x)) == 0) { return 0; }
        let de = nb(x);
        if (as_op(18, 12, de, 0) == 0 && !(nk(de) == K_FLOAT && nnum(de) == alg_op(64, 8, 8, nnum(de)))) {
            if (sl_cx_const_sgn(na(x)) == -1) { return 0; }
        }
        return 1;
    }
    if (k == K_PSI) {
        if (sl_cx_is_const_real_rec(na(x)) == 0) { return 0; }
        return sl_cx_is_const_real_rec(nb(x));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN) {
        let ca = na(x);
        if (sl_cx_is_const_real_rec(ca) == 0) { return 0; }
        if (k == K_SQRT) {
            let ss = sl_cx_const_sgn(ca);
            if (ss == -1 || ss == 5) { return 0; }
        } else {
            if (k == K_LN || k == K_LOG) {
                let sl = sl_cx_const_sgn(ca);
                if (sl == -1 || sl == 0 || sl == 5) { return 0; }
            } else {
                if (k == K_ASIN || k == K_ACOS) {
                    if (sl_sg_is_out_of_unit(ca) == 1) { return 0; }
                    if (sl_cx_const_sgn(mkadd(ca, mknum(-1, 1))) == 1) { return 0; }
                    if (sl_cx_const_sgn(mkadd(ca, mknum(1, 1))) == -1) { return 0; }
                }
            }
        }
        return 1;
    }
    if (k == K_UNKNOWN && sl_cx_is_known_sf(ntxt(x)) == 1) {
        let u = na(x);
        if (sl_cx_is_const_real_rec(u) == 0) { return 0; }
        let nm = ntxt(x);
        if (nm == "acosh") {
            if (sl_cx_const_sgn(mkadd(u, mknum(-1, 1))) == -1) { return 0; }
        } else {
            if (nm == "atanh") {
                if (sl_sg_is_out_of_unit(u) == 1) { return 0; }
                let sh = sl_cx_const_sgn(mkadd(u, mknum(-1, 1)));
                if (sh == 1 || sh == 0) { return 0; }
                let sl2 = sl_cx_const_sgn(mkadd(u, mknum(1, 1)));
                if (sl2 == -1 || sl2 == 0) { return 0; }
            }
        }
        return 1;
    }
    return 0;
}

fn sl_cx_hyp_out_branch(id) {
    let nm = ntxt(id);
    let ca = na(id);
    if (sl_cx_is_const_real_rec(ca) == 0) { return 0; }
    if (nm == "acosh") {
        if (sl_cx_const_sgn(mkadd(ca, mknum(-1, 1))) == -1) { return 1; }
        return 0;
    }
    if (nm == "atanh") {
        if (sl_sg_is_out_of_unit(ca) == 1) { return 1; }
        if (sl_cx_const_sgn(mkadd(ca, mknum(-1, 1))) == 1) { return 1; }
        if (sl_cx_const_sgn(mkadd(ca, mknum(1, 1))) == -1) { return 1; }
        return 0;
    }
    return 0;
}

fn sl_udi_subst_walk(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_VAR && nnum(n) > 0) {
        return sp_op(17, 17, n, 0);
    }
    if (k == K_ADD) {
        let a = sl_udi_subst_walk(na(n));
        let b = sl_udi_subst_walk(nb(n));
        if (a == na(n) && b == nb(n)) { return n; }
        return mkadd(a, b);
    }
    if (k == K_MUL) {
        let a2 = sl_udi_subst_walk(na(n));
        let b2 = sl_udi_subst_walk(nb(n));
        if (a2 == na(n) && b2 == nb(n)) { return n; }
        return mkmul(a2, b2);
    }
    if (k == K_POW) {
        let pa = sl_udi_subst_walk(na(n));
        if (pa == na(n)) { return n; }
        return mkpow(pa, nnum(n));
    }
    if (k == K_POWE) {
        let ea = sl_udi_subst_walk(na(n));
        let eb = sl_udi_subst_walk(nb(n));
        if (ea == na(n) && eb == nb(n)) { return n; }
        return mkpowexpr(ea, eb);
    }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX) {
        let fa = sl_udi_subst_walk(na(n));
        if (fa == na(n)) { return n; }
        return alg_op(1, k, fa, 0);
    }
    if (k == K_UNKNOWN) {
        let ua = sl_udi_subst_walk(na(n));
        if (ua == na(n)) { return n; }
        return alg_op(3, n, ua, 0);
    }
    if (k == K_PSI) {
        let pa2 = sl_udi_subst_walk(na(n));
        let pb2 = sl_udi_subst_walk(nb(n));
        if (pa2 == na(n) && pb2 == nb(n)) { return n; }
        return sp_op(13, n, pa2, pb2);
    }
    return n;
}
