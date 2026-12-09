# Taylor / asymptotic series, compiled to the symSC VM.
#
# Structural rewrites (exp -> t and AST maps) stay native; the Taylor loop
# and the finite/infinite dispatch live here so they do not occupy Scratch
# blocks.

native nk(e);
native na(e);
native nb(e);
native nnum(e);
native isinf(e);
native sign(e);
native isvar(e, v);
native hasx(e);
native iszero(e);
native mknum(n, d);
native mkbig(s);
native nt_mul(a, b);
native nt_cmp(a, b);
native nt_dec(e);
native mkvar(v);
native mkadd(a, b);
native mkmul(a, b);
native mkpow(a, b);
native mkpowexpr(a, b);
native mkneg(a);
native series_diff(e, v);
native series_at(e, v, point);
native series_simp(e);
native series_subst(e, v, value);
native series_coeff(c, fact);
native series_simp_full(e);
native series_has_exp(e);
native series_exp_rewrite(e, tv, v);
native series_quot(e, v, point, ord);
native series_composed(e, v);
native series_ps(e, v, point, ord);

fn taylor(f, v, point, order) {
    let t = mkadd(mkvar(v), mkneg(point));
    let sum = mknum(0, 1);
    let fact = "1";
    let k = 0;
    while (k <= order) {
        if (k > 0) {
            f = series_diff(f, v);
            if (f == 0) {
                return 0;
            }
        }
        let c = series_at(f, v, point);
        if (c == 0) {
            return 0;
        }
        if (iszero(c) == 0) {
            if (fact != "1") {
                let reduced = series_coeff(c, fact);
                if (reduced != 0) {
                    c = reduced;
                } else {
                    # Symbolic coefficients (sin(1), e^(-1), ...) cannot be
                    # reduced numerically; divide by the factorial instead.
                    let fn = 0;
                    if (nt_cmp(fact, "9007199254740991") <= 0) {
                        fn = mknum(fact + 0, 1);
                    } else {
                        fn = mkbig(fact);
                    }
                    c = mkmul(c, mkpow(fn, -1));
                }
            }
            let term = c;
            if (k > 0) {
                term = mkmul(c, mkpow(t, k));
            }
            term = series_simp_full(term);
            if (term == 0) {
                return 0;
            }
            sum = mkadd(sum, term);
        }
        if (k < order) {
            fact = nt_mul(fact, nt_dec(mknum(k + 1, 1)));
        }
        k = k + 1;
    }
    return series_simp(sum);
}

fn series_point(f, v, point, order) {
    if (series_composed(f, v) == 1) {
        let ps = series_ps(f, v, point, order);
        if (ps != 0) {
            return ps;
        }
    }
    let s = taylor(f, v, point, order);
    if (s != 0) {
        return s;
    }
    return series_quot(f, v, point, order);
}

fn series_min_tpow(e, tname) {
    let k = nk(e);
    if (k == K_POW) {
        if (isvar(na(e), tname) == 1 && nnum(e) < 0) {
            return nnum(e);
        }
        return 0;
    }
    if (k == K_ADD || k == K_MUL) {
        let ma = series_min_tpow(na(e), tname);
        let mb = series_min_tpow(nb(e), tname);
        if (ma < mb) { return ma; }
        return mb;
    }
    return 0;
}

fn series_dist_t(mul_t, e) {
    if (nk(e) == K_ADD) {
        return mkadd(series_dist_t(mul_t, na(e)), series_dist_t(mul_t, nb(e)));
    }
    let r = series_simp(mkmul(mul_t, e));
    if (r != 0) { return r; }
    return mkmul(mul_t, e);
}

fn series_fix_neg_pow(e, tv, tname) {
    let k = nk(e);
    if (k == K_POW && nnum(e) < 0) {
        let inner = series_fix_neg_pow(na(e), tv, tname);
        let mp = series_min_tpow(inner, tname);
        if (mp < 0) {
            let ppos = 0 - mp;
            let mul_t = mkpow(tv, ppos);
            let scaled = series_simp(series_dist_t(mul_t, inner));
            if (scaled != 0) {
                let nexp = 0 - nnum(e);
                let num = mkpow(tv, ppos * nexp);
                let den = mkpow(scaled, nnum(e));
                return mkmul(num, den);
            }
        }
        return mkpow(inner, nnum(e));
    }
    if (k == K_ADD) {
        return mkadd(series_fix_neg_pow(na(e), tv, tname), series_fix_neg_pow(nb(e), tv, tname));
    }
    if (k == K_MUL) {
        return mkmul(series_fix_neg_pow(na(e), tv, tname), series_fix_neg_pow(nb(e), tv, tname));
    }
    return e;
}

fn series_at_inf(e, v, order) {
    let tv = mkvar("__tser");
    let z = mknum(0, 1);
    let inv = mkpow(tv, -1);
    if (series_has_exp(e) == 1) {
        let ex0 = series_exp_rewrite(e, tv, v);
        if (ex0 != 0 && hasx(ex0) == 0) {
            ex0 = series_fix_neg_pow(ex0, tv, "__tser");
            ex0 = series_simp(ex0);
            if (ex0 != 0) {
                let sbe = series_point(ex0, "__tser", z, order);
                if (sbe != 0) {
                    let tb0 = mkpowexpr(mkvar("e"), mkneg(mkvar(v)));
                    let out0 = series_subst(sbe, "__tser", tb0);
                    if (out0 != 0) {
                        let r0 = series_simp(out0);
                        if (r0 != 0) {
                            return r0;
                        }
                    }
                }
            }
        }
    }
    # Analytic in 1/x (rational functions, sqrt, exp/sin/cos of 1/x, ...):
    # substitute x = 1/t and expand at t = 0.
    let e1 = series_subst(e, v, inv);
    if (e1 != 0) {
        e1 = series_simp(e1);
        if (e1 != 0) {
            let sb1 = series_point(e1, "__tser", z, order);
            if (sb1 != 0) {
                let out1 = series_subst(sb1, "__tser", mkpow(mkvar(v), -1));
                if (out1 != 0) {
                    let r1 = series_simp(out1);
                    if (r1 != 0) {
                        return r1;
                    }
                }
            }
        }
    }
    return 0;
}

fn series(e, v, point, order) {
    if (isinf(point) == 1) {
        if (sign(point) < 0) {
            let e_neg = series_subst(e, v, mkneg(mkvar(v)));
            if (e_neg == 0) {
                return 0;
            }
            let res = series_at_inf(e_neg, v, order);
            if (res == 0) {
                return 0;
            }
            let back = series_subst(res, v, mkneg(mkvar(v)));
            if (back == 0) {
                return 0;
            }
            return series_simp(back);
        }
        return series_at_inf(e, v, order);
    }
    return series_point(e, v, point, order);
}
