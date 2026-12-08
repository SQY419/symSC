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

fn series_at_inf(e, v, order) {
    let tv = mkvar("__tser");
    let z = mknum(0, 1);
    let inv = mkpow(tv, -1);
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
    # Exponential growth: substitute t = e^(-x) so e^(k*x) becomes t^(-k).
    let e2 = 0;
    if (series_has_exp(e) == 1) {
        e2 = series_exp_rewrite(e, tv, v);
    } else {
        e2 = series_subst(e, v, inv);
    }
    if (e2 == 0) {
        return 0;
    }
    e2 = series_simp(e2);
    if (e2 == 0) {
        return 0;
    }
    let sb = series_point(e2, "__tser", z, order);
    if (sb == 0) {
        return 0;
    }
    let tb = 0;
    if (series_has_exp(e) == 1) {
        tb = mkpowexpr(mkvar("e"), mkneg(mkvar(v)));
    } else {
        tb = mkpow(mkvar(v), -1);
    }
    let out = series_subst(sb, "__tser", tb);
    if (out == 0) {
        return 0;
    }
    return series_simp(out);
}

fn series(e, v, point, order) {
    if (isinf(point) == 1) {
        return series_at_inf(e, v, order);
    }
    return series_point(e, v, point, order);
}
