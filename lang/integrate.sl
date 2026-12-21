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
native risch_integrate(e, v, mode);
native iszero(a);
native isone(a);
native sign(a);
native ntxt(a);
native poly_deg();
native poly_coef(k);
native solve_poly_reset();
native solve_factor_prep(e, v);
native solve_factor_count();
native solve_factor(i);
native sp_op(op, a, b, c);
native risch_op(op, a, b, c);
native alg_op(op, a, b, c);

fn sl_ild_walk(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k != K_NUM && k != K_VAR) { risch_op(25, 2, n, 0); }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_CMP) {
        sl_ild_walk(na(n));
        sl_ild_walk(nb(n));
    } else {
        if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_UNKNOWN) {
            sl_ild_walk(na(n));
        }
    }
    return 1;
}

fn sl_ild_div_var(e, x) {
    if (e == 0) { return 0; }
    if (nk(e) == K_ADD) {
        let a = sl_ild_div_var(na(e), x);
        if (a == 0) { return 0; }
        let b = sl_ild_div_var(nb(e), x);
        if (b == 0) { return 0; }
        return risch_op(24, 4, a, b);
    }
    return integ_div(e, x);
}

fn sl_ild_factor_walk(cur) {
    if (cur == 0) { return 0; }
    let k = nk(cur);
    if (k == K_MUL) {
        sl_ild_factor_walk(na(cur));
        sl_ild_factor_walk(nb(cur));
    } else {
        if (k == K_POW && nden(cur) == 1 && nnum(cur) > 0) {
            sl_ild_factor_walk(na(cur));
        } else {
            risch_op(25, 2, cur, 0);
        }
    }
    return 1;
}

fn sl_irf_side(cur, x, s) {
    if (s == 0) { return cur; }
    let f = x;
    if (s != 1) { f = risch_op(24, 1, x, s); }
    if (f == 0) { return 0; }
    if (cur == 0) { return f; }
    return risch_op(24, 3, cur, f);
}

fn sl_irf_walk(x, s) {
    if (s == 0) { return 1; }
    let k = nk(x);
    if (k == K_MUL) {
        if (sl_irf_walk(na(x), s) == 0) { return 0; }
        return sl_irf_walk(nb(x), s);
    }
    if (k == K_POW && nden(x) == 1) {
        let ne = s * nnum(x);
        if (ne > 64 || ne < -64) { return 0; }
        if (ne != 0) { return sl_irf_walk(na(x), ne); }
        return 1;
    }
    if (k == K_POWE && nk(nb(x)) == K_NUM && nden(nb(x)) == 1) {
        let ne2 = s * nnum(nb(x));
        if (ne2 > 64 || ne2 < -64) { return 0; }
        if (ne2 != 0) { return sl_irf_walk(na(x), ne2); }
        return 1;
    }
    if (s > 0) {
        let nf = sl_irf_side(risch_op(33, 15, 1, 0), x, s);
        if (nf == 0) { return 0; }
        risch_op(33, 14, nf, risch_op(33, 15, 2, 0));
        return 1;
    }
    let df = sl_irf_side(risch_op(33, 15, 2, 0), x, 0 - s);
    if (df == 0) { return 0; }
    risch_op(33, 14, risch_op(33, 15, 1, 0), df);
    return 1;
}

fn sl_irf_collect(e) {
    risch_op(33, 14, 0, 0);
    if (sl_irf_walk(e, 1) == 0) { return 0; }
    let rn = risch_op(33, 15, 1, 0);
    let rd = risch_op(33, 15, 2, 0);
    if (rn == 0) { rn = mknum(1, 1); }
    if (rd == 0) { rd = mknum(1, 1); }
    risch_op(33, 14, rn, rd);
    return 1;
}

fn sl_ir_poly_ast(start, v) {
    let x = mkvar(v);
    let out = 0;
    let k = risch_op(6, 2, -1, 0);
    while (k >= start) {
        let c = risch_op(6, 2, k, 0);
        if (iszero(c) == 0) {
            let term = c;
            if (k > start) {
                term = risch_op(24, 3, c, risch_op(24, 1, x, k - start));
            }
            if (out == 0) { out = term; } else { out = risch_op(24, 4, out, term); }
        }
        k = k - 1;
    }
    if (out == 0) { return mknum(0, 1); }
    return out;
}

fn sl_irr_ast_from_upoly(id, v) {
    let d = risch_op(10, id, -1, 0);
    let out = 0;
    let k = d;
    while (k >= 0) {
        let c = risch_op(10, id, k, 0);
        if (nnum(c) != 0) {
            let term = c;
            if (k > 0) {
                let x = mkvar(v);
                if (k == 1) { term = x; } else { term = risch_op(24, 1, x, k); }
                if (nnum(c) != 1 || nden(c) != 1) { term = risch_op(24, 3, c, term); }
            }
            if (out == 0) { out = term; } else { out = risch_op(24, 4, out, term); }
        }
        k = k - 1;
    }
    if (out == 0) { return mknum(0, 1); }
    return out;
}

fn sl_irr_int_poly(id, v) {
    let d = risch_op(10, id, -1, 0);
    let out = 0;
    let k = 0;
    while (k <= d) {
        let c = risch_op(10, id, k, 0);
        if (nnum(c) != 0) {
            let coeff = integ_div(c, mknum(k + 1, 1));
            let term = integ_simp(risch_op(24, 3, coeff, risch_op(24, 1, mkvar(v), k + 1)));
            if (out == 0) { out = term; } else { out = integ_simp(risch_op(24, 4, out, term)); }
        }
        k = k + 1;
    }
    return out;
}

fn sl_irr_ast_divide(pdeg, qdeg) {
    let qn = pdeg - qdeg + 1;
    let i = 1;
    while (i <= qn) {
        risch_op(32, 13, mknum(0, 1), 0);
        i = i + 1;
    }
    let lead = risch_op(32, 15, qdeg + 1, 0);
    let k = pdeg;
    while (k >= qdeg) {
        let cur = risch_op(32, 14, k + 1, 0);
        if (iszero(cur) == 0) {
            let f = integ_div(cur, lead);
            if (f == 0) { return 0; }
            risch_op(32, 18, k - qdeg + 1, f);
            let j = 0;
            while (j <= qdeg) {
                let prod = integ_simp(risch_op(24, 3, f, risch_op(32, 15, j + 1, 0)));
                let pos = k - qdeg + j + 1;
                let nv = integ_simp(risch_op(24, 4, risch_op(32, 14, pos, 0), mkneg(prod)));
                risch_op(32, 17, pos, nv);
                j = j + 1;
            }
        }
        k = k - 1;
    }
    risch_op(32, 7, 0, 0);
    k = 0;
    while (k < qdeg) {
        risch_op(32, 8, risch_op(32, 14, k + 1, 0), 0);
        k = k + 1;
    }
    return 1;
}

fn sl_irr_ast_div_build(v, pdeg, qdeg, mode) {
    if (sl_irr_ast_divide(pdeg, qdeg) == 0) { return 0; }
    let qn = risch_op(32, 19, 0, 0);
    let out = 0;
    let k = 0;
    while (k < qn) {
        let c = risch_op(32, 16, k + 1, 0);
        if (iszero(c) == 0) {
            let term = c;
            if (mode == 1) {
                let coeff = integ_div(c, mknum(k + 1, 1));
                term = integ_simp(risch_op(24, 3, coeff, risch_op(24, 1, mkvar(v), k + 1)));
            } else {
                if (k > 0) {
                    term = integ_simp(risch_op(24, 3, c, risch_op(24, 1, mkvar(v), k)));
                }
            }
            if (out == 0) { out = term; } else { out = integ_simp(risch_op(24, 4, out, term)); }
        }
        k = k + 1;
    }
    return out;
}

fn sl_irr_add_factor(f, v, mode) {
    if (risch_op(1, f, v, 0) == 0) { return 0; }
    let d = poly_deg();
    if (d < 1) { return 0; }
    if (mode == 1) {
        if (d > 4 || d == 3) { return 0; }
    } else {
        if (d > 24) { return 0; }
    }
    let k = 0;
    while (k <= d) {
        if (nk(poly_coef(k)) != K_NUM) { return 0; }
        k = k + 1;
    }
    let lead = poly_coef(d);
    if (nnum(lead) == 0) { return 0; }
    if (d == 4 && mode == 1) {
        if (nnum(poly_coef(3)) != 0 || nnum(poly_coef(1)) != 0) { return 0; }
    }
    let fid = risch_op(26, 2, d + 1, 0);
    k = 0;
    while (k <= d) {
        let q = sl_qdiv(poly_coef(k), lead);
        if (q == 0) { return 0; }
        risch_op(28, 6, q, 0);
        risch_op(28, 7, fid, k);
        k = k + 1;
    }
    let mono = sl_irr_ast_from_upoly(fid, v);
    if (risch_op(32, 2, mono, 0) == 0) {
        risch_op(32, 3, mono, d);
        risch_op(32, 4, fid, 0);
        if (d == 2) {
            risch_op(32, 5, risch_op(10, fid, 1, 0), risch_op(10, fid, 0, 0));
        } else {
            if (d == 4) {
                risch_op(32, 5, risch_op(10, fid, 2, 0), risch_op(10, fid, 0, 0));
            } else {
                risch_op(32, 5, 0, 0);
            }
        }
    }
    return 1;
}

fn sl_irr_collect_factors(qast, v, qdeg, mode) {
    risch_op(32, 1, 0, 0);
    if (solve_factor_prep(qast, v) == 0) { integ_clear_err(); return 0; }
    let nf = solve_factor_count();
    if (nf < 1) { return 0; }
    let i = 1;
    while (i <= nf) {
        if (sl_irr_add_factor(solve_factor(i), v, mode) == 0) { return 0; }
        i = i + 1;
    }
    let total = 0;
    let nfac = risch_op(9, 1, 0, 0);
    i = 1;
    while (i <= nfac) {
        total = total + risch_op(9, 3, i, 0) * risch_op(9, 4, i, 0);
        i = i + 1;
    }
    if (total != qdeg) { return 0; }
    return 1;
}

fn sl_irr_build_and_solve(nv, qdeg) {
    risch_op(33, 6, nv, qdeg);
    let c = 1;
    while (c <= nv) {
        let id = risch_op(33, 4, c, 0);
        let shift = risch_op(33, 5, c, 0);
        let deg = risch_op(10, id, -1, 0);
        let k = 0;
        while (k <= deg) {
            let t = k + shift + 1;
            if (t <= qdeg) {
                risch_op(33, 7, (t - 1) * nv + c, risch_op(10, id, k, 0));
            }
            k = k + 1;
        }
        c = c + 1;
    }
    let r = 1;
    while (r <= nv) {
        let p = r;
        while (p <= nv && risch_op(33, 9, (p - 1) * nv + r, 0) == 0) { p = p + 1; }
        if (p > nv) { return 0; }
        if (p != r) {
            let jj = 1;
            while (jj <= nv) {
                let i1 = (r - 1) * nv + jj;
                let i2 = (p - 1) * nv + jj;
                let tmp = risch_op(33, 8, i1, 0);
                risch_op(33, 7, i1, risch_op(33, 8, i2, 0));
                risch_op(33, 7, i2, tmp);
                jj = jj + 1;
            }
            let tr = risch_op(33, 10, r, 0);
            risch_op(33, 11, r, risch_op(33, 10, p, 0));
            risch_op(33, 11, p, tr);
        }
        let pa = risch_op(33, 8, (r - 1) * nv + r, 0);
        let j = r;
        while (j <= nv) {
            let idx = (r - 1) * nv + j;
            let qv = sl_qdiv(risch_op(33, 8, idx, 0), pa);
            if (qv == 0) { return 0; }
            risch_op(33, 7, idx, qv);
            j = j + 1;
        }
        let nrhs = integ_div(risch_op(33, 10, r, 0), pa);
        if (nrhs == 0) { return 0; }
        risch_op(33, 11, r, nrhs);
        let i = 1;
        while (i <= nv) {
            if (i != r && risch_op(33, 9, (i - 1) * nv + r, 0) != 0) {
                let fa = risch_op(33, 8, (i - 1) * nv + r, 0);
                j = r;
                while (j <= nv) {
                    let prod = sl_qmul(fa, risch_op(33, 8, (r - 1) * nv + j, 0));
                    if (prod == 0) { return 0; }
                    let ridx = (i - 1) * nv + j;
                    let nv2 = sl_qsub(risch_op(33, 8, ridx, 0), prod);
                    if (nv2 == 0) { return 0; }
                    risch_op(33, 7, ridx, nv2);
                    j = j + 1;
                }
                let pnode = integ_simp(risch_op(24, 3, fa, risch_op(33, 10, r, 0)));
                if (pnode == 0) { return 0; }
                let rhs_i = integ_simp(risch_op(24, 4, risch_op(33, 10, i, 0), mkneg(pnode)));
                if (rhs_i == 0) { return 0; }
                risch_op(33, 11, i, rhs_i);
            }
            i = i + 1;
        }
        r = r + 1;
    }
    risch_op(33, 12, nv, 0);
    return 1;
}

fn sl_irr_setup_partial(e, v, mode) {
    risch_op(32, 20, 0, 0);
    integ_clear_err();
    if (sl_irf_collect(e) == 0) { return 0; }
    let ir_num = risch_op(33, 15, 1, 0);
    let ir_den = risch_op(33, 15, 2, 0);
    if (risch_op(5, ir_num, v, 1) == 0) { return 0; }
    if (risch_op(5, ir_den, v, 2) == 0) { return 0; }
    let pdeg = risch_op(6, 1, -1, 0);
    let qdeg = risch_op(6, 2, -1, 0);
    if (qdeg < 1 || (mode == 1 && qdeg > 10) || qdeg > 24) { return 0; }
    let qlead = risch_op(6, 2, qdeg, 0);
    if (nk(qlead) != K_NUM || iszero(qlead)) { return 0; }
    risch_op(26, 20, 0, 0);
    let qorig = risch_op(33, 13, 0, 0);
    if (qorig == 0) { return 0; }
    let qmon = risch_op(26, 17, qorig, qlead);
    if (qmon == 0) { return 0; }
    let qast = sl_ir_poly_ast(0, v);
    if (sl_irr_collect_factors(qast, v, qdeg, mode) == 0) { return 0; }
    let part = 0;
    if (pdeg >= qdeg) {
        let allnum = 1;
        let k = 0;
        while (k <= pdeg) {
            if (nk(risch_op(6, 1, k, 0)) != K_NUM) { allnum = 0; }
            k = k + 1;
        }
        if (allnum == 1) {
            let pup = risch_op(26, 2, pdeg + 1, 0);
            k = 0;
            while (k <= pdeg) {
                risch_op(28, 6, risch_op(6, 1, k, 0), 0);
                risch_op(28, 7, pup, k);
                k = k + 1;
            }
            let quot = risch_op(26, 12, pup, qorig);
            let rem = risch_op(26, 13, 0, 0);
            if (quot == 0 || risch_op(26, 19, 0, 0) == 0 || risch_op(10, rem, -1, 0) >= qdeg) { return 0; }
            if (mode == 1) { part = sl_irr_int_poly(quot, v); }
            else { part = sl_irr_ast_from_upoly(quot, v); }
            if (part == 0) { return 0; }
            risch_op(32, 7, 0, 0);
            let dr = risch_op(10, rem, -1, 0);
            k = 0;
            while (k < qdeg) {
                if (k <= dr) { risch_op(32, 8, risch_op(10, rem, k, 0), 0); }
                else { risch_op(32, 8, mknum(0, 1), 0); }
                k = k + 1;
            }
        } else {
            risch_op(32, 10, 0, 0);
            k = 0;
            while (k <= pdeg) { risch_op(32, 11, risch_op(6, 1, k, 0), 0); k = k + 1; }
            k = 0;
            while (k <= qdeg) { risch_op(32, 12, risch_op(6, 2, k, 0), 0); k = k + 1; }
            part = sl_irr_ast_div_build(v, pdeg, qdeg, mode);
            if (part == 0) { return 0; }
        }
    } else {
        risch_op(32, 7, 0, 0);
        let k = 0;
        while (k < qdeg) {
            if (k <= pdeg) { risch_op(32, 8, risch_op(6, 1, k, 0), 0); }
            else { risch_op(32, 8, mknum(0, 1), 0); }
            k = k + 1;
        }
    }
    risch_op(33, 1, 0, 0);
    let nv = 0;
    let nf = risch_op(9, 1, 0, 0);
    let i = 1;
    while (i <= nf) {
        let fid = risch_op(32, 6, i, 0);
        let fm = risch_op(9, 3, i, 0);
        let fd = risch_op(9, 4, i, 0);
        let k = 1;
        while (k <= fm) {
            let div = risch_op(26, 14, fid, k);
            if (div == 0) { return 0; }
            let quot = risch_op(26, 10, qmon, div);
            if (quot == 0) { return 0; }
            let basis = risch_op(26, 16, quot, qlead);
            if (basis == 0) { return 0; }
            if (fd == 1) {
                risch_op(33, 2, basis, 0);
                risch_op(33, 3, i, k);
                nv = nv + 1;
            } else {
                if (fd == 2) {
                    risch_op(33, 2, basis, 1);
                    risch_op(33, 3, i, k);
                    risch_op(33, 2, basis, 0);
                    risch_op(33, 3, i, k);
                    nv = nv + 2;
                } else {
                    let xdeg = 0;
                    while (xdeg < fd) {
                        risch_op(33, 2, basis, xdeg);
                        risch_op(33, 3, i, k);
                        nv = nv + 1;
                        xdeg = xdeg + 1;
                    }
                }
            }
            k = k + 1;
        }
        i = i + 1;
    }
    if (nv != qdeg) { return 0; }
    if (sl_irr_build_and_solve(nv, qdeg) == 0) { integ_clear_err(); return 0; }
    risch_op(32, 20, part, 1);
    return 1;
}

fn sl_integ_log_deriv_ext(e, v) {
    risch_op(25, 1, 0, 0);
    if (sl_irf_collect(e) != 0) {
        let d = risch_op(33, 15, 2, 0);
        risch_op(25, 2, d, 0);
        sl_ild_factor_walk(d);
        if (nk(d) == K_ADD && risch_op(7, d, v, 0) == 1) {
            let u = sl_ild_div_var(d, mkvar(v));
            if (u != 0) { risch_op(25, 2, u, 0); }
        }
    }
    sl_ild_walk(e);
    let nc = risch_op(25, 3, 0, 0);
    let idx = 1;
    while (idx <= nc) {
        let cand = risch_op(25, 4, idx, 0);
        let du = integ_diff(cand, v);
        if (du != 0) {
            let eu = risch_op(24, 3, e, cand);
            let sum = risch_op(24, 4, eu, mkneg(du));
            let lhs = integ_simp(sum);
            if (lhs != 0 && iszero(lhs)) {
                let out = integ_simp(integ_func(K_LN, integ_abs(cand)));
                if (out != 0) { return out; }
            }
        }
        idx = idx + 1;
    }
    return 0;
}

fn sl_qadd(a, b) { return risch_op(23, 1, a, b); }
fn sl_qsub(a, b) { return risch_op(23, 2, a, b); }
fn sl_qmul(a, b) { return risch_op(23, 3, a, b); }
fn sl_qdiv(a, b) { return risch_op(23, 4, a, b); }

fn sl_asin_form(e, v) {
    if (risch_op(1, e, v, 0) == 0 || poly_deg() != 2) { return 0; }
    let c0 = poly_coef(0);
    let c1 = poly_coef(1);
    let c2 = poly_coef(2);
    if (iszero(c1) == 0 || iszero(c0) == 1 || iszero(c2) == 1) { return 0; }
    let s0 = sign(c0);
    let s2 = sign(c2);
    if ((s0 != 1 && s0 != 2) || (s2 != -1 && s2 != 3)) { return 0; }
    let n2 = mkneg(c2);
    let ratio = integ_div(n2, c0);
    if (ratio == 0) { return 0; }
    let half = mknum(1, 2);
    let rt = risch_op(24, 2, ratio, half);
    if (rt == 0) { return 0; }
    let arg = risch_op(24, 3, mkvar(v), rt);
    if (arg == 0) { return 0; }
    let asn = integ_func(K_ASIN, arg);
    let beta = risch_op(24, 2, n2, mknum(-1, 2));
    if (beta == 0) { return 0; }
    let res = risch_op(24, 3, beta, asn);
    if (res == 0) { return 0; }
    return integ_simp(res);
}

fn sl_sqrt_quad(e, v) {
    if (risch_op(1, e, v, 0) == 0 || poly_deg() != 2) { return 0; }
    let c0 = poly_coef(0);
    let c1 = poly_coef(1);
    let c2 = poly_coef(2);
    if (iszero(c1) == 0 || iszero(c0) == 1 || iszero(c2) == 1) { return 0; }
    let s0 = sign(c0);
    let s2 = sign(c2);
    if ((s0 != 1 && s0 != 2) || (s2 != -1 && s2 != 3)) { return 0; }
    let n2 = mkneg(c2);
    let x = mkvar(v);
    let half = mknum(1, 2);
    let t1 = risch_op(24, 3, risch_op(24, 3, x, half), integ_func(K_SQRT, e));
    let ratio = integ_div(n2, c0);
    if (t1 == 0 || ratio == 0) { return 0; }
    let rt = risch_op(24, 2, ratio, half);
    let sqc2 = risch_op(24, 2, n2, half);
    if (rt == 0 || sqc2 == 0) { return 0; }
    let arg = risch_op(24, 3, x, rt);
    if (arg == 0) { return 0; }
    let asn = integ_func(K_ASIN, arg);
    let den = risch_op(24, 3, mknum(2, 1), sqc2);
    let coef = integ_div(c0, den);
    if (coef == 0) { return 0; }
    let t2 = risch_op(24, 3, coef, asn);
    if (t2 == 0) { return 0; }
    let res = risch_op(24, 4, t1, t2);
    if (res == 0) { return 0; }
    return integ_simp(res);
}

fn sl_atan_form(e, v) {
    if (risch_op(1, e, v, 0) == 0 || poly_deg() != 2) { return 0; }
    let c0 = poly_coef(0);
    let c1 = poly_coef(1);
    let c2 = poly_coef(2);
    if (iszero(c1) == 0 || iszero(c0) == 1 || iszero(c2) == 1) { return 0; }
    let s0 = sign(c0);
    let s2 = sign(c2);
    if ((s0 != 1 && s0 != 2) || (s2 != 1 && s2 != 2)) { return 0; }
    let prod = risch_op(24, 3, c0, c2);
    if (prod == 0) { return 0; }
    let root = risch_op(24, 2, prod, mknum(1, 2));
    if (root == 0) { return 0; }
    let num = risch_op(24, 3, c2, mkvar(v));
    let arg = integ_div(num, root);
    if (arg == 0) { return 0; }
    let atn = integ_func(K_ATAN, arg);
    let res = integ_div(atn, root);
    if (res == 0) { return 0; }
    return integ_simp(res);
}

fn sl_ixs_rad(f) {
    if (f == 0 || nk(f) != K_POW || nnum(f) != -1) { return 0; }
    if (nden(f) == 1 && nk(na(f)) == K_SQRT) { return na(na(f)); }
    if (nden(f) == 2) { return na(f); }
    return 0;
}

fn sl_ixs_find_node(cur) {
    if (nk(cur) == K_MUL) {
        let l = sl_ixs_find_node(na(cur));
        if (l != 0) { return l; }
        return sl_ixs_find_node(nb(cur));
    }
    if (sl_ixs_rad(cur) != 0) { return cur; }
    return 0;
}

fn sl_ixs_has_node(cur, target) {
    if (cur == target) { return 1; }
    if (nk(cur) == K_MUL) {
        if (sl_ixs_has_node(na(cur), target) == 1) { return 1; }
        return sl_ixs_has_node(nb(cur), target);
    }
    return 0;
}

fn sl_ixs_drop_first(cur, target) {
    if (cur == target) { return 0; }
    if (nk(cur) == K_MUL) {
        let a = na(cur);
        let b = nb(cur);
        if (sl_ixs_has_node(a, target) == 1) {
            let ra = sl_ixs_drop_first(a, target);
            if (ra == 0) { return b; }
            return risch_op(24, 3, ra, b);
        }
        let rb = sl_ixs_drop_first(b, target);
        if (rb == 0) { return a; }
        return risch_op(24, 3, a, rb);
    }
    return cur;
}

fn sl_x_over_sqrt(e, v) {
    if (nk(e) != K_MUL) { return 0; }
    let sq = sl_ixs_find_node(e);
    if (sq == 0) { return 0; }
    let rad = sl_ixs_rad(sq);
    let rest = sl_ixs_drop_first(e, sq);
    if (rest == 0 || integ_lin_prep(rest, v) == 0) {
        integ_clear_err();
        return 0;
    }
    let a = integ_a();
    let b = integ_b();
    if (risch_op(1, rad, v, 0) == 0 || poly_deg() != 2) { return 0; }
    let c1 = poly_coef(1);
    let c2 = poly_coef(2);
    if (iszero(c1) == 0 || iszero(c2) == 1) { return 0; }
    let sqrtrad = integ_func(K_SQRT, rad);
    let res = 0;
    if (iszero(a) == 0) {
        let coef = integ_div(a, c2);
        if (coef == 0) { return 0; }
        res = risch_op(24, 3, coef, sqrtrad);
    }
    if (iszero(b) == 0) {
        let af = sl_asin_form(rad, v);
        if (af == 0) { return 0; }
        let baf = risch_op(24, 3, b, af);
        if (res == 0) { res = baf; }
        else { res = risch_op(24, 4, res, baf); }
    }
    if (res == 0) { return 0; }
    return integ_simp(res);
}

fn sl_has_abs_var(n, name) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_ABS && nk(na(n)) == K_VAR && ntxt(na(n)) == name) { return 1; }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_CMP) {
        if (sl_has_abs_var(na(n), name) == 1) { return 1; }
        return sl_has_abs_var(nb(n), name);
    }
    if (k == K_POW || k == K_SQRT || k == K_ABS || k == K_EXP || k == K_LN || k == K_LOG || k == K_SGN || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN) {
        return sl_has_abs_var(na(n), name);
    }
    return 0;
}

fn sl_abs_to_var(n, name) {
    if (n == 0 || sl_has_abs_var(n, name) == 0) { return n; }
    let k = nk(n);
    if (k == K_ABS && nk(na(n)) == K_VAR && ntxt(na(n)) == name) { return na(n); }
    if (k == K_ADD) { return risch_op(24, 4, sl_abs_to_var(na(n), name), sl_abs_to_var(nb(n), name)); }
    if (k == K_MUL) { return risch_op(24, 3, sl_abs_to_var(na(n), name), sl_abs_to_var(nb(n), name)); }
    if (k == K_POW) { return risch_op(24, 1, sl_abs_to_var(na(n), name), nnum(n)); }
    if (k == K_POWE) { return risch_op(24, 2, sl_abs_to_var(na(n), name), sl_abs_to_var(nb(n), name)); }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_ABS || k == K_SQRT) {
        return integ_func(k, sl_abs_to_var(na(n), name));
    }
    if (k == K_CMP || k == K_UNKNOWN) {
        return risch_op(2, n, sl_abs_to_var(na(n), name), sl_abs_to_var(nb(n), name));
    }
    return n;
}

fn sl_mono_rec(n, v) {
    if (risch_op(7, n, v, 0) == 0) {
        risch_op(20, 1, n, 0);
        return mknum(0, 1);
    }
    let k = nk(n);
    if (k == K_VAR) {
        if (risch_op(22, ntxt(n), v, 0) == 1) {
            risch_op(20, 1, mknum(1, 1), 0);
            return mknum(1, 1);
        }
        return 0;
    }
    if (k == K_SQRT) {
        let ech = sl_mono_rec(na(n), v);
        if (ech == 0) { return 0; }
        let chc = risch_op(20, 3, 0, 0);
        if (isone(chc) == 0) {
            let s = sign(chc);
            if (s != 1 && s != 2 && s != 0) { return 0; }
            chc = integ_func(K_SQRT, chc);
        }
        risch_op(20, 1, chc, 0);
        return sl_qmul(ech, mknum(1, 2));
    }
    if (k == K_POW) {
        let ecb = sl_mono_rec(na(n), v);
        if (ecb == 0) { return 0; }
        let cbc = risch_op(20, 3, 0, 0);
        if (isone(cbc) == 0) {
            cbc = risch_op(24, 1, cbc, nnum(n));
            if (cbc == 0) { return 0; }
        }
        risch_op(20, 1, cbc, 0);
        return sl_qmul(ecb, mknum(nnum(n), 1));
    }
    if (k == K_POWE && nk(nb(n)) == K_NUM) {
        let ece = sl_mono_rec(na(n), v);
        if (ece == 0) { return 0; }
        let cec = risch_op(20, 3, 0, 0);
        if (isone(cec) == 0) {
            if (sign(cec) != 1) { return 0; }
            cec = risch_op(24, 2, cec, nb(n));
            if (cec == 0) { return 0; }
        }
        risch_op(20, 1, cec, 0);
        return sl_qmul(ece, nb(n));
    }
    if (k == K_MUL) {
        let ema = sl_mono_rec(na(n), v);
        if (ema == 0) { return 0; }
        let ca = risch_op(20, 3, 0, 0);
        let emb = sl_mono_rec(nb(n), v);
        if (emb == 0) { return 0; }
        let cb = risch_op(20, 3, 0, 0);
        let cm = risch_op(24, 3, ca, cb);
        if (cm == 0) { return 0; }
        risch_op(20, 1, cm, 0);
        return sl_qadd(ema, emb);
    }
    return 0;
}

fn sl_monomial(e, v) {
    if (risch_op(7, e, v, 0) == 0) { return 0; }
    let ex = sl_mono_rec(e, v);
    if (ex == 0) { return 0; }
    let raw_c = risch_op(20, 3, 0, 0);
    let ca = integ_simp(raw_c);
    if (ca == 0) {
        integ_clear_err();
        ca = raw_c;
    }
    risch_op(20, 1, ca, 0);
    return ex;
}

fn sl_monocoef() {
    return risch_op(20, 2, 0, 0);
}

fn sl_ier_lin_coef(arg, v) {
    if (risch_op(1, arg, v, 1) == 0 || poly_deg() != 1) { return 0; }
    let a = poly_coef(1);
    let b = poly_coef(0);
    if (risch_op(7, a, v, 0) != 0 || risch_op(7, b, v, 0) != 0 || iszero(b) == 0) { return 0; }
    return a;
}

fn sl_ier_find_node(cur, v) {
    let k = nk(cur);
    if (k == K_MUL) {
        let l = sl_ier_find_node(na(cur), v);
        if (l != 0) { return l; }
        return sl_ier_find_node(nb(cur), v);
    }
    if (k == K_EXP) {
        let a1 = sl_ier_lin_coef(na(cur), v);
        if (a1 != 0) { risch_op(20, 1, a1, 0); return cur; }
    }
    if (k == K_POWE && nk(na(cur)) == K_E) {
        let a2 = sl_ier_lin_coef(nb(cur), v);
        if (a2 != 0) { risch_op(20, 1, a2, 0); return cur; }
    }
    return 0;
}

fn sl_exp_rat(e, v) {
    if (sl_irf_collect(e) == 0) { return 0; }
    let num0 = risch_op(33, 15, 1, 0);
    let den0 = risch_op(33, 15, 2, 0);
    let enode = sl_ier_find_node(num0, v);
    if (enode == 0) { return 0; }
    let ier_a = risch_op(20, 3, 0, 0);
    if (ier_a == 0 || iszero(ier_a) == 1) { return 0; }
    let num = sl_ixs_drop_first(num0, enode);
    if (num == 0) {
        if (num0 == enode) { num = mknum(1, 1); }
        else { return 0; }
    }
    if (risch_op(5, num, v, 1) == 0) { return 0; }
    let pdeg = risch_op(6, 1, -1, 0);
    if (pdeg > 1) { return 0; }
    let p = mknum(0, 1);
    if (pdeg == 1) { p = risch_op(6, 1, 1, 0); }
    let q = risch_op(6, 1, 0, 0);
    if (risch_op(5, den0, v, 2) == 0) { return 0; }
    if (risch_op(6, 2, -1, 0) != 2) { return 0; }
    let q2 = risch_op(6, 2, 2, 0);
    let q1 = risch_op(6, 2, 1, 0);
    let q0 = risch_op(6, 2, 0, 0);
    if (iszero(q2) == 1) { return 0; }
    if (isone(q2) == 0) {
        q1 = integ_div(q1, q2);
        q0 = integ_div(q0, q2);
        p = integ_div(p, q2);
        q = integ_div(q, q2);
        if (q1 == 0 || q0 == 0 || p == 0 || q == 0) { return 0; }
    }
    let c = integ_div(q1, mknum(2, 1));
    if (c == 0) { return 0; }
    let chk = integ_simp(mkadd(q0, mkneg(mkmul(c, c))));
    if (chk == 0 || iszero(chk) == 0) { return 0; }
    let B = integ_div(p, ier_a);
    if (B == 0) { return 0; }
    let rhs = mkmul(B, mkadd(mkmul(ier_a, c), mknum(-1, 1)));
    let diff = integ_simp(mkadd(q, mkneg(rhs)));
    if (diff == 0 || iszero(diff) == 0) { return 0; }
    let x = mkvar(v);
    let S = integ_div(B, mkadd(x, c));
    if (S == 0) { return 0; }
    let efac = integ_func(K_EXP, mkmul(ier_a, x));
    return integ_simp(mkmul(efac, S));
}

fn sl_int_lin(f, a, k) {
    if (k == 1) {
        return integ_simp(mkmul(a, integ_func(K_LN, integ_abs(f))));
    }
    let fp = risch_op(24, 1, f, 1 - k);
    let c = integ_div(a, mknum(1 - k, 1));
    if (fp == 0 || c == 0) { return 0; }
    return integ_simp(mkmul(c, fp));
}

fn sl_int_quad_i(f, b, d, k, v) {
    let s = sign(d);
    if (s == 4 && risch_op(7, d, v, 0) == 0) {
        s = sl_eval_sgn(d);
    }
    let cur_i = 0;
    let two = mknum(2, 1);
    if (s == 1) {
        let sq = integ_func(K_SQRT, d);
        let top = mkadd(mkmul(two, mkvar(v)), b);
        let arg = integ_div(top, sq);
        if (arg == 0) { return 0; }
        cur_i = integ_div(mkmul(two, integ_func(K_ATAN, arg)), sq);
    } else {
        if (s == -1) {
            let sq2 = integ_func(K_SQRT, mkneg(d));
            let top2 = mkadd(mkmul(two, mkvar(v)), b);
            let lo = mkadd(top2, mkneg(sq2));
            let hi = mkadd(top2, sq2);
            let invhi = risch_op(24, 1, hi, -1);
            if (invhi == 0) { return 0; }
            let ratio = mkmul(lo, invhi);
            cur_i = integ_div(integ_func(K_LN, integ_abs(ratio)), sq2);
        } else {
            return 0;
        }
    }
    if (cur_i == 0) { return 0; }
    let m = 2;
    while (m <= k) {
        let topm = mkadd(mkmul(two, mkvar(v)), b);
        let kd = integ_simp(mkmul(mknum(m - 1, 1), d));
        let fp = risch_op(24, 1, f, 1 - m);
        if (kd == 0 || fp == 0) { return 0; }
        let t1 = integ_div(integ_simp(mkmul(topm, fp)), kd);
        let c2 = integ_div(mknum(2 * (2 * m - 3), 1), kd);
        if (t1 == 0 || c2 == 0) { return 0; }
        let t2 = integ_simp(mkmul(c2, cur_i));
        cur_i = integ_simp(mkadd(t1, t2));
        if (cur_i == 0) { return 0; }
        m = m + 1;
    }
    return cur_i;
}

fn sl_int_quad(f, b, c, bn, cn, k, v) {
    let two = mknum(2, 1);
    let half = integ_div(bn, two);
    let disc = integ_simp(mkadd(mkmul(mknum(4, 1), c), mkneg(mkmul(b, b))));
    let out = 0;
    if (k == 1) {
        let sdisc = sign(disc);
        if (sdisc == 4 && risch_op(7, disc, v, 0) == 0) {
            sdisc = sl_eval_sgn(disc);
        }
        let larg = f;
        if (sdisc != 1) { larg = integ_abs(f); }
        out = integ_simp(mkmul(half, integ_func(K_LN, larg)));
    } else {
        let fp = risch_op(24, 1, f, 1 - k);
        out = integ_simp(mkmul(half, integ_div(fp, mknum(1 - k, 1))));
    }
    let bhalf = integ_div(mkmul(bn, b), two);
    let d0 = integ_simp(mkadd(cn, mkneg(bhalf)));
    let iq = sl_int_quad_i(f, b, disc, k, v);
    if (iszero(d0) == 0) {
        if (iq == 0) { return 0; }
        let t2 = integ_simp(mkmul(d0, iq));
        if (out == 0) { out = t2; }
        else { out = integ_simp(mkadd(out, t2)); }
    }
    return out;
}

fn irr_int_quart(f, b, c, a3, a2, a1, a0, k, v) {
    if (k != 1) {
        return 0;
    }
    let sc = sign(c);
    if (sc <= 0 || sc == 3) {
        return 0;
    }
    let x = mkvar(v);
    let four = mknum(4, 1);
    let two = mknum(2, 1);
    let t = integ_func(K_SQRT, c);
    let twoT = mkmul(two, t);
    let s2 = mkadd(twoT, mkneg(b));
    let ss2 = sl_eval_sgn(s2);
    if (ss2 == 0 || ss2 == 3 || ss2 == 4) {
        return 0;
    }
    if (ss2 == -1) {
        let b2 = mkmul(b, b);
        let fourc = mkmul(four, c);
        let delta = integ_simp(mkadd(b2, mkneg(fourc)));
        let sb = sign(b);
        if (sb <= 0 || sb == 3) { return 0; }
        let sd = sl_eval_sgn(delta);
        if (sd <= 0 || sd == 3 || sd == 4) { return 0; }
        let sqd = integ_func(K_SQRT, delta);
        let r1 = integ_div(mkadd(b, mkneg(sqd)), two);
        let r2 = integ_div(mkadd(b, sqd), two);
        let x2s = mkpow(x, 2);
        let f1 = mkadd(x2s, r1);
        let f2 = mkadd(x2s, r2);
        let A1 = integ_div(mkadd(a1, mkneg(mkmul(a3, r1))), sqd);
        let A2 = integ_div(mkadd(mkmul(a3, r2), mkneg(a1)), sqd);
        let B1 = integ_div(mkadd(a0, mkneg(mkmul(a2, r1))), sqd);
        let B2 = integ_div(mkadd(mkmul(a2, r2), mkneg(a0)), sqd);
        let sr1 = integ_func(K_SQRT, r1);
        let sr2 = integ_func(K_SQRT, r2);
        let l1 = integ_simp(mkmul(integ_div(A1, two), integ_func(K_LN, f1)));
        let l2 = integ_simp(mkmul(integ_div(A2, two), integ_func(K_LN, f2)));
        let at1s = integ_simp(mkmul(integ_div(B1, sr1), integ_func(K_ATAN, integ_div(x, sr1))));
        let at2s = integ_simp(mkmul(integ_div(B2, sr2), integ_func(K_ATAN, integ_div(x, sr2))));
        return integ_simp(mkadd(mkadd(l1, l2), mkadd(at1s, at2s)));
    }
    let s = integ_func(K_SQRT, s2);
    let Dq = mkadd(twoT, b);
    let sdq = sl_eval_sgn(Dq);
    if (sdq <= 0 || sdq == 3 || sdq == 4) {
        return 0;
    }
    let sq = integ_func(K_SQRT, Dq);
    let x2 = mkpow(x, 2);
    let sx = mkmul(s, x);
    let q1 = mkadd(mkadd(x2, sx), t);
    let q2 = mkadd(mkadd(x2, mkneg(sx)), t);
    let invq2 = mkpow(q2, -1);
    let ratio = mkmul(q1, invq2);
    let lnratio = integ_func(K_LN, integ_abs(ratio));
    let fourst = mkmul(four, mkmul(s, t));
    let log1 = integ_div(lnratio, fourst);
    let arg1 = integ_div(mkadd(mkmul(two, x), s), sq);
    let arg2 = integ_div(mkadd(mkmul(two, x), mkneg(s)), sq);
    let at1 = integ_func(K_ATAN, arg1);
    let at2 = integ_func(K_ATAN, arg2);
    let atanSum = mkadd(at1, at2);
    let atcoef = mkmul(two, mkmul(t, sq));
    let int1 = mkadd(log1, integ_div(atanSum, atcoef));
    let lcoef2 = mkmul(four, s);
    let x2b = mkadd(mkmul(two, x2), b);
    let denx = mkmul(s, sq);
    let atx = integ_func(K_ATAN, integ_div(x2b, denx));
    let intx = integ_div(atx, denx);
    let intx2 = mkadd(mkneg(integ_div(lnratio, lcoef2)), integ_div(atanSum, mkmul(two, sq)));
    let alpha = integ_div(a3, four);
    let lnf = integ_func(K_LN, integ_abs(f));
    let out = integ_simp(mkmul(alpha, lnf));
    out = mkadd(out, mkmul(a2, intx2));
    let twoB = mkmul(two, b);
    let a2b = mkmul(alpha, twoB);
    let bodd = mkadd(a1, mkneg(a2b));
    out = mkadd(out, mkmul(bodd, intx));
    out = mkadd(out, mkmul(a0, int1));
    return integ_simp(out);
}

fn sl_int_factors(v) {
    let out = 0;
    let col = 1;
    let nf = risch_op(9, 1, 0, 0);
    let i = 1;
    while (i <= nf) {
        let f = risch_op(9, 2, i, 0);
        let mult = risch_op(9, 3, i, 0);
        let deg = risch_op(9, 4, i, 0);
        let fb = risch_op(9, 5, i, 0);
        let fc = risch_op(9, 6, i, 0);
        let k = 1;
        while (k <= mult) {
            let term = 0;
            if (deg == 1) {
                term = sl_int_lin(f, risch_op(9, 7, col, 0), k);
                col = col + 1;
            } else {
                if (deg == 2) {
                    term = sl_int_quad(f, fb, fc, risch_op(9, 7, col, 0), risch_op(9, 7, col + 1, 0), k, v);
                    col = col + 2;
                } else {
                    term = irr_int_quart(f, fb, fc, risch_op(9, 7, col + 3, 0), risch_op(9, 7, col + 2, 0), risch_op(9, 7, col + 1, 0), risch_op(9, 7, col, 0), k, v);
                    col = col + 4;
                }
            }
            if (term != 0) {
                if (out == 0) { out = term; }
                else { out = integ_simp(mkadd(out, term)); }
            }
            k = k + 1;
        }
        i = i + 1;
    }
    return out;
}

fn sl_expand_rep_add_den(e) {
    if (e == 0) { return 0; }
    let k = nk(e);
    if (k == K_POW && nden(e) == 1 && nnum(e) <= -2 && nnum(e) >= -6 && nk(na(e)) == K_ADD) {
        let de = integ_expand(mkpow(na(e), 0 - nnum(e)));
        if (de != 0 && nk(de) == K_ADD) { return mkpow(de, -1); }
        return e;
    }
    if (k == K_MUL) {
        let a = na(e);
        let b = nb(e);
        if (nk(b) == K_POW && nden(b) == 1 && nnum(b) <= -2 && nnum(b) >= -6 && nk(na(b)) == K_ADD) {
            let db = integ_expand(mkpow(na(b), 0 - nnum(b)));
            if (db != 0 && nk(db) == K_ADD) { return mkmul(a, mkpow(db, -1)); }
        }
        if (nk(a) == K_POW && nden(a) == 1 && nnum(a) <= -2 && nnum(a) >= -6 && nk(na(a)) == K_ADD) {
            let da = integ_expand(mkpow(na(a), 0 - nnum(a)));
            if (da != 0 && nk(da) == K_ADD) { return mkmul(b, mkpow(da, -1)); }
        }
    }
    return e;
}

fn sl_param_quad_eval(p1, p0, q2, q1, q0, v) {
    if (q2 == 0 || iszero(q2) == 1) { return 0; }
    let u = mkvar(v);
    let two = mknum(2, 1);
    if (iszero(q0) == 1) {
        if (iszero(q1) == 1) {
            let out_u2 = 0;
            if (iszero(p1) == 0) {
                out_u2 = integ_simp(mkmul(integ_div(p1, q2), integ_func(K_LN, integ_abs(u))));
            }
            if (iszero(p0) == 0) {
                let t_u2 = mkneg(integ_div(p0, mkmul(q2, u)));
                if (out_u2 == 0) { out_u2 = t_u2; } else { out_u2 = integ_simp(mkadd(out_u2, t_u2)); }
            }
            return out_u2;
        }
        let out_z = 0;
        if (iszero(p0) == 0) {
            let cu = integ_div(p0, q1);
            if (cu == 0) { return 0; }
            out_z = integ_simp(mkmul(cu, integ_func(K_LN, integ_abs(u))));
        }
        let rem_p = integ_simp(mkadd(p1, mkneg(integ_div(mkmul(p0, q2), q1))));
        if (rem_p != 0 && iszero(rem_p) == 0) {
            let linf = mkadd(mkmul(q2, u), q1);
            let tlin = integ_simp(mkmul(integ_div(rem_p, q2), integ_func(K_LN, integ_abs(linf))));
            if (tlin == 0) { return 0; }
            if (out_z == 0) { out_z = tlin; } else { out_z = integ_simp(mkadd(out_z, tlin)); }
        }
        return out_z;
    }
    if (iszero(q1) == 1) {
        if (iszero(q0) == 1) { return 0; }
        let out0 = 0;
        if (iszero(p1) == 0) {
            let qpoly0 = mkadd(mkmul(q2, mkpow(u, 2)), q0);
            out0 = integ_simp(mkmul(integ_div(p1, mkmul(two, q2)), integ_func(K_LN, integ_abs(qpoly0))));
        }
        if (iszero(p0) == 0) {
            let prod0 = integ_simp(mkmul(q2, q0));
            if (prod0 == 0 || alg_op(62, 1, prod0, 0) == 1) { return 0; }
            let sp = sign(prod0);
            if (sp == 4 && risch_op(7, prod0, v, 0) == 0) {
                let esp = sl_eval_sgn(prod0);
                if (esp == -1 || esp == 1) { sp = esp; }
            }
            let t0 = 0;
            if (sp == -1) {
                let rneg = integ_simp(integ_func(K_SQRT, mkneg(prod0)));
                if (rneg == 0) { return 0; }
                let q2u = mkmul(q2, u);
                let rat0 = integ_div(mkadd(q2u, mkneg(rneg)), mkadd(q2u, rneg));
                t0 = integ_simp(mkmul(integ_div(p0, mkmul(two, rneg)), integ_func(K_LN, integ_abs(rat0))));
            } else {
                let rpos = integ_simp(integ_func(K_SQRT, prod0));
                if (rpos == 0 || alg_op(62, 1, rpos, 0) == 1) { return 0; }
                let arg0 = integ_div(mkmul(q2, u), rpos);
                if (isone(q0) == 1) { arg0 = mkmul(rpos, u); }
                t0 = integ_simp(mkmul(integ_div(p0, rpos), integ_func(K_ATAN, arg0)));
            }
            if (t0 == 0) { return 0; }
            if (out0 == 0) { out0 = t0; } else { out0 = integ_simp(mkadd(out0, t0)); }
        }
        return out0;
    }
    let b = integ_div(q1, q2);
    let c = integ_div(q0, q2);
    let bn = integ_div(p1, q2);
    let cn = integ_div(p0, q2);
    if (b == 0 || c == 0 || bn == 0 || cn == 0) { return 0; }
    let disc = integ_simp(mkadd(mkmul(mknum(4, 1), c), mkneg(mkmul(b, b))));
    if (disc == 0 || alg_op(62, 1, disc, 0) == 1) { return 0; }
    if (iszero(disc) == 1) {
        let h = integ_div(b, two);
        let uh = mkadd(u, h);
        let out_sq = 0;
        if (iszero(bn) == 0) {
            out_sq = integ_simp(mkmul(bn, integ_func(K_LN, integ_abs(uh))));
        }
        let rem_sq = integ_simp(mkadd(cn, mkneg(mkmul(bn, h))));
        if (iszero(rem_sq) == 0) {
            let t_sq = mkneg(integ_div(rem_sq, uh));
            if (out_sq == 0) { out_sq = t_sq; } else { out_sq = integ_simp(mkadd(out_sq, t_sq)); }
        }
        return out_sq;
    }
    let fmon = mkadd(mkadd(mkpow(u, 2), mkmul(b, u)), c);
    let out = 0;
    if (iszero(bn) == 0) {
        out = integ_simp(mkmul(integ_div(bn, two), integ_func(K_LN, integ_abs(fmon))));
    }
    let d0 = integ_simp(mkadd(cn, mkneg(integ_div(mkmul(bn, b), two))));
    if (iszero(d0) == 0) {
        let sd = sign(disc);
        if (sd == 4) {
            let esd = sl_eval_sgn(disc);
            if (esd == -1 || esd == 1) { sd = esd; }
        }
        let top = mkadd(mkmul(two, u), b);
        let iq = 0;
        if (sd == -1 || sd == 3) {
            let sqn = integ_simp(integ_func(K_SQRT, mkneg(disc)));
            if (sqn == 0) { return 0; }
            let rat = integ_div(mkadd(top, mkneg(sqn)), mkadd(top, sqn));
            iq = integ_div(integ_func(K_LN, integ_abs(rat)), sqn);
        } else {
            let sqp = integ_simp(integ_func(K_SQRT, disc));
            if (sqp == 0 || alg_op(62, 1, sqp, 0) == 1) { return 0; }
            iq = integ_div(mkmul(two, integ_func(K_ATAN, integ_div(top, sqp))), sqp);
        }
        if (iq == 0) { return 0; }
        let t2 = integ_simp(mkmul(d0, iq));
        if (out == 0) { out = t2; } else { out = integ_simp(mkadd(out, t2)); }
    }
    return out;
}

fn sl_param_rat_int(e, v) {
    if (sl_irf_collect(e) == 0) { return 0; }
    let ir_num = risch_op(33, 15, 1, 0);
    let ir_den = risch_op(33, 15, 2, 0);
    if (risch_op(5, ir_num, v, 1) == 0) { return 0; }
    if (risch_op(5, ir_den, v, 2) == 0) { return 0; }
    let pdeg = risch_op(6, 1, -1, 0);
    let qdeg = risch_op(6, 2, -1, 0);
    if (qdeg == 2 && pdeg >= 0 && pdeg < 2) {
        let p1 = mknum(0, 1);
        if (pdeg == 1) { p1 = risch_op(6, 1, 1, 0); }
        let p0 = risch_op(6, 1, 0, 0);
        return sl_param_quad_eval(p1, p0, risch_op(6, 2, 2, 0), risch_op(6, 2, 1, 0), risch_op(6, 2, 0, 0), v);
    }
    if (qdeg == 4 && pdeg >= 0 && pdeg < 4) {
        let q4 = risch_op(6, 2, 4, 0);
        let q3 = risch_op(6, 2, 3, 0);
        let q2 = risch_op(6, 2, 2, 0);
        let q1 = risch_op(6, 2, 1, 0);
        let q0 = risch_op(6, 2, 0, 0);
        if (iszero(q3) == 0 || iszero(q1) == 0 || iszero(q4) == 1 || iszero(q0) == 1) { return 0; }
        let p3 = mknum(0, 1);
        let p2 = mknum(0, 1);
        let p1 = mknum(0, 1);
        let p0 = risch_op(6, 1, 0, 0);
        if (pdeg >= 1) { p1 = risch_op(6, 1, 1, 0); }
        if (pdeg >= 2) { p2 = risch_op(6, 1, 2, 0); }
        if (pdeg >= 3) { p3 = risch_op(6, 1, 3, 0); }
        let u = mkvar(v);
        let u2 = mkpow(u, 2);
        let two = mknum(2, 1);
        let out = 0;
        if (iszero(p3) == 0 || iszero(p1) == 0) {
            let odd_w = sl_param_quad_eval(p3, p1, q4, q2, q0, "__bw");
            if (odd_w == 0) { return 0; }
            let odd_u = integ_subst(odd_w, "__bw", u2);
            if (odd_u == 0) { integ_clear_err(); return 0; }
            out = integ_simp(integ_div(odd_u, two));
        }
        if (iszero(p2) == 0 || iszero(p0) == 0) {
            let B = integ_div(q2, q4);
            let C = integ_div(q0, q4);
            let a2 = integ_div(p2, q4);
            let a0 = integ_div(p0, q4);
            if (B == 0 || C == 0 || a2 == 0 || a0 == 0 || sign(C) == -1) { return 0; }
            let gam = integ_simp(integ_func(K_SQRT, C));
            if (gam == 0 || iszero(gam) == 1 || alg_op(62, 1, gam, 0) == 1) { return 0; }
            let a0g = integ_div(a0, gam);
            let alpha = integ_simp(integ_div(mkadd(a2, a0g), two));
            let beta = integ_simp(integ_div(mkadd(a2, mkneg(a0g)), two));
            if (iszero(alpha) == 0) {
                let dp = integ_simp(mkadd(B, mkmul(two, gam)));
                if (dp == 0 || alg_op(62, 1, dp, 0) == 1) { return 0; }
                let tp = 0;
                if (iszero(dp) == 1) {
                    tp = mkneg(integ_div(u, mkadd(u2, mkneg(gam))));
                } else {
                    let sdp = sign(dp);
                    if (sdp == 4) {
                        let esdp = sl_eval_sgn(dp);
                        if (esdp == -1 || esdp == 1) { sdp = esdp; }
                    }
                    if (sdp == -1) {
                        let qp = integ_simp(integ_func(K_SQRT, mkneg(dp)));
                        if (qp == 0) { return 0; }
                        let base_p = mkadd(u2, mkneg(gam));
                        let qpu = mkmul(qp, u);
                        let rat_p = integ_div(mkadd(base_p, mkneg(qpu)), mkadd(base_p, qpu));
                        tp = integ_div(integ_func(K_LN, integ_abs(rat_p)), mkmul(two, qp));
                    } else {
                        let kp = integ_simp(integ_func(K_SQRT, dp));
                        if (kp == 0 || alg_op(62, 1, kp, 0) == 1) { return 0; }
                        tp = integ_div(integ_func(K_ATAN, integ_div(mkmul(kp, u), mkadd(gam, mkneg(u2)))), kp);
                    }
                }
                if (tp == 0) { return 0; }
                let term_a = integ_simp(mkmul(alpha, tp));
                if (out == 0) { out = term_a; } else { out = integ_simp(mkadd(out, term_a)); }
            }
            if (iszero(beta) == 0) {
                let dm = integ_simp(mkadd(B, mkneg(mkmul(two, gam))));
                if (dm == 0 || alg_op(62, 1, dm, 0) == 1) { return 0; }
                let tm = 0;
                if (iszero(dm) == 1) {
                    tm = mkneg(integ_div(u, mkadd(u2, gam)));
                } else {
                    let sdm = sign(dm);
                    if (sdm == 4) {
                        let esdm = sl_eval_sgn(dm);
                        if (esdm == -1 || esdm == 1) { sdm = esdm; }
                    }
                    if (sdm == -1) {
                        let qm = integ_simp(integ_func(K_SQRT, mkneg(dm)));
                        if (qm == 0) { return 0; }
                        let base_m = mkadd(u2, gam);
                        let qmu = mkmul(qm, u);
                        let rat_m = integ_div(mkadd(base_m, mkneg(qmu)), mkadd(base_m, qmu));
                        tm = integ_div(integ_func(K_LN, integ_abs(rat_m)), mkmul(two, qm));
                    } else {
                        let km = integ_simp(integ_func(K_SQRT, dm));
                        if (km == 0 || alg_op(62, 1, km, 0) == 1) { return 0; }
                        tm = mkneg(integ_div(integ_func(K_ATAN, integ_div(mkmul(km, u), mkadd(u2, gam))), km));
                    }
                }
                if (tm == 0) { return 0; }
                let term_b = integ_simp(mkmul(beta, tm));
                if (out == 0) { out = term_b; } else { out = integ_simp(mkadd(out, term_b)); }
            }
        }
        return out;
    }
    return 0;
}

fn sl_rational_partial(e, v) {
    if (sl_irr_setup_partial(e, v, 1) == 0) {
        integ_clear_err();
        return sl_param_rat_int(e, v);
    }
    let out = risch_op(9, 0, 0, 0);
    let rint = sl_int_factors(v);
    if (rint != 0) {
        if (out == 0) { out = rint; }
        else { out = integ_simp(mkadd(out, rint)); }
    }
    return sl_expand_rep_add_den(out);
}

fn sl_rn_quad_log_term(g0_ast, g1_ast, a2, a1, a0) {
    let b2 = sl_qmul(a1, a1);
    let ac4 = sl_qmul(mknum(4, 1), sl_qmul(a2, a0));
    let d = sl_qsub(b2, ac4);
    let alpha = sl_qdiv(mkneg(a1), sl_qmul(mknum(2, 1), a2));
    if (d == 0 || alpha == 0) { return 0; }
    let dn = nnum(d);
    let a2n = nnum(a2);
    if (a2n < 0) { a2n = 0 - a2n; }
    let den2 = mknum(2 * a2n, nden(a2));
    if (dn > 0) {
        let beta = integ_div(integ_func(K_SQRT, d), den2);
        let t1 = integ_simp(mkadd(alpha, beta));
        let t2 = integ_simp(mkadd(alpha, mkneg(beta)));
        let arg1 = integ_simp(mkadd(g0_ast, mkmul(t1, g1_ast)));
        let arg2 = integ_simp(mkadd(g0_ast, mkmul(t2, g1_ast)));
        let term1 = mkmul(t1, integ_func(K_LN, integ_abs(arg1)));
        let term2 = mkmul(t2, integ_func(K_LN, integ_abs(arg2)));
        return integ_simp(mkadd(term1, term2));
    }
    if (dn < 0) {
        let beta2 = integ_div(integ_func(K_SQRT, mkneg(d)), den2);
        let u = integ_simp(mkadd(g0_ast, mkmul(alpha, g1_ast)));
        let w = integ_simp(mkmul(beta2, g1_ast));
        let out = 0;
        if (nnum(alpha) != 0) {
            let sumsq = integ_simp(mkadd(mkpow(u, 2), mkpow(w, 2)));
            out = mkmul(alpha, integ_func(K_LN, sumsq));
        }
        let twob = integ_simp(mkmul(mknum(2, 1), beta2));
        let rat_uw = integ_div(u, w);
        if (rat_uw == 0) { return 0; }
        let atn_term = integ_simp(mkmul(twob, integ_func(K_ATAN, rat_uw)));
        if (out == 0) { return atn_term; }
        return integ_simp(mkadd(out, atn_term));
    }
    return 0;
}

fn sl_rn_eval_r2_ast(c2, c1, c0, r, r2) {
    let out = 0;
    if (c2 != 0 && nnum(c2) != 0) {
        let t2 = r2;
        if (isone(c2) == 0) { t2 = mkmul(c2, r2); }
        out = t2;
    }
    if (c1 != 0 && nnum(c1) != 0) {
        let t1 = r;
        if (isone(c1) == 0) { t1 = mkmul(c1, r); }
        if (out == 0) { out = t1; } else { out = mkadd(out, t1); }
    }
    if (c0 != 0 && nnum(c0) != 0) {
        if (out == 0) { out = c0; } else { out = mkadd(out, c0); }
    }
    if (out == 0) { return mknum(0, 1); }
    return out;
}

fn sl_rn_cubic_int(h_id, s_id, v) {
    let a2 = risch_op(10, s_id, 2, 0);
    let a1 = risch_op(10, s_id, 1, 0);
    let a0 = risch_op(10, s_id, 0, 0);
    let h0 = risch_op(10, h_id, 0, 0);
    let h1 = mknum(0, 1);
    let h2 = mknum(0, 1);
    let dh = risch_op(10, h_id, -1, 0);
    if (dh >= 1) { h1 = risch_op(10, h_id, 1, 0); }
    if (dh >= 2) { h2 = risch_op(10, h_id, 2, 0); }
    let three = mknum(3, 1);
    let two = mknum(2, 1);
    let four = mknum(4, 1);
    let a2sq = sl_qmul(a2, a2);
    let p = sl_qsub(a1, sl_qdiv(a2sq, three));
    let a2a1 = sl_qmul(a2, a1);
    let m1 = sl_qdiv(a2a1, three);
    let q = sl_qadd(sl_qsub(sl_qmul(sl_qmul(a2sq, a2), mknum(2, 27)), m1), a0);
    if (p == 0 || q == 0) { return 0; }
    let qh = sl_qdiv(q, two);
    let p3 = sl_qdiv(p, three);
    let d = sl_qadd(sl_qmul(qh, qh), sl_qmul(sl_qmul(p3, p3), p3));
    if (d == 0 || nnum(d) <= 0) { return 0; }
    let qn = nnum(q);
    let pn = nnum(p);
    let abs_q = q;
    if (qn < 0) { abs_q = mkneg(q); }
    let hq = sl_qdiv(abs_q, two);
    let third = mknum(1, 3);
    let t0 = 0;
    if (pn == 0) {
        let cp = risch_op(24, 2, abs_q, third);
        if (cp == 0) { return 0; }
        if (qn >= 0) { t0 = mkneg(cp); } else { t0 = cp; }
    } else {
        let sqd = integ_func(K_SQRT, d);
        let csum = risch_op(24, 2, mkadd(sqd, hq), third);
        if (csum == 0) { return 0; }
        if (qn >= 0) {
            if (pn > 0) {
                let cm1 = risch_op(24, 2, mkadd(sqd, mkneg(hq)), third);
                if (cm1 == 0) { return 0; }
                t0 = mkadd(cm1, mkneg(csum));
            } else {
                let cm2 = risch_op(24, 2, mkadd(hq, mkneg(sqd)), third);
                if (cm2 == 0) { return 0; }
                t0 = mkneg(mkadd(csum, cm2));
            }
        } else {
            if (pn > 0) {
                let cm3 = risch_op(24, 2, mkadd(sqd, mkneg(hq)), third);
                if (cm3 == 0) { return 0; }
                t0 = mkadd(csum, mkneg(cm3));
            } else {
                let cm4 = risch_op(24, 2, mkadd(hq, mkneg(sqd)), third);
                if (cm4 == 0) { return 0; }
                t0 = mkadd(csum, cm4);
            }
        }
    }
    let r = t0;
    if (nnum(a2) != 0) { r = mkadd(t0, sl_qdiv(mkneg(a2), three)); }
    if (r == 0) { return 0; }
    let r2 = risch_op(24, 1, r, 2);
    if (r2 == 0) { return 0; }
    let ta2 = sl_qmul(two, a2);
    let spr = sl_rn_eval_r2_ast(three, ta2, a1, r, r2);
    let disc = sl_rn_eval_r2_ast(three, ta2, sl_qsub(sl_qmul(four, a1), a2sq), r, r2);
    let hr = sl_rn_eval_r2_ast(h2, h1, h0, r, r2);
    let bn2 = sl_qmul(two, h2);
    let bn1 = sl_qsub(sl_qmul(ta2, h2), h1);
    let bn0 = sl_qsub(sl_qmul(a1, h2), h0);
    let bn_num = sl_rn_eval_r2_ast(bn2, bn1, bn0, r, r2);
    let th1 = sl_qmul(three, h1);
    let d2 = sl_qsub(th1, sl_qmul(ta2, h2));
    let d1 = sl_qadd(sl_qsub(sl_qmul(a2, th1), sl_qmul(three, h0)), sl_qmul(sl_qsub(a1, sl_qmul(two, a2sq)), h2));
    let d0 = sl_qsub(sl_qsub(sl_qmul(sl_qmul(two, a1), h1), sl_qmul(a2, h0)), sl_qmul(a2a1, h2));
    let d0_num = sl_rn_eval_r2_ast(d2, d1, d0, r, r2);
    let b1 = r;
    if (nnum(a2) != 0) { b1 = mkadd(r, a2); }
    let c1 = sl_rn_eval_r2_ast(mknum(1, 1), a2, a1, r, r2);
    let xv = mkvar(v);
    let f1 = mkadd(xv, mkneg(r));
    let qf = mkadd(mkadd(mkpow(xv, 2), mkmul(b1, xv)), c1);
    let sq = integ_func(K_SQRT, disc);
    let inv_sq = risch_op(24, 1, sq, -1);
    if (inv_sq == 0) { return 0; }
    let ln1 = integ_func(K_LN, integ_abs(f1));
    let ln2 = integ_func(K_LN, qf);
    let atn = integ_func(K_ATAN, mkmul(mkadd(mkmul(two, xv), b1), inv_sq));
    let total = mkadd(mkadd(mkmul(hr, ln1), mkmul(mkmul(mknum(1, 2), bn_num), ln2)), mkmul(mkmul(d0_num, inv_sq), atn));
    let inv_spr = risch_op(24, 1, spr, -1);
    if (inv_spr == 0) { return 0; }
    let out = risch_op(24, 3, total, inv_spr);
    if (out == 0) { return 0; }
    risch_op(11, 1, 0, 0);
    return out;
}

fn sl_rn_rothstein_trager(h_id, s_id, v) {
    if (risch_op(10, h_id, -2, 0) == 1) { return mknum(0, 1); }
    let ds = risch_op(10, s_id, -1, 0);
    if (ds == 1) {
        return sl_int_lin(sl_irr_ast_from_upoly(s_id, v), risch_op(10, h_id, 0, 0), 1);
    }
    if (ds == 2) {
        let b = risch_op(10, s_id, 1, 0);
        let c = risch_op(10, s_id, 0, 0);
        let bn = mknum(0, 1);
        if (risch_op(10, h_id, -1, 0) >= 1) { bn = risch_op(10, h_id, 1, 0); }
        let cn = risch_op(10, h_id, 0, 0);
        return sl_int_quad(sl_irr_ast_from_upoly(s_id, v), b, c, bn, cn, 1, v);
    }
    risch_op(12, h_id, s_id, 0);
    let q_ast = integ_div(sl_irr_ast_from_upoly(h_id, v), sl_irr_ast_from_upoly(s_id, v));
    if (q_ast != 0) {
        let irp = sl_rational_partial(q_ast, v);
        if (irp != 0) { return irp; }
        integ_clear_err();
    }
    if (ds <= 6) {
        let r_t = sl_rn_resultant_t();
        if (r_t != 0 && risch_op(10, r_t, -1, 0) >= 1) {
            let r_ast = sl_irr_ast_from_upoly(r_t, "_rt_t");
            solve_poly_reset();
            let ok = solve_factor_prep(r_ast, "_rt_t");
            integ_clear_err();
            if (ok == 1) {
                let nf = solve_factor_count();
                let out = 0;
                let all_ok = 0;
                if (nf >= 1) { all_ok = 1; }
                let fi = 1;
                while (fi <= nf && all_ok == 1) {
                    let fnode = solve_factor(fi);
                    if (risch_op(1, fnode, "_rt_t", 0) == 0) {
                        all_ok = 0;
                    } else {
                        let fdeg = poly_deg();
                        if (fdeg == 1) {
                            let c0 = poly_coef(0);
                            let c1 = poly_coef(1);
                            if (nk(c0) == K_NUM && nk(c1) == K_NUM) {
                                let t0 = sl_qdiv(mkneg(c0), c1);
                                if (t0 == 0) { all_ok = 0; }
                                else {
                                    let g_id = risch_op(14, t0, 0, 0);
                                    if (g_id == 0) { all_ok = 0; }
                                    else {
                                        let g_ast = sl_irr_ast_from_upoly(g_id, v);
                                        let term = mkmul(t0, integ_func(K_LN, integ_abs(g_ast)));
                                        if (out == 0) { out = term; } else { out = integ_simp(mkadd(out, term)); }
                                    }
                                }
                            } else { all_ok = 0; }
                        } else {
                            if (fdeg == 2) {
                                let qc0 = poly_coef(0);
                                let qc1 = poly_coef(1);
                                let qc2 = poly_coef(2);
                                if (nk(qc0) == K_NUM && nk(qc1) == K_NUM && nk(qc2) == K_NUM) {
                                    if (sl_rn_gcd_quad_mod(qc2, qc1, qc0) == 0) { all_ok = 0; }
                                    else {
                                        let g0_ast = sl_irr_ast_from_upoly(risch_op(13, 5, 0, 0), v);
                                        let g1_ast = sl_irr_ast_from_upoly(risch_op(13, 6, 0, 0), v);
                                        let qterm = sl_rn_quad_log_term(g0_ast, g1_ast, qc2, qc1, qc0);
                                        if (qterm == 0) { integ_clear_err(); all_ok = 0; }
                                        else {
                                            if (out == 0) { out = qterm; } else { out = integ_simp(mkadd(out, qterm)); }
                                        }
                                    }
                                } else { all_ok = 0; }
                            } else { all_ok = 0; }
                        }
                    }
                    fi = fi + 1;
                }
                if (all_ok == 1 && out != 0) { return out; }
            }
        }
    }
    if (ds == 3) {
        risch_op(13, 0, 0, 0);
        return sl_rn_cubic_int(risch_op(13, 1, 0, 0), risch_op(13, 2, 0, 0), v);
    }
    return 0;
}

fn sl_rn_qmod_mul(a0, a1, b0, b1) {
    let p = risch_op(15, 11, 1, 0);
    let q = risch_op(15, 11, 2, 0);
    let p0 = sl_qmul(a0, b0);
    if (p0 == 0) { return 0; }
    let p2 = sl_qmul(a1, b1);
    if (p2 == 0) { return 0; }
    let m1 = sl_qmul(a0, b1);
    let m2 = sl_qmul(a1, b0);
    if (m1 == 0 || m2 == 0) { return 0; }
    let p1 = sl_qadd(m1, m2);
    if (p1 == 0) { return 0; }
    let tq = sl_qmul(p2, q);
    let tp = sl_qmul(p2, p);
    if (tq == 0 || tp == 0) { return 0; }
    let r0 = sl_qsub(p0, tq);
    let r1 = sl_qsub(p1, tp);
    if (r0 == 0 || r1 == 0) { return 0; }
    risch_op(15, 12, r0, r1);
    return 1;
}

fn sl_rn_qmod_inv(a0, a1) {
    let z0 = mknum(0, 1);
    if (nnum(a1) == 0) {
        let iv = sl_qdiv(mknum(1, 1), a0);
        if (iv == 0) { return 0; }
        risch_op(15, 12, iv, z0);
        return 1;
    }
    let p = risch_op(15, 11, 1, 0);
    let q = risch_op(15, 11, 2, 0);
    let ap = sl_qmul(a1, p);
    if (ap == 0) { return 0; }
    let num0 = sl_qsub(a0, ap);
    let num1 = sl_qsub(z0, a1);
    if (num0 == 0 || num1 == 0) { return 0; }
    let nm1 = sl_qmul(a0, num0);
    let a1sq = sl_qmul(a1, a1);
    if (nm1 == 0 || a1sq == 0) { return 0; }
    let nm2 = sl_qmul(a1sq, q);
    if (nm2 == 0) { return 0; }
    let norm = sl_qadd(nm1, nm2);
    if (norm == 0 || nnum(norm) == 0) { return 0; }
    let r0 = sl_qdiv(num0, norm);
    let r1 = sl_qdiv(num1, norm);
    if (r0 == 0 || r1 == 0) { return 0; }
    risch_op(15, 12, r0, r1);
    return 1;
}

fn sl_rn_qmod_deg(which) {
    let i = risch_op(15, 4, which, 0);
    let b0 = 1;
    let b1 = 2;
    if (which == 2) { b0 = 3; b1 = 4; }
    while (i >= 1) {
        let c0 = risch_op(15, 5, b0, i);
        let c1 = risch_op(15, 5, b1, i);
        if (nnum(c0) != 0 || nnum(c1) != 0) { return i - 1; }
        i = i - 1;
    }
    return -1;
}

fn sl_rn_gcd_quad_mod(a2, a1, a0) {
    risch_op(13, 0, 0, 0);
    let s_id = risch_op(13, 2, 0, 0);
    let h_id = risch_op(13, 1, 0, 0);
    let sp_id = risch_op(13, 3, 0, 0);
    let p = sl_qdiv(a1, a2);
    let q = sl_qdiv(a0, a2);
    if (p == 0 || q == 0) { return 0; }
    risch_op(15, 10, p, q);
    risch_op(15, 1, 0, 0);
    let z0 = mknum(0, 1);
    let ms = risch_op(10, s_id, -1, 0);
    let k = 0;
    while (k <= ms) {
        risch_op(15, 2, risch_op(10, s_id, k, 0), z0);
        k = k + 1;
    }
    let dh = risch_op(10, h_id, -1, 0);
    let ds = risch_op(10, sp_id, -1, 0);
    let mb = dh;
    if (ds > mb) { mb = ds; }
    k = 0;
    while (k <= mb) {
        let b0 = z0;
        if (k <= dh) { b0 = risch_op(10, h_id, k, 0); }
        let b1 = z0;
        if (k <= ds) {
            b1 = sl_qsub(z0, risch_op(10, sp_id, k, 0));
            if (b1 == 0) { return 0; }
        }
        risch_op(15, 3, b0, b1);
        k = k + 1;
    }
    let ok = 1;
    let steps = 0;
    while (sl_rn_qmod_deg(2) >= 0 && ok == 1 && steps <= 40) {
        let da = sl_rn_qmod_deg(1);
        let db = sl_rn_qmod_deg(2);
        if (da >= db && db >= 0) {
            if (sl_rn_qmod_inv(risch_op(15, 5, 3, db + 1), risch_op(15, 5, 4, db + 1)) == 0) {
                ok = 0;
            } else {
                let inv0 = risch_op(15, 13, 1, 0);
                let inv1 = risch_op(15, 13, 2, 0);
                let inner = 0;
                while (da >= db && ok == 1 && inner <= 30) {
                    if (sl_rn_qmod_mul(risch_op(15, 5, 1, da + 1), risch_op(15, 5, 2, da + 1), inv0, inv1) == 0) {
                        ok = 0;
                    } else {
                        let q0 = risch_op(15, 13, 1, 0);
                        let q1 = risch_op(15, 13, 2, 0);
                        let sh = da - db;
                        let j = 0;
                        while (j <= db && ok == 1) {
                            if (sl_rn_qmod_mul(q0, q1, risch_op(15, 5, 3, j + 1), risch_op(15, 5, 4, j + 1)) == 0) {
                                ok = 0;
                            } else {
                                let idx = j + sh + 1;
                                let n0 = sl_qsub(risch_op(15, 5, 1, idx), risch_op(15, 13, 1, 0));
                                let n1 = sl_qsub(risch_op(15, 5, 2, idx), risch_op(15, 13, 2, 0));
                                if (n0 == 0 || n1 == 0) { ok = 0; }
                                else {
                                    risch_op(15, 6, idx, n0);
                                    risch_op(15, 7, idx, n1);
                                }
                            }
                            j = j + 1;
                        }
                        da = sl_rn_qmod_deg(1);
                        inner = inner + 1;
                    }
                }
                if (inner > 30) { ok = 0; }
            }
        }
        risch_op(15, 8, 0, 0);
        steps = steps + 1;
    }
    let d_res = sl_rn_qmod_deg(1);
    if (ok == 0 || d_res < 1) { return 0; }
    if (sl_rn_qmod_inv(risch_op(15, 5, 1, d_res + 1), risch_op(15, 5, 2, d_res + 1)) == 0) { return 0; }
    let iv0 = risch_op(15, 13, 1, 0);
    let iv1 = risch_op(15, 13, 2, 0);
    let g0 = risch_op(26, 2, d_res + 1, 0);
    let g1 = risch_op(26, 2, d_res + 1, 0);
    k = 0;
    while (k <= d_res) {
        if (sl_rn_qmod_mul(risch_op(15, 5, 1, k + 1), risch_op(15, 5, 2, k + 1), iv0, iv1) == 0) { return 0; }
        risch_op(28, 6, risch_op(15, 13, 1, 0), 0);
        risch_op(28, 7, g0, k);
        risch_op(28, 6, risch_op(15, 13, 2, 0), 0);
        risch_op(28, 7, g1, k);
        k = k + 1;
    }
    risch_op(26, 4, g0, 0);
    risch_op(26, 4, g1, 0);
    risch_op(15, 9, g0, g1);
    return 1;
}

fn sl_rn_up_xgcd(a, b) {
    let r0 = risch_op(26, 1, a, 0);
    let r1 = risch_op(26, 1, b, 0);
    let u0 = risch_op(27, 12, 0, 0);
    let u1 = risch_op(26, 2, 1, 0);
    let v0 = risch_op(26, 2, 1, 0);
    let v1 = risch_op(27, 12, 0, 0);
    let steps = 0;
    while (risch_op(10, r1, -2, 0) == 0 && risch_op(26, 19, 0, 0) == 1 && steps <= 60) {
        let q = risch_op(26, 12, r0, r1);
        let rem = risch_op(26, 13, 0, 0);
        if (q == 0 || risch_op(26, 19, 0, 0) == 0) {
            risch_op(31, 7, 0, 0);
            return 0;
        }
        let u2 = risch_op(26, 8, u0, risch_op(26, 6, q, u1));
        let v2 = risch_op(26, 8, v0, risch_op(26, 6, q, v1));
        r0 = r1;
        r1 = rem;
        u0 = u1;
        u1 = u2;
        v0 = v1;
        v1 = v2;
        steps = steps + 1;
    }
    if (risch_op(10, r0, -2, 0) == 1 || risch_op(26, 19, 0, 0) == 0 || steps > 60) {
        risch_op(31, 7, 0, 0);
        return 0;
    }
    let d = risch_op(10, r0, -1, 0);
    let lnode = risch_op(10, r0, d, 0);
    let inv_r = risch_op(26, 17, r0, lnode);
    let inv_u = risch_op(26, 17, u0, lnode);
    if (inv_r == 0 || inv_u == 0) {
        risch_op(31, 7, 0, 0);
        return 0;
    }
    risch_op(31, 7, inv_r, inv_u);
    return 1;
}

fn sl_rn_yun_factor(q_id) {
    risch_op(27, 1, 0, 0);
    let f = risch_op(26, 11, risch_op(26, 1, q_id, 0), 0);
    if (f == 0 || risch_op(10, f, -1, 0) < 1) { return 0; }
    let fp = risch_op(26, 5, f, 0);
    let g = risch_op(26, 9, f, fp);
    if (g == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
    if (risch_op(10, g, -1, 0) == 0) {
        risch_op(27, 2, f, 1);
        return 1;
    }
    let w = risch_op(26, 10, f, g);
    let y = risch_op(26, 10, fp, g);
    if (w == 0 || y == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
    let k = 1;
    let done = 0;
    while (done == 0 && k <= 24 && risch_op(26, 19, 0, 0) == 1) {
        let wp = risch_op(26, 5, w, 0);
        let z = risch_op(26, 8, y, wp);
        if (risch_op(10, z, -2, 0) == 1) {
            let wm = risch_op(26, 11, w, 0);
            if (wm != 0 && risch_op(10, wm, -1, 0) >= 1) {
                risch_op(27, 2, wm, k);
            }
            done = 1;
        } else {
            let a = risch_op(26, 9, w, z);
            if (a == 0) { return 0; }
            if (risch_op(10, a, -1, 0) >= 1) {
                let am = risch_op(26, 11, a, 0);
                if (am != 0) { risch_op(27, 2, am, k); }
            }
            w = risch_op(26, 10, w, a);
            y = risch_op(26, 10, z, a);
            if (w == 0 || y == 0) { return 0; }
            k = k + 1;
        }
    }
    if (risch_op(26, 19, 0, 0) == 0 || risch_op(27, 3, 0, 0) == 0) { return 0; }
    return 1;
}

fn sl_rn_prod_except(skip) {
    let res = risch_op(27, 12, 0, 0);
    let nf = risch_op(27, 3, 0, 0);
    let j = 1;
    while (j <= nf) {
        let mj = risch_op(27, 5, j, 0);
        if (j != skip && mj > 0) {
            let p = risch_op(26, 14, risch_op(27, 4, j, 0), mj);
            if (p == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
            res = risch_op(26, 6, res, p);
            if (res == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
        }
        j = j + 1;
    }
    return res;
}

fn sl_rn_syl_val(s_id, h_id, sp_id, t_node) {
    let m = risch_op(10, s_id, -1, 0);
    let ds = risch_op(10, sp_id, -1, 0);
    let dh = risch_op(10, h_id, -1, 0);
    let n = ds;
    if (dh > n) { n = dh; }
    if (m < 1 || n < 0) { return 0; }
    let dim = m + n;
    risch_op(28, 1, dim, dim);
    let r = 0;
    while (r < n) {
        let k = 0;
        while (k <= m) {
            let col = (n - 1 - r) + (m - k);
            let idx = r * dim + col + 1;
            risch_op(28, 2, idx, risch_op(10, s_id, k, 0));
            k = k + 1;
        }
        r = r + 1;
    }
    r = 0;
    while (r < m) {
        let k = 0;
        while (k <= n) {
            let hn = mknum(0, 1);
            if (k <= dh) { hn = risch_op(10, h_id, k, 0); }
            let sn = mknum(0, 1);
            if (k <= ds) { sn = risch_op(10, sp_id, k, 0); }
            let prod = sl_qmul(sn, t_node);
            if (prod == 0) { return 0; }
            let gval = sl_qsub(hn, prod);
            if (gval == 0) { return 0; }
            let col = (m - 1 - r) + (n - k);
            let idx = (n + r) * dim + col + 1;
            risch_op(28, 2, idx, gval);
            k = k + 1;
        }
        r = r + 1;
    }
    return risch_op(28, 4, dim, dim);
}

fn sl_rn_up_eval(pid, x_node) {
    let val = mknum(0, 1);
    let i = risch_op(10, pid, -1, 0);
    while (i >= 0) {
        let p = sl_qmul(val, x_node);
        if (p == 0) { return 0; }
        val = sl_qadd(p, risch_op(10, pid, i, 0));
        if (val == 0) { return 0; }
        i = i - 1;
    }
    return val;
}

fn sl_rn_resultant_t() {
    risch_op(13, 0, 0, 0);
    let s_id = risch_op(13, 2, 0, 0);
    let h_id = risch_op(13, 1, 0, 0);
    let sp_id = risch_op(13, 3, 0, 0);
    let m = risch_op(10, s_id, -1, 0);
    if (m < 1 || m > 6) { return 0; }
    let npts = m + 1;
    let poly = risch_op(26, 2, npts, 0);
    let basis_id = risch_op(27, 12, 0, 0);
    let k = 0;
    while (k < npts) {
        let knode = mknum(k, 1);
        let ynode = sl_rn_syl_val(s_id, h_id, sp_id, knode);
        if (ynode == 0) { return 0; }
        let val = sl_rn_up_eval(poly, knode);
        if (val == 0) { return 0; }
        let bval = sl_rn_up_eval(basis_id, knode);
        if (bval == 0) { return 0; }
        let diff = sl_qsub(ynode, val);
        if (diff == 0) { return 0; }
        let cn = sl_qdiv(diff, bval);
        if (cn == 0) { return 0; }
        if (nnum(cn) != 0) {
            let db = risch_op(10, basis_id, -1, 0);
            let i = 0;
            while (i <= db) {
                let term = sl_qmul(cn, risch_op(10, basis_id, i, 0));
                if (term == 0) { return 0; }
                let nv = sl_qadd(risch_op(10, poly, i, 0), term);
                if (nv == 0) { return 0; }
                risch_op(28, 6, nv, 0);
                risch_op(28, 7, poly, i);
                i = i + 1;
            }
        }
        if (k + 1 < npts) {
            let lin = risch_op(27, 11, 0 - k, 0);
            basis_id = risch_op(26, 6, basis_id, lin);
            if (basis_id == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
        }
        k = k + 1;
    }
    risch_op(26, 4, poly, 0);
    if (risch_op(10, poly, -2, 0) == 1) { return 0; }
    let dp = risch_op(26, 5, poly, 0);
    let g = risch_op(26, 9, poly, dp);
    if (g == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
    let r_sf = risch_op(26, 10, poly, g);
    if (r_sf == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
    return risch_op(26, 11, r_sf, 0);
}

fn sl_rn_hermite_reduce(e, v) {
    risch_op(27, 9, 0, 0);
    if (sl_irf_collect(e) == 0) { return 0; }
    let num0 = risch_op(33, 15, 1, 0);
    let den0 = risch_op(33, 15, 2, 0);
    if (risch_op(5, num0, v, 1) == 0) { return 0; }
    if (risch_op(5, den0, v, 2) == 0) { return 0; }
    let pdeg = risch_op(6, 1, -1, 0);
    let qdeg = risch_op(6, 2, -1, 0);
    if (qdeg < 1 || qdeg > 16 || pdeg > 24) { return 0; }
    let k = 0;
    while (k <= pdeg) {
        if (nk(risch_op(6, 1, k, 0)) != K_NUM) { return 0; }
        k = k + 1;
    }
    k = 0;
    while (k <= qdeg) {
        if (nk(risch_op(6, 2, k, 0)) != K_NUM) { return 0; }
        k = k + 1;
    }
    let lq = risch_op(6, 2, qdeg, 0);
    if (nnum(lq) == 0) { return 0; }
    risch_op(26, 20, 0, 0);
    let p_id = risch_op(27, 7, 0, 0);
    if (p_id == 0) { return 0; }
    let q_mon = risch_op(27, 8, 0, 0);
    if (q_mon == 0) { return 0; }
    let out = 0;
    let h_id = p_id;
    if (risch_op(10, p_id, -1, 0) >= risch_op(10, q_mon, -1, 0)) {
        let quot = risch_op(26, 12, p_id, q_mon);
        h_id = risch_op(26, 13, 0, 0);
        if (quot == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
        out = sl_irr_int_poly(quot, v);
    }
    if (risch_op(10, h_id, -2, 0) == 1) {
        if (out == 0) { out = mknum(0, 1); }
        risch_op(27, 9, out, 0);
        return 1;
    }
    if (sl_rn_yun_factor(q_mon) == 0) { return 0; }
    let rat_part = 0;
    let nf = risch_op(27, 3, 0, 0);
    let fi = 1;
    while (fi <= nf) {
        let D = risch_op(27, 4, fi, 0);
        let mk = risch_op(27, 5, fi, 0);
        while (mk > 1) {
            let B = sl_rn_prod_except(fi);
            if (B == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
            let Dp = risch_op(26, 5, D, 0);
            let dpb = risch_op(26, 6, Dp, B);
            if (dpb == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
            let coef = risch_op(26, 15, dpb, 1 - mk);
            if (sl_rn_up_xgcd(coef, D) == 0) { return 0; }
            let xg = risch_op(31, 8, 0, 0);
            let xu = risch_op(31, 9, 0, 0);
            if (xg == 0 || risch_op(10, xg, -1, 0) != 0) { return 0; }
            let uh = risch_op(26, 6, xu, h_id);
            if (uh == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
            let _qu = risch_op(26, 12, uh, D);
            let C = risch_op(26, 13, 0, 0);
            if (risch_op(10, C, -2, 0) == 0) {
                let c_ast = sl_irr_ast_from_upoly(C, v);
                let d_ast = sl_irr_ast_from_upoly(D, v);
                let term = risch_op(24, 3, c_ast, risch_op(24, 1, d_ast, 1 - mk));
                if (rat_part == 0) { rat_part = term; }
                else { rat_part = risch_op(24, 4, rat_part, term); }
                let cdp = risch_op(26, 6, C, Dp);
                let cdpb0 = risch_op(26, 6, cdp, B);
                let cdpb = risch_op(26, 15, cdpb0, mk - 1);
                let hsum = risch_op(26, 7, h_id, cdpb);
                let qh = risch_op(26, 10, hsum, D);
                if (qh == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
                let cp = risch_op(26, 5, C, 0);
                let bcp = risch_op(26, 6, B, cp);
                h_id = risch_op(26, 8, qh, bcp);
            } else {
                h_id = risch_op(26, 10, h_id, D);
                if (h_id == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
            }
            mk = mk - 1;
            risch_op(27, 6, fi, mk);
        }
        fi = fi + 1;
    }
    if (rat_part != 0) {
        if (out == 0) { out = rat_part; }
        else { out = risch_op(24, 4, out, rat_part); }
    }
    let S = sl_rn_prod_except(0);
    if (S == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
    if (risch_op(10, h_id, -2, 0) == 0) {
        if (risch_op(10, h_id, -1, 0) >= risch_op(10, S, -1, 0)) {
            let qrem = risch_op(26, 12, h_id, S);
            h_id = risch_op(26, 13, 0, 0);
            if (qrem != 0 && risch_op(10, qrem, -2, 0) == 0) {
                let qp = sl_irr_int_poly(qrem, v);
                if (out == 0) { out = qp; } else { out = risch_op(24, 4, out, qp); }
            }
        }
        if (risch_op(10, h_id, -2, 0) == 0) {
            risch_op(27, 9, out, 0);
            risch_op(12, h_id, S, 0);
            risch_op(27, 10, h_id, S);
            return 2;
        }
    }
    if (out == 0) { out = mknum(0, 1); }
    risch_op(27, 9, out, 0);
    return 1;
}

fn sl_risch_rational(e, v) {
    let st = sl_rn_hermite_reduce(e, v);
    if (st == 0) { return 0; }
    let out = risch_op(13, 7, 0, 0);
    if (st == 1) { return out; }
    risch_op(13, 0, 0, 0);
    let log_part = sl_rn_rothstein_trager(risch_op(13, 1, 0, 0), risch_op(13, 2, 0, 0), v);
    if (log_part == 0) {
        integ_clear_err();
        return 0;
    }
    if (out == 0) { return log_part; }
    return mkadd(out, log_part);
}

fn sl_rn_poly_to_ast(v, L) {
    let out = 0;
    let nmk = risch_op(19, 3, 0, 0);
    let j = 1;
    while (j <= nmk) {
        let sol = risch_op(19, 5, j, 0);
        if (sol != 0) {
            let term = sol;
            let mk = risch_op(19, 4, j, 0);
            let k = 0;
            while (k <= L) {
                let ek = risch_op(19, 6, mk, k);
                if (ek > 0) {
                    let base = 0;
                    if (k == 0) { base = mkvar(v); } else { base = risch_op(19, 2, k, 0); }
                    let pw = base;
                    if (ek > 1) { pw = mkpow(base, ek); }
                    term = mkmul(term, pw);
                }
                k = k + 1;
            }
            if (out == 0) { out = term; } else { out = mkadd(out, term); }
        }
        j = j + 1;
    }
    if (out == 0) { return mknum(0, 1); }
    return out;
}

fn sl_rn_mono_ast(mk, v, L) {
    let out = 0;
    let k = 0;
    while (k <= L) {
        let ek = risch_op(19, 6, mk, k);
        if (ek > 0) {
            let base = 0;
            if (k == 0) { base = mkvar(v); } else { base = risch_op(19, 2, k, 0); }
            let pw = base;
            if (ek > 1) { pw = mkpow(base, ek); }
            if (out == 0) { out = pw; } else { out = mkmul(out, pw); }
        }
        k = k + 1;
    }
    if (out == 0) { return mknum(1, 1); }
    return out;
}

fn sl_rnt_has_rel_sincos(n, u_arg, v) {
    if (n == 0 || risch_op(7, n, v, 0) == 0) { return 0; }
    let k = nk(n);
    if (k == K_SIN || k == K_COS || k == K_TAN) {
        let w = na(n);
        if (k == K_SIN || k == K_COS) {
            if (same(w, u_arg) == 1) { return 1; }
            let d1 = integ_simp(mkadd(w, mkneg(u_arg)));
            if (d1 != 0 && iszero(d1) == 1) { return 1; }
            let d2 = integ_simp(mkadd(w, mkneg(mkmul(mknum(2, 1), u_arg))));
            if (d2 != 0 && iszero(d2) == 1) { return 1; }
            let d3 = integ_simp(mkadd(mkmul(mknum(2, 1), w), mkneg(u_arg)));
            if (d3 != 0 && iszero(d3) == 1) { return 1; }
        } else {
            let dt2 = integ_simp(mkadd(w, mkneg(mkmul(mknum(2, 1), u_arg))));
            if (dt2 != 0 && iszero(dt2) == 1) { return 1; }
            let dt3 = integ_simp(mkadd(mkmul(mknum(2, 1), w), mkneg(u_arg)));
            if (dt3 != 0 && iszero(dt3) == 1) { return 1; }
        }
        return sl_rnt_has_rel_sincos(w, u_arg, v);
    }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_PSI) {
        if (sl_rnt_has_rel_sincos(na(n), u_arg, v) == 1) { return 1; }
        return sl_rnt_has_rel_sincos(nb(n), u_arg, v);
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_UNKNOWN) {
        return sl_rnt_has_rel_sincos(na(n), u_arg, v);
    }
    return 0;
}

fn sl_rnt_collect_walk(n, v, root) {
    if (risch_op(7, n, v, 0) == 0) {
        if (nk(n) == K_NUM) { return 1; }
        return 0;
    }
    let k = nk(n);
    if (k == K_VAR) { return 1; }
    if (k == K_ADD || k == K_MUL) {
        if (sl_rnt_collect_walk(na(n), v, root) == 0) { return 0; }
        return sl_rnt_collect_walk(nb(n), v, root);
    }
    if (k == K_POW && nden(n) == 1) {
        return sl_rnt_collect_walk(na(n), v, root);
    }
    if (k == K_EXP) {
        if (sl_rnt_collect_walk(na(n), v, root) == 0) { return 0; }
        return risch_op(29, 3, 1, n);
    }
    if (k == K_POWE && risch_op(29, 2, na(n), 0) == 1) {
        if (sl_rnt_collect_walk(nb(n), v, root) == 0) { return 0; }
        return risch_op(29, 3, 1, n);
    }
    if (k == K_LN) {
        if (sl_rnt_collect_walk(na(n), v, root) == 0) { return 0; }
        return risch_op(29, 3, 2, n);
    }
    if (k == K_SIN || k == K_COS || k == K_TAN) {
        if (sl_rnt_collect_walk(na(n), v, root) == 0) { return 0; }
        if (k == K_TAN && sl_rnt_has_rel_sincos(root, na(n), v) == 0) {
            return risch_op(29, 3, 3, n);
        }
        let ht = sl_rnt_trig_kernel(n);
        if (ht == 0) { return 0; }
        return risch_op(29, 3, 3, ht);
    }
    return 0;
}

fn sl_rnt_collect(e, v) {
    risch_op(29, 1, 0, 0);
    if (sl_rnt_collect_walk(e, v, e) == 0) { return 0; }
    return risch_op(29, 4, 0, 0);
}

# Canonical trigonometric kernel: sin(u), cos(u) and tan(u) all become
# rational functions of the single half-angle generator t = tan(u/2).
# Keeping one representation avoids adding algebraically dependent kernels
# such as tan(u) and tan(u/2) for the same input.
fn sl_rnt_trig_kernel(n) {
    let k = nk(n);
    if (k != K_SIN && k != K_COS && k != K_TAN) { return 0; }
    let h = mkmul(mknum(1, 2), na(n));
    if (h == 0) { return 0; }
    return integ_func(K_TAN, h);
}

fn sl_rnt_ast_to_rat(n, v) {
    let kid = risch_op(29, 5, n, 0);
    if (kid > 0) {
        risch_op(31, 1, risch_op(29, 7, kid, 0), risch_op(29, 8, 1, 1));
        return 1;
    }
    let k = nk(n);
    if (k == K_NUM) {
        risch_op(31, 1, risch_op(29, 8, nnum(n), nden(n)), risch_op(29, 8, 1, 1));
        return 1;
    }
    if (k == K_VAR && risch_op(22, ntxt(n), v, 0) == 1) {
        risch_op(31, 1, risch_op(29, 7, 0, 0), risch_op(29, 8, 1, 1));
        return 1;
    }
    if (k == K_ADD || k == K_MUL) {
        if (sl_rnt_ast_to_rat(na(n), v) == 0) { return 0; }
        let an = risch_op(31, 2, 0, 0);
        let ad = risch_op(31, 3, 0, 0);
        if (sl_rnt_ast_to_rat(nb(n), v) == 0) { return 0; }
        let bn = risch_op(31, 2, 0, 0);
        let bd = risch_op(31, 3, 0, 0);
        let rn = 0;
        let rd = 0;
        if (k == K_ADD) {
            rn = risch_op(29, 11, risch_op(29, 10, an, bd), risch_op(29, 10, bn, ad));
            rd = risch_op(29, 10, ad, bd);
        } else {
            rn = risch_op(29, 10, an, bn);
            rd = risch_op(29, 10, ad, bd);
        }
        if (rn == 0 || rd == 0 || risch_op(29, 15, rd, 0) == 1 || risch_op(26, 19, 0, 0) == 0) { return 0; }
        risch_op(31, 1, rn, rd);
        return 1;
    }
    if (k == K_POW && nden(n) == 1) {
        if (sl_rnt_ast_to_rat(na(n), v) == 0) { return 0; }
        let an = risch_op(31, 2, 0, 0);
        let ad = risch_op(31, 3, 0, 0);
        let ex = nnum(n);
        let rn = 0;
        let rd = 0;
        if (ex >= 0) {
            rn = risch_op(29, 13, an, ex);
            rd = risch_op(29, 13, ad, ex);
        } else {
            rn = risch_op(29, 13, ad, 0 - ex);
            rd = risch_op(29, 13, an, 0 - ex);
        }
        if (rn == 0 || rd == 0 || risch_op(29, 15, rd, 0) == 1 || risch_op(26, 19, 0, 0) == 0) { return 0; }
        risch_op(31, 1, rn, rd);
        return 1;
    }
    if (k == K_SIN || k == K_COS || k == K_TAN) {
        let ht = sl_rnt_trig_kernel(n);
        if (ht == 0) { return 0; }
        let kid = risch_op(29, 5, ht, 0);
        if (kid <= 0) { return 0; }
        let tv = risch_op(29, 7, kid, 0);
        let t2 = risch_op(29, 10, tv, tv);
        let one = risch_op(29, 8, 1, 1);
        let den = 0;
        let num = 0;
        if (k == K_SIN) {
            # sin(u) = 2*t / (1 + t^2)
            num = risch_op(29, 10, risch_op(29, 8, 2, 1), tv);
            den = risch_op(29, 11, one, t2);
        } else {
            if (k == K_COS) {
                # cos(u) = (1 - t^2) / (1 + t^2)
                num = risch_op(29, 12, one, t2);
                den = risch_op(29, 11, one, t2);
            } else {
                # tan(u) = 2*t / (1 - t^2)
                num = risch_op(29, 10, risch_op(29, 8, 2, 1), tv);
                den = risch_op(29, 12, one, t2);
            }
        }
        if (num == 0 || den == 0 || risch_op(29, 15, den, 0) == 1) { return 0; }
        risch_op(31, 1, num, den);
        return 1;
    }
    return 0;
}

fn sl_rnt_diff_poly(p, max_k) {
    if (risch_op(29, 15, p, 0) == 1) {
        risch_op(31, 4, risch_op(29, 9, 0, 0), risch_op(29, 8, 1, 1));
        return 1;
    }
    let acc_n = risch_op(29, 9, 0, 0);
    let acc_d = risch_op(29, 8, 1, 1);
    let k = 0;
    while (k <= max_k) {
        let dp = risch_op(29, 14, p, k);
        if (risch_op(29, 15, dp, 0) == 0) {
            let dtn = risch_op(30, 12, k, 0);
            let dtd = risch_op(30, 13, k, 0);
            let t_n = risch_op(29, 10, dp, dtn);
            let lhs = risch_op(29, 10, acc_n, dtd);
            let rhs = risch_op(29, 10, t_n, acc_d);
            acc_n = risch_op(29, 11, lhs, rhs);
            acc_d = risch_op(29, 10, acc_d, dtd);
            if (acc_n == 0 || acc_d == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
        }
        k = k + 1;
    }
    risch_op(31, 4, acc_n, acc_d);
    return 1;
}

fn sl_rn_cancel_monos(n_p, d_p, L) {
    # Fast path: a monomial denominator can only contribute a monomial
    # content.  Keep the old cheap cancellation for the common case.
    if (risch_op(30, 4, d_p, 0) == 1) {
        let out_n = n_p;
        let out_d = d_p;
        let k = 0;
        let gcd_m = 0;
        let mult_p = 1;
        while (k <= L) {
            let mn = risch_op(30, 2, out_n, k);
            let md = risch_op(30, 2, out_d, k);
            let g = mn;
            if (md < g) { g = md; }
            gcd_m = gcd_m + g * mult_p;
            mult_p = mult_p * 256;
            k = k + 1;
        }
        if (gcd_m > 0) {
            out_n = risch_op(30, 3, out_n, gcd_m);
            out_d = risch_op(30, 3, out_d, gcd_m);
        }
        risch_op(31, 4, out_n, out_d);
        return 1;
    }
    # Full content-free cancellation over the tower polynomial ring.  The
    # old logic only removed monomial factors; that was the reason a
    # rational antiderivative with a non-monomial tower denominator could
    # never be represented.
    if (risch_op(34, 1, n_p, d_p) == 1) {
        risch_op(31, 4, risch_op(34, 2, 0, 0), risch_op(34, 3, 0, 0));
        return 1;
    }
    # Fallback: leave the polynomial content in place.  Correctness does not
    # depend on this cancellation; it only keeps later systems smaller.
    let out_n = n_p;
    let out_d = d_p;
    let k = 0;
    let gcd_m = 0;
    let mult_p = 1;
    while (k <= L) {
        let mn = risch_op(30, 2, out_n, k);
        let md = risch_op(30, 2, out_d, k);
        let g = mn;
        if (md < g) { g = md; }
        gcd_m = gcd_m + g * mult_p;
        mult_p = mult_p * 256;
        k = k + 1;
    }
    if (gcd_m > 0) {
        out_n = risch_op(30, 3, out_n, gcd_m);
        out_d = risch_op(30, 3, out_d, gcd_m);
    }
    risch_op(31, 4, out_n, out_d);
    risch_op(26, 20, 0, 0);
    return 1;
}

fn sl_rnt_build_dt(v, L) {
    risch_op(30, 10, 0, 0);
    let k = 1;
    while (k <= L) {
        if (sl_rnt_ast_to_rat(risch_op(29, 6, k, 0), v) == 0) { return 0; }
        let un = risch_op(31, 2, 0, 0);
        let ud = risch_op(31, 3, 0, 0);
        if (sl_rnt_diff_poly(un, k - 1) == 0) { return 0; }
        let dun = risch_op(31, 5, 0, 0);
        let dud = risch_op(31, 6, 0, 0);
        if (risch_op(29, 16, ud, 0) == 0) {
            if (sl_rnt_diff_poly(ud, k - 1) == 0) { return 0; }
            let ddn = risch_op(31, 5, 0, 0);
            let ddd = risch_op(31, 6, 0, 0);
            let p1 = risch_op(29, 10, risch_op(29, 10, dun, ddd), ud);
            let p2 = risch_op(29, 10, risch_op(29, 10, ddn, dud), un);
            dun = risch_op(29, 12, p1, p2);
            dud = risch_op(29, 10, risch_op(29, 10, dud, ddd), risch_op(29, 10, ud, ud));
        }
        if (risch_op(26, 19, 0, 0) == 0 || risch_op(29, 15, dud, 0) == 1) { return 0; }
        let kt = risch_op(19, 1, k, 0);
        let tk = risch_op(29, 7, k, 0);
        let dtn = 0;
        let dtd = 0;
        if (kt == 1) {
            dtn = risch_op(29, 10, dun, tk);
            dtd = dud;
        } else {
            if (kt == 2) {
                dtn = risch_op(29, 10, dun, ud);
                dtd = risch_op(29, 10, dud, un);
            } else {
                let one = risch_op(29, 8, 1, 1);
                let t2 = risch_op(29, 10, tk, tk);
                dtn = risch_op(29, 10, dun, risch_op(29, 11, one, t2));
                dtd = dud;
            }
        }
        if (risch_op(26, 19, 0, 0) == 0 || risch_op(29, 15, dtd, 0) == 1) { return 0; }
        if (sl_rn_cancel_monos(dtn, dtd, L) == 0) { return 0; }
        risch_op(30, 11, risch_op(31, 5, 0, 0), risch_op(31, 6, 0, 0));
        k = k + 1;
    }
    return 1;
}

fn sl_rmp_diff_rat(num_p, den_p, L) {
    if (sl_rnt_diff_poly(num_p, L) == 0) { return 0; }
    let dnn = risch_op(31, 5, 0, 0);
    let dnd = risch_op(31, 6, 0, 0);
    if (risch_op(29, 16, den_p, 0) == 1) {
        risch_op(31, 4, dnn, dnd);
        return 1;
    }
    if (sl_rnt_diff_poly(den_p, L) == 0) { return 0; }
    let ddn = risch_op(31, 5, 0, 0);
    let ddd = risch_op(31, 6, 0, 0);
    let p1 = risch_op(29, 10, risch_op(29, 10, dnn, ddd), den_p);
    let p2 = risch_op(29, 10, risch_op(29, 10, ddn, dnd), num_p);
    let rn = risch_op(29, 12, p1, p2);
    let rd = risch_op(29, 10, risch_op(29, 10, dnd, ddd), risch_op(29, 10, den_p, den_p));
    if (risch_op(26, 19, 0, 0) == 0 || risch_op(29, 15, rd, 0) == 1) { return 0; }
    if (sl_rn_cancel_monos(rn, rd, L) == 0) { return 0; }
    return 1;
}

fn sl_rn_try_skeleton(f_num, f_den, dg, L) {
    let has_dt_t0 = 0;
    let k = 1;
    while (k <= L) {
        if (risch_op(30, 1, risch_op(30, 13, k, 0), 0) > 0) { has_dt_t0 = 1; }
        k = k + 1;
    }
    let lo0 = 0; let hi0 = 0;
    let lo1 = 0; let hi1 = 0;
    let lo2 = 0; let hi2 = 0;
    let lo3 = 0; let hi3 = 0;
    k = 0;
    while (k <= L) {
        let mdn = risch_op(30, 1, f_num, k);
        if (mdn < 0) { mdn = 0; }
        let mddg = risch_op(30, 1, dg, k);
        if (mddg < 0) { mddg = 0; }
        let mddf = risch_op(30, 1, f_den, k);
        if (mddf < 0) { mddf = 0; }
        let lk = 0;
        let hk = 0;
        if (k >= 1 && risch_op(19, 1, k, 0) == 1) {
            let mnn = risch_op(30, 2, f_num, k);
            let mnd = risch_op(30, 2, f_den, k);
            lk = mnn - mnd + mddg;
            hk = mdn - mnd + mddg;
            if (lk < 0) { lk = 0; }
            if (hk < lk) { hk = lk; }
        } else {
            hk = mdn + mddg - mddf;
            if (k == 0 && has_dt_t0 == 1) { hk = hk + 1; }
            if (k == 0 && mddf > 0) { hk = hk + 1; }
            if (k >= 1 && risch_op(19, 1, k, 0) == 3 && mdn > 0) { hk = mdn; }
            if (hk < 0) { hk = 0; }
            if (hk > 6) { hk = 6; }
        }
        if (k == 0) { lo0 = lk; hi0 = hk; }
        else {
            if (k == 1) { lo1 = lk; hi1 = hk; }
            else {
                if (k == 2) { lo2 = lk; hi2 = hk; }
                else { lo3 = lk; hi3 = hk; }
            }
        }
        k = k + 1;
    }
    let n_vars = (hi0 - lo0 + 1) * (hi1 - lo1 + 1) * (hi2 - lo2 + 1) * (hi3 - lo3 + 1);
    if (n_vars < 1 || n_vars > 36) { return 0; }
    risch_op(30, 14, 0, 0);
    let e0 = lo0;
    while (e0 <= hi0) {
        let e1 = lo1;
        while (e1 <= hi1) {
            let e2 = lo2;
            while (e2 <= hi2) {
                let e3 = lo3;
                while (e3 <= hi3) {
                    risch_op(30, 15, e0 + 256 * e1 + 65536 * e2 + 16777216 * e3, 0);
                    e3 = e3 + 1;
                }
                e2 = e2 + 1;
            }
            e1 = e1 + 1;
        }
        e0 = e0 + 1;
    }
    let j = 1;
    while (j <= n_vars) {
        let mj = risch_op(30, 7, risch_op(19, 4, j, 0), 0);
        if (sl_rmp_diff_rat(mj, dg, L) == 0) { return 0; }
        risch_op(30, 16, risch_op(31, 5, 0, 0), risch_op(31, 6, 0, 0));
        j = j + 1;
    }
    if (risch_op(30, 4, f_den, 0) != 1) { return 0; }
    let m_lcm = 0;
    let mult_p = 1;
    k = 0;
    while (k <= L) {
        let maxe = risch_op(30, 1, f_den, k);
        j = 1;
        while (j <= n_vars) {
            let cd = risch_op(30, 18, j, 0);
            if (risch_op(30, 4, cd, 0) != 1) { return 0; }
            let de = risch_op(19, 6, risch_op(30, 5, cd, 0), k);
            if (de > maxe) { maxe = de; }
            j = j + 1;
        }
        m_lcm = m_lcm + maxe * mult_p;
        mult_p = mult_p * 256;
        k = k + 1;
    }
    risch_op(30, 9, m_lcm, 0);
    let rhs_scaled = risch_op(30, 8, f_num, f_den);
    if (rhs_scaled == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
    let rlen = risch_op(30, 4, rhs_scaled, 0);
    let ri = 0;
    while (ri < rlen) {
        risch_op(30, 20, risch_op(30, 5, rhs_scaled, ri), 0);
        ri = ri + 1;
    }
    j = 1;
    while (j <= n_vars) {
        let scaled = risch_op(30, 8, risch_op(30, 17, j, 0), risch_op(30, 18, j, 0));
        if (scaled == 0 || risch_op(26, 19, 0, 0) == 0) { return 0; }
        risch_op(30, 19, j, scaled);
        let clen = risch_op(30, 4, scaled, 0);
        ri = 0;
        while (ri < clen) {
            risch_op(30, 20, risch_op(30, 5, scaled, ri), 0);
            ri = ri + 1;
        }
        j = j + 1;
    }
    let nrows = risch_op(30, 21, 0, 0);
    if (nrows < 1 || nrows > 140) { return 0; }
    risch_op(28, 1, nrows, n_vars);
    ri = 0;
    while (ri < rlen) {
        let row_id = risch_op(30, 20, risch_op(30, 5, rhs_scaled, ri), 0);
        risch_op(28, 3, row_id, risch_op(30, 6, rhs_scaled, ri));
        ri = ri + 1;
    }
    j = 1;
    while (j <= n_vars) {
        let sc = risch_op(30, 17, j, 0);
        let cl = risch_op(30, 4, sc, 0);
        ri = 0;
        while (ri < cl) {
            let row_id = risch_op(30, 20, risch_op(30, 5, sc, ri), 0);
            risch_op(28, 2, (row_id - 1) * n_vars + j, risch_op(30, 6, sc, ri));
            ri = ri + 1;
        }
        j = j + 1;
    }
    return risch_op(28, 5, nrows, n_vars);
}

fn sl_rn_rmp_to_ast(p, v, L) {
    let n = risch_op(30, 4, p, 0);
    let out = 0;
    let i = 0;
    while (i < n) {
        let mk = risch_op(30, 5, p, i);
        let term = risch_op(30, 6, p, i);
        let k = 0;
        while (k <= L) {
            let e = risch_op(19, 6, mk, k);
            if (e > 0) {
                let base = mkvar(v);
                if (k >= 1) { base = risch_op(19, 2, k, 0); }
                let pw = base;
                if (e > 1) { pw = mkpow(base, e); }
                term = mkmul(term, pw);
            }
            k = k + 1;
        }
        if (out == 0) { out = term; } else { out = mkadd(out, term); }
        i = i + 1;
    }
    if (out == 0) { return mknum(0, 1); }
    return out;
}

fn sl_rn_poly_lcm(a, b) {
    if (risch_op(29, 15, a, 0) == 1) { return b; }
    if (risch_op(29, 15, b, 0) == 1) { return a; }
    let g = risch_op(34, 4, a, b);
    if (g == 0) { return 0; }
    let q = risch_op(34, 5, b, g);
    if (q == 0) { return 0; }
    return risch_op(29, 10, a, q);
}

# Generic rational-antiderivative ansatz:
#   integrate f = N/D, solve for the numerator P of g = P/D.
# The equation is  P'*D - P*D' = N*D  and is linear in the coefficients
# of P.  All rational coefficient columns are put over one common
# polynomial denominator before coefficient matching.  No monomial
# denominator assumption is made here.
fn sl_rn_try_rational(f_num, f_den, v, L) {
    if (risch_op(29, 15, f_den, 0) == 1) { return 0; }
    let hn0 = risch_op(30, 1, f_num, 0);
    let hd0 = risch_op(30, 1, f_den, 0);
    let hn1 = risch_op(30, 1, f_num, 1);
    let hd1 = risch_op(30, 1, f_den, 1);
    let hn2 = risch_op(30, 1, f_num, 2);
    let hd2 = risch_op(30, 1, f_den, 2);
    let hn3 = risch_op(30, 1, f_num, 3);
    let hd3 = risch_op(30, 1, f_den, 3);
    if (hn0 < 0) { hn0 = 0; }
    if (hd0 < 0) { hd0 = 0; }
    if (hn1 < 0) { hn1 = 0; }
    if (hd1 < 0) { hd1 = 0; }
    if (hn2 < 0) { hn2 = 0; }
    if (hd2 < 0) { hd2 = 0; }
    if (hn3 < 0) { hn3 = 0; }
    if (hd3 < 0) { hd3 = 0; }
    let hi0 = 0; let hi1 = 0; let hi2 = 0; let hi3 = 0;
    # x is always present as a hidden factor: differentiating ln(x) or
    # tan(u) can introduce it even when the reduced numerator and
    # denominator have x-degree zero.  Always keep a small x bound.
    hi0 = hn0;
    if (hd0 > hi0) { hi0 = hd0; }
    hi0 = hi0 + 2;
    if (L >= 1 && (hn1 > 0 || hd1 > 0)) {
        hi1 = hn1;
        if (hd1 > hi1) { hi1 = hd1; }
        hi1 = hi1 + 2;
    }
    if (L >= 2 && (hn2 > 0 || hd2 > 0)) {
        hi2 = hn2;
        if (hd2 > hi2) { hi2 = hd2; }
        hi2 = hi2 + 2;
    }
    if (L >= 3 && (hn3 > 0 || hd3 > 0)) {
        hi3 = hn3;
        if (hd3 > hi3) { hi3 = hd3; }
        hi3 = hi3 + 2;
    }
    if (hi0 > 8) { hi0 = 8; }
    if (hi1 > 8) { hi1 = 8; }
    if (hi2 > 8) { hi2 = 8; }
    if (hi3 > 8) { hi3 = 8; }
    let n_vars = (hi0 + 1) * (hi1 + 1) * (hi2 + 1) * (hi3 + 1);
    if (n_vars < 1 || n_vars > 64) { return 0; }
    risch_op(30, 14, 0, 0);
    let e0 = 0;
    while (e0 <= hi0) {
        let e1 = 0;
        while (e1 <= hi1) {
            let e2 = 0;
            while (e2 <= hi2) {
                let e3 = 0;
                while (e3 <= hi3) {
                    risch_op(30, 15, e0 + 256 * e1 + 65536 * e2 + 16777216 * e3, 0);
                    e3 = e3 + 1;
                }
                e2 = e2 + 1;
            }
            e1 = e1 + 1;
        }
        e0 = e0 + 1;
    }
    let j = 1;
    while (j <= n_vars) {
        let mj = risch_op(30, 7, risch_op(19, 4, j, 0), 0);
        if (sl_rmp_diff_rat(mj, f_den, L) == 0) { return 0; }
        risch_op(30, 16, risch_op(31, 5, 0, 0), risch_op(31, 6, 0, 0));
        j = j + 1;
    }
    let lden = f_den;
    j = 1;
    while (j <= n_vars) {
        lden = sl_rn_poly_lcm(lden, risch_op(30, 18, j, 0));
        if (lden == 0) { return 0; }
        j = j + 1;
    }
    j = 1;
    while (j <= n_vars) {
        let cn = risch_op(30, 17, j, 0);
        let cd = risch_op(30, 18, j, 0);
        let q = risch_op(34, 5, lden, cd);
        if (q == 0) { return 0; }
        let sc = risch_op(29, 10, cn, q);
        if (sc == 0) { return 0; }
        risch_op(30, 19, j, sc);
        j = j + 1;
    }
    let qr = risch_op(34, 5, lden, f_den);
    if (qr == 0) { return 0; }
    let rhs = risch_op(29, 10, f_num, qr);
    if (rhs == 0) { return 0; }
    j = 1;
    while (j <= n_vars) {
        let sc2 = risch_op(30, 17, j, 0);
        let len2 = risch_op(30, 4, sc2, 0);
        let i = 0;
        while (i < len2) {
            risch_op(30, 20, risch_op(30, 5, sc2, i), 0);
            i = i + 1;
        }
        j = j + 1;
    }
    let rlen = risch_op(30, 4, rhs, 0);
    let i2 = 0;
    while (i2 < rlen) {
        risch_op(30, 20, risch_op(30, 5, rhs, i2), 0);
        i2 = i2 + 1;
    }
    let nrows = risch_op(30, 21, 0, 0);
    if (nrows < 1 || nrows > 200) { return 0; }
    risch_op(28, 1, nrows, n_vars);
    j = 1;
    while (j <= n_vars) {
        let sc3 = risch_op(30, 17, j, 0);
        let len3 = risch_op(30, 4, sc3, 0);
        let i = 0;
        while (i < len3) {
            let row = risch_op(30, 20, risch_op(30, 5, sc3, i), 0);
            risch_op(28, 2, (row - 1) * n_vars + j, risch_op(30, 6, sc3, i));
            i = i + 1;
        }
        j = j + 1;
    }
    let i3 = 0;
    while (i3 < rlen) {
        let row2 = risch_op(30, 20, risch_op(30, 5, rhs, i3), 0);
        risch_op(28, 3, row2, risch_op(30, 6, rhs, i3));
        i3 = i3 + 1;
    }
    if (risch_op(28, 5, nrows, n_vars) == 0) { return 0; }
    let p_rmp = risch_op(19, 7, 0, 0);
    if (p_rmp == 0) { return 0; }
    let p_num = p_rmp;
    let p_den = f_den;
    if (risch_op(34, 1, p_rmp, f_den) == 1) {
        p_num = risch_op(34, 2, 0, 0);
        p_den = risch_op(34, 3, 0, 0);
    } else {
        risch_op(26, 20, 0, 0);
    }
    let na = sl_rn_rmp_to_ast(p_num, v, L);
    let da = sl_rn_rmp_to_ast(p_den, v, L);
    if (na == 0 || da == 0) { return 0; }
    return integ_simp(integ_div(na, da));
}

fn sl_risch_transcendental(e, v) {
    let L = sl_rnt_collect(e, v);
    if (L == 0) { return 0; }
    if (sl_rnt_ast_to_rat(e, v) == 0) { return 0; }
    if (sl_rn_cancel_monos(risch_op(31, 2, 0, 0), risch_op(31, 3, 0, 0), L) == 0) { return 0; }
    let f_num = risch_op(31, 5, 0, 0);
    let f_den = risch_op(31, 6, 0, 0);
    risch_op(30, 22, f_num, f_den);
    if (sl_rnt_build_dt(v, L) == 0) { return 0; }
    let one = risch_op(29, 8, 1, 1);
    if (sl_rn_try_skeleton(f_num, f_den, one, L) == 1) {
        return integ_simp(sl_rn_poly_to_ast(v, L));
    }
    let dk = -1;
    if (risch_op(30, 4, f_den, 0) == 1) { dk = risch_op(30, 5, f_den, 0); }
    if (dk >= 0) {
        let dg_e0 = risch_op(19, 6, dk, 0);
        if (dg_e0 > 1) { dg_e0 = dg_e0 - 1; }
        let dg_e1 = 0;
        let dg_e2 = 0;
        let dg_e3 = 0;
        if (L >= 1) {
            dg_e1 = risch_op(19, 6, dk, 1);
            if (risch_op(19, 1, 1, 0) != 1 && dg_e1 > 1) { dg_e1 = dg_e1 - 1; }
        }
        if (L >= 2) {
            dg_e2 = risch_op(19, 6, dk, 2);
            if (risch_op(19, 1, 2, 0) != 1 && dg_e2 > 1) { dg_e2 = dg_e2 - 1; }
        }
        if (L >= 3) {
            dg_e3 = risch_op(19, 6, dk, 3);
            if (risch_op(19, 1, 3, 0) != 1 && dg_e3 > 1) { dg_e3 = dg_e3 - 1; }
        }
        let dg_key = dg_e0 + 256 * dg_e1 + 65536 * dg_e2 + 16777216 * dg_e3;
        if (dg_key > 0) {
            let dg_p = risch_op(30, 7, dg_key, 0);
            if (sl_rn_try_skeleton(f_num, f_den, dg_p, L) == 1) {
                return integ_simp(integ_div(sl_rn_poly_to_ast(v, L), sl_rn_mono_ast(dg_key, v, L)));
            }
        }
        if (dg_e0 == 0) {
            let mdt0 = 0;
            let kk = 1;
            while (kk <= L) {
                let d0 = risch_op(30, 1, risch_op(30, 13, kk, 0), 0);
                if (d0 > mdt0) { mdt0 = d0; }
                kk = kk + 1;
            }
            if (mdt0 > 0) {
                let dg_key3 = mdt0 + 256 * dg_e1 + 65536 * dg_e2 + 16777216 * dg_e3;
                let dg_p3 = risch_op(30, 7, dg_key3, 0);
                if (sl_rn_try_skeleton(f_num, f_den, dg_p3, L) == 1) {
                    return integ_simp(integ_div(sl_rn_poly_to_ast(v, L), sl_rn_mono_ast(dg_key3, v, L)));
                }
            }
        }
    }
    if (risch_op(30, 4, f_den, 0) != 1) {
        let rnr = sl_rn_try_rational(f_num, f_den, v, L);
        if (rnr != 0) { return rnr; }
    }
    return 0;
}

fn sl_risch_integrate(e, v, mode) {
    integ_clear_err();
    risch_op(11, 0, 0, 0);
    let k = nk(e);
    if (mode == 1) {
        let L = sl_rnt_collect(e, v);
        if (L >= 1) {
            if (L >= 2 || k == K_MUL || k == K_POW) {
                if (k == K_MUL || k == K_POW || k == K_ADD) {
                    let rt = sl_risch_transcendental(e, v);
                    if (rt != 0) { return rt; }
                    integ_clear_err();
                }
            }
        } else {
            if (k == K_MUL) {
                let pa = na(e);
                let pb = nb(e);
                if ((nk(pa) == K_POW && nnum(pa) <= -2 && nk(na(pa)) == K_ADD) || (nk(pb) == K_POW && nnum(pb) <= -2 && nk(na(pb)) == K_ADD)) {
                    let irp0 = sl_rational_partial(e, v);
                    if (irp0 != 0) { return irp0; }
                    integ_clear_err();
                    let rr0 = sl_risch_rational(e, v);
                    if (rr0 != 0) { return rr0; }
                    integ_clear_err();
                }
            }
        }
        return 0;
    }
    if (mode == 3) {
        let rr3 = sl_risch_rational(e, v);
        if (rr3 != 0) { return rr3; }
        integ_clear_err();
        return 0;
    }
    let rt2 = sl_risch_transcendental(e, v);
    if (rt2 != 0) { return rt2; }
    integ_clear_err();
    let rr2 = sl_risch_rational(e, v);
    if (rr2 != 0) { return rr2; }
    integ_clear_err();
    return 0;
}

fn sl_lin_slope(u, v) {
    if (integ_lin_prep(u, v) == 1) {
        let a0 = integ_a();
        if (a0 != 0 && iszero(a0) == 0) { return a0; }
    }
    if (sl_sp_poly_deg(u, v) == 1) {
        let a1 = sl_sp_poly_coeff(u, v, 1);
        if (a1 != 0 && iszero(a1) == 0) { return a1; }
    }
    return 0;
}

fn i_pow(u, pn, pd, v) {
    let a = sl_lin_slope(u, v);
    if (a == 0) {
        return 0;
    }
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
    let a = sl_lin_slope(u, v);
    if (a == 0) {
        return 0;
    }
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
    let a = sl_lin_slope(u, v);
    if (a != 0) {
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
    let a = sl_lin_slope(u, v);
    if (a != 0) {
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
    let a = sl_lin_slope(u, v);
    if (a == 0) {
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
    if (hasx(e) == 0) {
        return 0;
    }
    let k = nk(e);
    if (k == K_SIN || k == K_COS || k == K_EXP || k == K_POWE) {
        return 1;
    }
    if (k == K_UNKNOWN && (ntxt(e) == "sinh" || ntxt(e) == "cosh")) {
        return 1;
    }
    if (k == K_POW && nden(e) == 1 && (nk(na(e)) == K_SIN || nk(na(e)) == K_COS)) {
        return 1;
    }
    if (k == K_POW && nden(e) == 1 && nnum(e) == -2 && nk(na(e)) == K_UNKNOWN && ntxt(na(e)) == "cosh") {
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
    let a = sl_lin_slope(u, v);
    if (a == 0) {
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
    if (nk(b) == K_POW && nnum(b) == -1 && nden(b) == 1 && hasx(na(b)) == 1) {
        den = na(b);
        num = a;
    }
    if (nk(a) == K_POW && nnum(a) == -1 && nden(a) == 1 && hasx(na(a)) == 1) {
        den = na(a);
        num = b;
    }
    if (den == 0 || hasx(den) == 0) {
        return 0;
    }
    let df = integ_diff(den, v);
    if (df == 0 || iszero(df) == 1) {
        return 0;
    }
    let c = 0;
    let dz = integ_simp(mkadd(num, mkneg(df)));
    if (same(num, simp(df)) == 1 || iszero(dz) == 1) {
        c = mknum(1, 1);
    } else {
        c = integ_div(num, df);
    }
    if (c == 0 || nk(c) == K_UN || hasx(c) == 1) {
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

fn sl_integ_dummy(e) {
    let d = integ_depth_get();
    let nm = "__it0";
    if (d == 1) { nm = "__it1"; }
    else { if (d >= 2) { nm = "__it2"; } }
    if (sp_op(9, e, nm, 0) == 0) { nm = "__it3"; }
    return nm;
}

fn sl_repl_sub_ast(n, pat, rep) {
    if (n == 0) { return 0; }
    if (same(n, pat) == 1) { return rep; }
    let k = nk(n);
    if (k == K_ADD) { return mkadd(sl_repl_sub_ast(na(n), pat, rep), sl_repl_sub_ast(nb(n), pat, rep)); }
    if (k == K_MUL) { return mkmul(sl_repl_sub_ast(na(n), pat, rep), sl_repl_sub_ast(nb(n), pat, rep)); }
    if (k == K_POW) { return mkpow(sl_repl_sub_ast(na(n), pat, rep), nnum(n)); }
    if (k == K_POWE) { return mkpowexpr(sl_repl_sub_ast(na(n), pat, rep), sl_repl_sub_ast(nb(n), pat, rep)); }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN) { return integ_func(k, sl_repl_sub_ast(na(n), pat, rep)); }
    if (k == K_UNKNOWN) { return sp_op(13, n, sl_repl_sub_ast(na(n), pat, rep), 0); }
    if (k == K_PSI) { return sp_op(13, n, sl_repl_sub_ast(na(n), pat, rep), sl_repl_sub_ast(nb(n), pat, rep)); }
    return n;
}

fn hyp_subst(e, v) {
    if (nk(e) != K_MUL) { return 0; }
    let a = na(e);
    let b = nb(e);
    let fn_n = 0;
    let h = 0;
    if (nk(a) == K_PSI && hasx(nb(a)) == 0 && nk(nb(a)) == K_NUM && nden(nb(a)) == 1 && nnum(nb(a)) >= 1) {
        fn_n = a; h = b;
    } else {
        if (nk(b) == K_PSI && hasx(nb(b)) == 0 && nk(nb(b)) == K_NUM && nden(nb(b)) == 1 && nnum(nb(b)) >= 1) {
            fn_n = b; h = a;
        }
    }
    if (fn_n != 0 && nk(fn_n) == K_PSI) {
        let gp = na(fn_n);
        let dgp = integ_diff(gp, v);
        if (dgp != 0 && iszero(dgp) == 0) {
            let cp = integ_div(h, dgp);
            if (cp != 0 && hasx(cp) == 0) {
                return integ_simp(mkmul(cp, alg_op(68, gp, mknum(nnum(nb(fn_n)) - 1, 1), 0)));
            }
        }
        fn_n = 0;
    }
    if (nk(a) == K_UNKNOWN && (ntxt(a) == "sinh" || ntxt(a) == "cosh" || ntxt(a) == "tanh")) {
        fn_n = a; h = b;
    } else {
        if (nk(b) == K_UNKNOWN && (ntxt(b) == "sinh" || ntxt(b) == "cosh" || ntxt(b) == "tanh")) {
            fn_n = b; h = a;
        }
    }
    if (fn_n == 0) { return 0; }
    let g = na(fn_n);
    let dg = integ_diff(g, v);
    if (dg == 0 || iszero(dg) == 1) { return 0; }
    let c = integ_div(h, dg);
    let nm = ntxt(fn_n);
    if (c != 0 && hasx(c) == 0) {
        if (nm == "sinh") { return integ_simp(mkmul(c, sp_op(1, 2, g, 0))); }
        if (nm == "cosh") { return integ_simp(mkmul(c, sp_op(1, 1, g, 0))); }
        return integ_simp(mkmul(c, integ_func(K_LN, sp_op(1, 2, g, 0))));
    }
    if (integ_depth_get() < 2 && (nm == "cosh" || nm == "sinh") && c != 0) {
        let partner = sp_op(1, 1, g, 0);
        if (nm == "sinh") { partner = sp_op(1, 2, g, 0); }
        let tnm = sl_integ_dummy(e);
        let tv = mkvar(tnm);
        let gt = sl_repl_sub_ast(c, partner, tv);
        if (gt != 0 && hasx(gt) == 0) {
            let oldv = integ_getvar();
            integ_depth_inc();
            integ_setvar(tnm);
            let rt = i(gt, tnm);
            integ_setvar(oldv);
            integ_depth_dec();
            if (rt != 0) {
                let bk = integ_subst(rt, tnm, partner);
                if (bk != 0) { return integ_simp(bk); }
            }
            integ_clear_err();
        }
    }
    return 0;
}

fn i_hyp(nm, u, v) {
    let a = sl_lin_slope(u, v);
    if (a != 0) {
        let f = 0;
        if (nm == "sinh") { f = sp_op(1, 2, u, 0); }
        if (nm == "cosh") { f = sp_op(1, 1, u, 0); }
        if (nm == "tanh") { f = integ_func(K_LN, sp_op(1, 2, u, 0)); }
        if (nm == "asinh") {
            let sq = integ_func(K_SQRT, mkadd(mkpow(u, 2), mknum(1, 1)));
            f = mkadd(mkmul(u, sp_op(1, 4, u, 0)), mkneg(sq));
        }
        if (nm == "acosh") {
            let sq = integ_func(K_SQRT, mkadd(mkpow(u, 2), mknum(-1, 1)));
            f = mkadd(mkmul(u, sp_op(1, 5, u, 0)), mkneg(sq));
        }
        if (nm == "atanh") {
            let lg = integ_func(K_LN, integ_abs(mkadd(mknum(1, 1), mkneg(mkpow(u, 2)))));
            f = mkadd(mkmul(u, sp_op(1, 6, u, 0)), mkmul(mknum(1, 2), lg));
        }
        if (f != 0) { return integ_simp(mkmul(f, mkpow(a, -1))); }
    }
    if (nm == "asinh" || nm == "acosh" || nm == "atanh") {
        let code = 4;
        if (nm == "acosh") { code = 5; }
        if (nm == "atanh") { code = 6; }
        let fn_node = sp_op(1, code, u, 0);
        let du = integ_diff(fn_node, v);
        if (du == 0) { return 0; }
        let x = mkvar(v);
        let inner = integ_simp(mkmul(x, du));
        if (inner == 0) { return 0; }
        let r = i(inner, v);
        if (r == 0) { return 0; }
        return integ_simp(mkadd(mkmul(x, fn_node), mkneg(r)));
    }
    return 0;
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
    let a = sl_lin_slope(u, v);
    if (a == 0) {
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
    let a = sl_lin_slope(u, v);
    if (a == 0) {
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

fn i_csc_pow(base, n, v) {
    let u = na(base);
    let a = sl_lin_slope(u, v);
    if (a == 0) {
        return 0;
    }
    let sn = integ_func(K_SIN, u);
    let cs = integ_func(K_COS, u);
    let ct = integ_div(cs, sn);
    let ratio = integ_div(mkadd(mknum(1, 1), cs), sn);
    let i1 = integ_simp(mkneg(integ_div(integ_func(K_LN, integ_abs(ratio)), a)));
    if (n == 1) {
        return i1;
    }
    let i2 = integ_simp(mkneg(integ_div(ct, a)));
    if (n == 2) {
        return i2;
    }
    let p2 = i1;
    let p1 = i2;
    let k = 3;
    while (k <= n) {
        let csc = mkpow(base, 0 - (k - 2));
        let term1 = mkneg(integ_div(mkmul(csc, ct), mkmul(a, mknum(k - 1, 1))));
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
    if (k != K_ATAN && k != K_LN && !(k == K_UNKNOWN && (ntxt(u) == "asinh" || ntxt(u) == "acosh" || ntxt(u) == "atanh"))) {
        return 0;
    }
    if (is_simple_poly(dv, v) == 0) {
        let ok_pow = 0;
        if (k == K_LN && integ_depth_get() < 2) {
            if (nk(dv) == K_SQRT && isvar(na(dv), v) == 1) { ok_pow = 1; }
            if (nk(dv) == K_POW && nden(dv) == 1 && nk(na(dv)) == K_SQRT && isvar(na(na(dv)), v) == 1) { ok_pow = 1; }
            if (nk(dv) == K_POWE && isvar(na(dv), v) == 1 && nk(nb(dv)) == K_NUM && !(nnum(nb(dv)) == -1 && nden(nb(dv)) == 1)) { ok_pow = 1; }
        }
        if (ok_pow == 0) {
            return 0;
        }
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
    let tnm = sl_integ_dummy(e);
    let t = mkvar(tnm);
    let t2 = mkpow(t, 2);
    let ft = integ_subst(e, v, t2);
    if (ft == 0) {
        integ_clear_err();
        return 0;
    }
    ft = sl_abs_to_var(ft, tnm);
    if (ft == 0) {
        integ_clear_err();
        return 0;
    }
    ft = integ_simp(mkmul(ft, mkmul(mknum(2, 1), t)));
    let old = integ_getvar();
    integ_depth_inc();
    integ_setvar(tnm);
    let rt = i(ft, tnm);
    integ_setvar(old);
    integ_depth_dec();
    if (rt == 0) {
        integ_clear_err();
        return 0;
    }
    let back = integ_subst(rt, tnm, integ_func(K_SQRT, mkvar(v)));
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
    let tnm = sl_integ_dummy(e);
    let t = mkvar(tnm);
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
    integ_setvar(tnm);
    let rt = i(ft, tnm);
    integ_setvar(old);
    integ_depth_dec();
    if (rt == 0) {
        integ_clear_err();
        return 0;
    }
    let ev = mkpowexpr(mkvar("e"), mkvar(v));
    let back = integ_subst(rt, tnm, ev);
    if (back == 0) {
        integ_clear_err();
        return 0;
    }
    return integ_simp(back);
}

fn sl_bioche_find_th(n, v) {
    if (n == 0 || risch_op(7, n, v, 0) == 0) { return 0; }
    let k = nk(n);
    if (k == K_SIN || k == K_COS || k == K_TAN) {
        let arg = na(n);
        if (integ_lin_prep(arg, v) == 1) {
            let ca = integ_a();
            if (ca != 0 && iszero(ca) == 0 && risch_op(7, ca, v, 0) == 0) {
                return arg;
            }
        }
        return -1;
    }
    if (k == K_EXP || k == K_LN || k == K_LOG || k == K_ASIN || k == K_ACOS || k == K_ATAN || k == K_SQRT || k == K_UNKNOWN) {
        return -1;
    }
    if (k == K_ADD || k == K_MUL) {
        let ra = sl_bioche_find_th(na(n), v);
        if (ra < 0) { return -1; }
        let rb = sl_bioche_find_th(nb(n), v);
        if (rb < 0) { return -1; }
        if (ra == 0) { return rb; }
        if (rb == 0 || same(ra, rb) == 1) { return ra; }
        return -1;
    }
    if (k == K_POW && nden(n) == 1) {
        return sl_bioche_find_th(na(n), v);
    }
    return -1;
}

fn sl_bioche_to_us(n, th, uvar, svar, v) {
    if (risch_op(7, n, v, 0) == 0) { return n; }
    let k = nk(n);
    if (k == K_TAN && same(na(n), th) == 1) { return uvar; }
    if (k == K_SIN && same(na(n), th) == 1) { return mkmul(uvar, svar); }
    if (k == K_COS && same(na(n), th) == 1) { return svar; }
    if (k == K_ADD) {
        let a = sl_bioche_to_us(na(n), th, uvar, svar, v);
        if (a == 0) { return 0; }
        let b = sl_bioche_to_us(nb(n), th, uvar, svar, v);
        if (b == 0) { return 0; }
        return mkadd(a, b);
    }
    if (k == K_MUL) {
        let ma = sl_bioche_to_us(na(n), th, uvar, svar, v);
        if (ma == 0) { return 0; }
        let mb = sl_bioche_to_us(nb(n), th, uvar, svar, v);
        if (mb == 0) { return 0; }
        return mkmul(ma, mb);
    }
    if (k == K_POW && nden(n) == 1) {
        let pb = sl_bioche_to_us(na(n), th, uvar, svar, v);
        if (pb == 0) { return 0; }
        return mkpow(pb, nnum(n));
    }
    return 0;
}

fn sl_bioche_elim_even_s(n, q1u2) {
    if (risch_op(7, n, "__bs", 0) == 0) { return n; }
    let k = nk(n);
    if (k == K_POW && nden(n) == 1 && isvar(na(n), "__bs") == 1) {
        let e = nnum(n);
        if ((e % 2) != 0) { return 0; }
        return mkpow(q1u2, 0 - (e / 2));
    }
    if (k == K_ADD) {
        let a = sl_bioche_elim_even_s(na(n), q1u2);
        if (a == 0) { return 0; }
        let b = sl_bioche_elim_even_s(nb(n), q1u2);
        if (b == 0) { return 0; }
        return mkadd(a, b);
    }
    if (k == K_MUL) {
        let ma = sl_bioche_elim_even_s(na(n), q1u2);
        if (ma == 0) { return 0; }
        let mb = sl_bioche_elim_even_s(nb(n), q1u2);
        if (mb == 0) { return 0; }
        return mkmul(ma, mb);
    }
    if (k == K_POW && nden(n) == 1) {
        let pb = sl_bioche_elim_even_s(na(n), q1u2);
        if (pb == 0) { return 0; }
        return mkpow(pb, nnum(n));
    }
    return 0;
}

fn sl_bioche_tan_int(e, v) {
    if (integ_depth_get() >= 2 || nk(e) == K_TAN) { return 0; }
    let th = sl_bioche_find_th(e, v);
    if (th <= 0) { return 0; }
    if (integ_lin_prep(th, v) != 1) { return 0; }
    let ca = integ_a();
    if (ca == 0 || iszero(ca) == 1) { return 0; }
    let uvar = mkvar("__bu");
    let svar = mkvar("__bs");
    let rus = sl_bioche_to_us(e, th, uvar, svar, v);
    if (rus == 0) { return 0; }
    let rus_s = integ_simp(rus);
    if (rus_s != 0) { rus = rus_s; } else { integ_clear_err(); }
    let q1u2 = mkadd(mknum(1, 1), mkpow(uvar, 2));
    let ru = sl_bioche_elim_even_s(rus, q1u2);
    if (ru == 0 || risch_op(7, ru, "__bs", 0) != 0 || risch_op(7, ru, v, 0) != 0) {
        integ_clear_err();
        return 0;
    }
    let ru_cf = sp_op(18, 13, ru, 5);
    if (ru_cf != 0) { ru = ru_cf; } else { integ_clear_err(); }
    let igu = integ_simp(mkmul(ru, mkpow(mkmul(ca, q1u2), -1)));
    if (igu == 0) { integ_clear_err(); return 0; }
    let igu_cf = sp_op(18, 13, igu, 5);
    if (igu_cf != 0) { igu = igu_cf; } else { integ_clear_err(); }
    let old = integ_getvar();
    integ_depth_inc();
    integ_setvar("__bu");
    let fu = sl_rational_partial(igu, "__bu");
    if (fu == 0) {
        integ_clear_err();
        fu = i(igu, "__bu");
    }
    integ_setvar(old);
    integ_depth_dec();
    if (fu == 0) {
        integ_clear_err();
        return 0;
    }
    let back = integ_subst(fu, "__bu", integ_func(K_TAN, th));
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
    let hs0 = hyp_subst(e, v);
    if (hs0 != 0) {
        return hs0;
    }
    if (nk(e) == K_MUL) {
        if (hasx(na(e)) == 0) {
            let ic1 = i(nb(e), v);
            if (ic1 != 0) {
                return mkmul(na(e), ic1);
            }
            return 0;
        }
        if (hasx(nb(e)) == 0) {
            let ic2 = i(na(e), v);
            if (ic2 != 0) {
                return mkmul(nb(e), ic2);
            }
            return 0;
        }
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
        let ldx0 = sl_integ_log_deriv_ext(e, v);
        if (ldx0 != 0) {
            return ldx0;
        }
    }
    if (integ_has_exp(e) == 1) {
        let erx0 = sl_exp_rat(e, v);
        if (erx0 != 0) {
            return erx0;
        }
    }
    let kpre = nk(e);
    if (kpre == K_POW && nden(e) == 1) {
        let bpre = na(e);
        let kb = nk(bpre);
        if (nnum(e) == 2 && (kb == K_SIN || kb == K_COS)) {
            let ts = i_trig_sq(bpre, v);
            if (ts != 0) { return ts; }
        }
        if (kb == K_TAN && nnum(e) >= 1) {
            let tp = i_tan_pow(bpre, nnum(e), v);
            if (tp != 0) { return tp; }
        }
        if (kb == K_COS && nnum(e) <= -1) {
            let sp = i_sec_pow(bpre, 0 - nnum(e), v);
            if (sp != 0) { return sp; }
        }
        if (kb == K_SIN && nnum(e) <= -1) {
            let cp = i_csc_pow(bpre, 0 - nnum(e), v);
            if (cp != 0) { return cp; }
        }
        if (nnum(e) == 2 && kb == K_UNKNOWN && ntxt(bpre) == "tanh") {
            let ha0 = sl_lin_slope(na(bpre), v);
            if (ha0 != 0) {
                return integ_simp(mkadd(mkvar(v), mkneg(mkmul(sp_op(1, 3, na(bpre), 0), mkpow(ha0, -1)))));
            }
        }
    }
    let bt0 = sl_bioche_tan_int(e, v);
    if (bt0 != 0) {
        return bt0;
    }
    let rn1 = sl_risch_integrate(e, v, 1);
    if (rn1 != 0) {
        return rn1;
    }
    let ex = integ_expand(e);
    let exc = alg_main(66, ex, 0, 0);
    if (exc != 0) { ex = exc; }
    if (same(ex, e) == 0) {
        let rx = i(ex, v);
        if (rx != 0) {
            return rx;
        }
    }
    let mono = sl_monomial(e, v);
    if (mono != 0) {
        let coef = sl_monocoef();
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
        let xs = sl_x_over_sqrt(e, v);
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
        let rp = sl_rational_partial(e, v);
        if (rp != 0) {
            return rp;
        }
        let rm3 = sl_risch_integrate(e, v, 3);
        if (rm3 != 0) {
            return rm3;
        }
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
        if (nden(e) == 1 && nk(na(e)) == K_UNKNOWN) {
            let hnm = ntxt(na(e));
            let hu = na(na(e));
            let ha = sl_lin_slope(hu, v);
            if (nnum(e) == -2 && hnm == "cosh" && ha != 0) {
                return integ_simp(mkmul(sp_op(1, 3, hu, 0), mkpow(ha, -1)));
            }
            if (nnum(e) == 2 && hnm == "tanh" && ha != 0) {
                return integ_simp(mkadd(mkvar(v), mkneg(mkmul(sp_op(1, 3, hu, 0), mkpow(ha, -1)))));
            }
            if (nnum(e) == 2 && (hnm == "sinh" || hnm == "cosh") && ha != 0) {
                let s2 = integ_div(sp_op(1, 1, mkmul(mknum(2, 1), hu), 0), mkmul(mknum(4, 1), ha));
                let hx = mkmul(mknum(1, 2), mkvar(v));
                if (hnm == "sinh") { return integ_simp(mkadd(s2, mkneg(hx))); }
                return integ_simp(mkadd(s2, hx));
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
        if (nk(na(e)) == K_SIN && nden(e) == 1 && nnum(e) <= -1) {
            let cp2 = i_csc_pow(na(e), 0 - nnum(e), v);
            if (cp2 != 0) {
                return cp2;
            }
        }
        if (nnum(e) == -1 && nden(e) == 1 && nk(na(e)) == K_SQRT) {
            let af = sl_asin_form(na(na(e)), v);
            if (af != 0) {
                return af;
            }
        }
        if (nnum(e) == -1 && nden(e) == 2) {
            let af2 = sl_asin_form(na(e), v);
            if (af2 != 0) {
                return af2;
            }
        }
        if (nnum(e) == 1 && nden(e) == 2) {
            let qf = sl_sqrt_quad(na(e), v);
            if (qf != 0) {
                return qf;
            }
        }
        if (nnum(e) == -1 && nden(e) == 1 && nk(na(e)) != K_SQRT) {
            let tf = sl_atan_form(na(e), v);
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
        let rp = sl_rational_partial(e, v);
        if (rp != 0) {
            return rp;
        }
        let rm3 = sl_risch_integrate(e, v, 3);
        if (rm3 != 0) {
            return rm3;
        }
    }
    if (k == K_SQRT) {
        let u = na(e);
        let sqf = sl_sqrt_quad(u, v);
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
            let ca = sl_lin_slope(ex2, v);
            if (ca != 0) {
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
    if (k == K_PSI) {
        let ord_p = nb(e);
        if (hasx(ord_p) == 0 && nk(ord_p) == K_NUM && nden(ord_p) == 1 && nnum(ord_p) >= 1) {
            let ap = sl_lin_slope(na(e), v);
            if (ap != 0) {
                return integ_simp(mkmul(alg_op(68, na(e), mknum(nnum(ord_p) - 1, 1), 0), mkpow(ap, -1)));
            }
        }
    }
    if (k == K_UNKNOWN) {
        let ih = i_hyp(ntxt(e), na(e), v);
        if (ih != 0) { return ih; }
    }
    if (k != K_MUL && k != K_POW) {
        let rn2 = sl_risch_integrate(e, v, 2);
        if (rn2 != 0) {
            return rn2;
        }
    }
    if (integ_depth_get() <= 1 && sl_has_hyp_ast(e) == 1) {
        let h_exp = sl_hyp_to_exp_only(e);
        if (h_exp != 0 && same(h_exp, e) == 0) {
            let h_ex = integ_expand(h_exp);
            if (h_ex != 0) { h_exp = h_ex; }
            let h_cp = alg_main(66, h_exp, 0, 0);
            if (h_cp != 0) { h_exp = h_cp; }
            integ_depth_inc();
            let rh = i(h_exp, v);
            integ_depth_dec();
            if (rh != 0) { return integ_simp(rh); }
            integ_clear_err();
        }
    }
    return 0;
}

fn sl_hyp_to_exp_only(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_ADD) { return mkadd(sl_hyp_to_exp_only(na(n)), sl_hyp_to_exp_only(nb(n))); }
    if (k == K_MUL) { return mkmul(sl_hyp_to_exp_only(na(n)), sl_hyp_to_exp_only(nb(n))); }
    if (k == K_POW) { return mkpow(sl_hyp_to_exp_only(na(n)), nnum(n)); }
    if (k == K_POWE) { return mkpowexpr(sl_hyp_to_exp_only(na(n)), sl_hyp_to_exp_only(nb(n))); }
    if (k == K_UNKNOWN) {
        let u = sl_hyp_to_exp_only(na(n));
        let nm = ntxt(n);
        if (nm == "sinh" || nm == "cosh" || nm == "tanh") {
            let ee = mkvar("e");
            let ep = mkpowexpr(ee, u);
            let em = mkpowexpr(ee, mkneg(u));
            if (nm == "sinh") { return mkmul(mknum(1, 2), mkadd(ep, mkneg(em))); }
            if (nm == "cosh") { return mkmul(mknum(1, 2), mkadd(ep, em)); }
            return mkmul(mkadd(ep, mkneg(em)), mkpow(mkadd(ep, em), -1));
        }
        return sp_op(13, n, u, 0);
    }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN) {
        return integ_func(k, sl_hyp_to_exp_only(na(n)));
    }
    return n;
}

fn sl_has_hyp_ast(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_UNKNOWN) {
        let nm = ntxt(n);
        if (nm == "sinh" || nm == "cosh" || nm == "tanh") { return 1; }
    }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        if (sl_has_hyp_ast(na(n)) == 1) { return 1; }
        return sl_has_hyp_ast(nb(n));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN) {
        return sl_has_hyp_ast(na(n));
    }
    return 0;
}

fn integrate(e, v) {
    let ec = alg_main(66, e, 0, 0);
    if (ec != 0) { e = ec; }
    let r = i(e, v);
    if (r == 0) {
        return 0;
    }
    return integ_simp(r);
}
