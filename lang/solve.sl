# Equation solver for symSC.
#
# Runs on lib/vm.gs.  Parsing, polynomial coefficient extraction and list
# construction are native primitives (lib/solve.gs); the solving strategy is
# here: one linear/quadratic equation, or a linear system by Gauss-Jordan
# elimination.  No equation is matched by its text.

native solve_n();
native solve_eq(i);
native solve_var_n();
native solve_var(i);

native poly_prep(e, v);
native poly_deg();
native poly_coef(k);

native sys_prep();
native sys_rows();
native sys_cols();
native sys_get(i, j);
native sys_set(i, j, v);
native sys_rhs(i);
native sys_set_rhs(i, v);
native sys_x_set(i, v);
native sys_x_get(i);

native list_begin();
native list_add(x);
native list_end();
native solve_simp(e);
native solve_err(msg);
native solve_factor_prep(e, v);
native solve_factor_count();
native solve_factor(i);
native solve_merge(a, b);
native solve_sort(c);
native solve_root(a, n);

native solve_begin(e);
native solve_prep(e, v, depth);
native solve_branch_count(depth);
native solve_branch(depth, i);
native solve_u();
native solve_submode();
native solve_uval();
native solve_ru();
native solve_poly_expr();
native solve_atom_count();
native solve_poly_reset();
native solve_atom_subst(roots);
native solve_numeric(e, v);
native solve_numeric_list();
native solve_direct_count();
native solve_direct_list();
native solve_unsupported();
native solve_invert_one(u, val, v, depth);
native solve_invert_list(u, roots, v, depth);
native solve_filter(c, orig, v);
native sys_subst(e, name, repl);
native sys_eval(e, v1, x1, v2, x2);
native sys_eval_ok();
native sys_list_at(c, i);
native sys_mk_float(v);
native sys_has_trig(e);
native sys_iso(e, v);
native sys_has_float(e);

native mknum(n, d);
native mkadd(a, b);
native mkmul(a, b);
native mkpow(a, b);
native mkneg(a);
native mksqrt(a);
native simp(a);
native iszero(a);
native sign(a);
native nk(a);
native sys_check_param(e);

fn empty_list() {
    list_begin();
    return list_end();
}

fn divq(a, b) {
    return simp(mkmul(a, mkpow(b, -1)));
}

fn linear(a, b) {
    let r = solve_simp(mkmul(mkneg(b), mkpow(a, -1)));
    list_begin();
    list_add(r);
    return list_end();
}

fn quadratic(a, b, c) {
    if (sign(a) == -1) {
        a = mkneg(a);
        b = mkneg(b);
        c = mkneg(c);
    }
    let disc = solve_simp(mkadd(mkpow(b, 2), mkneg(mkmul(mknum(4, 1), mkmul(a, c)))));
    let s = sign(disc);
    if (s == -1) {
        return empty_list();
    }
    let den = mkmul(mknum(2, 1), a);
    let c0 = solve_simp(mkmul(mkneg(b), mkpow(den, -1)));
    if (s == 0) {
        list_begin();
        list_add(c0);
        return list_end();
    }
    let sq = solve_simp(mkmul(mksqrt(disc), mkpow(den, -1)));
    let r1 = solve_simp(mkadd(c0, mkneg(sq)));
    let r2 = solve_simp(mkadd(c0, sq));
    list_begin();
    list_add(r1);
    list_add(r2);
    return list_end();
}

fn radical_roots(a, b, n) {
    let rhs = solve_simp(mkmul(mkneg(b), mkpow(a, -1)));
    let s = sign(rhs);
    if (s == 0) {
        list_begin();
        list_add(mknum(0, 1));
        return list_end();
    }
    if (n % 2 == 0 && s < 0) {
        return empty_list();
    }
    let mag = rhs;
    if (s < 0) {
        mag = mkneg(rhs);
    }
    let base = solve_simp(solve_root(mag, n));
    if (s < 0) {
        list_begin();
        list_add(solve_simp(mkneg(base)));
        return list_end();
    }
    if (n % 2 == 0) {
        list_begin();
        list_add(solve_simp(mkneg(base)));
        list_add(base);
        return list_end();
    }
    list_begin();
    list_add(base);
    return list_end();
}

fn factor_roots(f, v) {
    let ok = poly_prep(f, v);
    if (ok == 0) {
        return 0;
    }
    let d = poly_deg();
    if (d == 1) {
        return linear(poly_coef(1), poly_coef(0));
    }
    if (d == 2) {
        return quadratic(poly_coef(2), poly_coef(1), poly_coef(0));
    }
    let only = 1;
    let k = 1;
    while (k < d) {
        if (!iszero(poly_coef(k))) {
            only = 0;
        }
        k = k + 1;
    }
    if (only == 1) {
        let aa = poly_coef(d);
        let bb = poly_coef(0);
        return radical_roots(aa, bb, d);
    }
    return solve_unsupported();
}

fn solve_poly(e, v) {
    solve_poly_reset();
    let fp = solve_factor_prep(e, v);
    if (fp == 1) {
        let nf = solve_factor_count();
        if (nf > 0) {
            let roots = empty_list();
            let i = 1;
            while (i <= nf) {
                let r = factor_roots(solve_factor(i), v);
                if (r == 0) {
                    return 0;
                }
                roots = solve_merge(roots, r);
                i = i + 1;
            }
            return roots;
        }
    }
    let ok = poly_prep(e, v);
    if (ok == 0) {
        return solve_unsupported();
    }
    let d = poly_deg();
    if (d == 0) {
        let c = simp(poly_coef(0));
        if (iszero(c)) {
            return solve_err("solve 方程有无穷多解");
        }
        return empty_list();
    }
    if (d == 1) {
        return linear(poly_coef(1), poly_coef(0));
    }
    if (d == 2) {
        return quadratic(poly_coef(2), poly_coef(1), poly_coef(0));
    }
    return solve_unsupported();
}

fn solve_residual(e, v, depth) {
    if (depth > 8) {
        return solve_unsupported();
    }
    let st = solve_prep(e, v, depth);
    if (st == 0) {
        return solve_unsupported();
    }
    if (st == 1) {
        let r = solve_poly(solve_poly_expr(), v);
        if (r == 0) {
            return 0;
        }
        if (solve_atom_count() > 0) {
            r = solve_atom_subst(r);
        }
        return r;
    }
    let out = empty_list();
    if (st == 2) {
        let n = solve_branch_count(depth);
        let i = 1;
        while (i <= n) {
            let br = solve_branch(depth, i);
            let r = solve_residual(br, v, depth + 1);
            if (r == 0) {
                return 0;
            }
            out = solve_merge(out, r);
            i = i + 1;
        }
        return out;
    }
    if (st == 5) {
        let u = solve_u();
        let mode = solve_submode();
        let inv = 0;
        if (mode == 1) {
            inv = solve_invert_one(u, solve_uval(), v, depth);
        } else {
            let ru = solve_ru();
            let ur = solve_residual(ru, "_su", depth + 1);
            if (ur == 0) {
                return 0;
            }
            inv = solve_invert_list(u, ur, v, depth);
        }
        if (inv == 2) {
            return solve_unsupported();
        }
        if (solve_direct_count() > 0) {
            out = solve_merge(out, solve_direct_list());
        }
        if (inv == 0) {
            return out;
        }
        let n = solve_branch_count(depth);
        let i = 1;
        while (i <= n) {
            let br = solve_branch(depth, i);
            let r = solve_residual(br, v, depth + 1);
            if (r == 0) {
                return 0;
            }
            out = solve_merge(out, r);
            i = i + 1;
        }
        return out;
    }
    return solve_unsupported();
}

fn solve_one() {
    let e = solve_eq(1);
    let v = solve_var(1);
    solve_begin(e);
    let roots = solve_residual(e, v, 0);
    if (roots == 0) {
        let ns = solve_numeric(e, v);
        if (ns == 2) {
            roots = solve_numeric_list();
        } else {
            return solve_err("solve 暂不支持该方程");
        }
    }
    return solve_sort(solve_filter(roots, e, v));
}

fn solve_system() {
    let ok = sys_prep();
    if (ok == 2) {
        return solve_system_2x2();
    }
    if (ok == 0) {
        return 0;
    }
    let n = sys_rows();
    let m = sys_cols();
    let r = 1;
    let c = 1;
    while (r <= n && c <= m) {
        let p = r;
        while (p <= n && iszero(sys_get(p, c))) {
            p = p + 1;
        }
        if (p <= n) {
            if (p != r) {
                let j = c;
                while (j <= m) {
                    let tmp = sys_get(r, j);
                    sys_set(r, j, sys_get(p, j));
                    sys_set(p, j, tmp);
                    j = j + 1;
                }
                let tr = sys_rhs(r);
                sys_set_rhs(r, sys_rhs(p));
                sys_set_rhs(p, tr);
            }
            let i = r + 1;
            while (i <= n) {
                if (!iszero(sys_get(i, c))) {
                    let f = divq(sys_get(i, c), sys_get(r, c));
                    let j = c;
                    while (j <= m) {
                        sys_set(i, j, solve_simp(mkadd(sys_get(i, j), mkneg(mkmul(f, sys_get(r, j))))));
                        j = j + 1;
                    }
                    sys_set_rhs(i, solve_simp(mkadd(sys_rhs(i), mkneg(mkmul(f, sys_rhs(r))))));
                }
                i = i + 1;
            }
            r = r + 1;
        }
        c = c + 1;
    }

    let rank = r - 1;
    let i = rank + 1;
    while (i <= n) {
        let j = 1;
        let nz = 0;
        while (j <= m) {
            if (!iszero(sys_get(i, j))) {
                nz = 1;
            }
            j = j + 1;
        }
        if (nz == 0 && !iszero(sys_rhs(i))) {
            return empty_list();
        }
        i = i + 1;
    }
    if (rank < m) {
        return solve_err("solve 方程组有无穷多解");
    }

    i = m;
    while (i >= 1) {
        let sum = sys_rhs(i);
        let j = i + 1;
        while (j <= m) {
            sum = mkadd(sum, mkneg(mkmul(sys_get(i, j), sys_x_get(j))));
            j = j + 1;
        }
        sys_x_set(i, solve_simp(divq(sum, sys_get(i, i))));
        i = i - 1;
    }

    list_begin();
    i = 1;
    while (i <= m) {
        list_add(solve_simp(sys_x_get(i)));
        i = i + 1;
    }
    return list_end();
}

fn solve() {
    if (solve_n() == 1 && solve_var_n() == 1) {
        return solve_one();
    }
    return solve_system();
}

# ---- 2x2 nonlinear systems ------------------------------------------------
# The system path is deliberately written here rather than in GoboScript:
# substitution/elimination and the 2D Newton fallback are control flow, and
# the only native primitives they need are subst/eval/list-at/mk-float.

fn sys_is_finite(v) {
    if (v == "NaN" || v == "Infinity" || v == "-Infinity") {
        return 0;
    }
    return 1;
}

fn sys_abs(x) {
    if (sys_is_finite(x) == 0) {
        return x;
    }
    if (x < 0) {
        return 0 - x;
    }
    return x;
}

fn sys_close(a, b) {
    if (a == b) {
        return 1;
    }
    let fa = sys_eval(a, "_qa", 0, "_qb", 0);
    let oa = sys_eval_ok();
    let fb = sys_eval(b, "_qa", 0, "_qb", 0);
    let ob = sys_eval_ok();
    if (oa == 1 && ob == 1 && sys_is_finite(fa) == 1 && sys_is_finite(fb) == 1) {
        if (sys_abs(fa - fb) < 1/1000000) {
            return 1;
        }
        return 0;
    }
    let diff = mkadd(a, mkneg(b));
    if (diff != 0) {
        let sd = solve_simp(diff);
        if (sd != 0 && iszero(sd)) {
            return 1;
        }
    }
    return 0;
}

fn sys_pair_dup(out, x, y) {
    let i = 1;
    let p = sys_list_at(out, i);
    while (p != 0) {
        let px = sys_list_at(p, 1);
        let py = sys_list_at(p, 2);
        if (px != 0 && py != 0) {
            if (sys_close(px, x) == 1 && sys_close(py, y) == 1) {
                return 1;
            }
        }
        i = i + 1;
        p = sys_list_at(out, i);
    }
    return 0;
}

fn sys_add_pair(out, x, y) {
    if (sys_pair_dup(out, x, y) == 1) {
        return out;
    }
    list_begin();
    list_add(x);
    list_add(y);
    let pair = list_end();
    list_begin();
    list_add(pair);
    let one = list_end();
    return solve_merge(out, one);
}

# One solution is returned flat ({x,y}); several solutions are returned as a
# list of vectors ({{x1,y1},{x2,y2}}), matching the documented convention.
fn sys_pairs_result(out) {
    let n = 0;
    let p = sys_list_at(out, n + 1);
    while (p != 0) {
        n = n + 1;
        p = sys_list_at(out, n + 1);
    }
    if (n == 1) {
        return sys_list_at(out, 1);
    }
    return out;
}

fn sys_probe_pair(sd, p1, p2) {
    let f1 = sys_eval(sd, p1, 137/100, p2, 0 - 271/100);
    if (sys_eval_ok() == 0 || sys_is_finite(f1) == 0) {
        return 0;
    }
    let f2 = sys_eval(sd, p1, 0 - 191/100, p2, 53/100);
    if (sys_eval_ok() == 0 || sys_is_finite(f2) == 0) {
        return 0;
    }
    let f3 = sys_eval(sd, p1, 319/100, p2, 241/100);
    if (sys_eval_ok() == 0 || sys_is_finite(f3) == 0) {
        return 0;
    }
    if (sys_abs(f1) < 1/1000000 && sys_abs(f2) < 1/1000000 && sys_abs(f3) < 1/1000000) {
        return 1;
    }
    return -1;
}

fn sys_zero_at(e, v1, a, v2, b) {
    let r = sys_subst(e, v1, a);
    if (r == 0) {
        return 0;
    }
    r = sys_subst(r, v2, b);
    if (r == 0) {
        return 0;
    }
    let sd = solve_simp(r);
    if (sd == 0 || nk(sd) == K_UN) {
        return 0;
    }
    if (iszero(sd)) {
        return 1;
    }
    let sg = sign(sd);
    if (sg == 1 || sg == -1) {
        return 0;
    }
    let f = sys_eval(sd, "_sa", 0, "_sb", 0);
    if (sys_eval_ok() == 1) {
        if (sys_is_finite(f) == 1 && sys_abs(f) < 1/10000000) {
            return 1;
        }
        return 0;
    }
    let cp = sys_check_param(sd);
    if (cp == 1) {
        return 1;
    }
    if (cp == -1) {
        return 0;
    }
    let pr1 = sys_probe_pair(sd, "a", "b");
    if (pr1 != 0) {
        if (pr1 == 1) { return 1; }
        return 0;
    }
    let pr2 = sys_probe_pair(sd, "c", "k");
    if (pr2 != 0) {
        if (pr2 == 1) { return 1; }
        return 0;
    }
    let pr3 = sys_probe_pair(sd, "m", "n");
    if (pr3 != 0) {
        if (pr3 == 1) { return 1; }
        return 0;
    }
    let pr4 = sys_probe_pair(sd, "p", "t");
    if (pr4 != 0) {
        if (pr4 == 1) { return 1; }
        return 0;
    }
    return 0;
}

# Simplify a back-substituted value.  When the solved root rb is a Float,
# the elimination used the numeric fallback, so evaluate values such as
# 2-exp(0.44) to a Float as well; exact roots stay exact.
fn sys_norm_value(v, rb) {
    if (v == 0) {
        return 0;
    }
    let s = solve_simp(v);
    if (s != 0) {
        v = s;
    }
    if (sys_has_float(v) == 1) {
        let f = sys_eval(v, "_na", 0, "_nb", 0);
        if (sys_eval_ok() == 1) {
            let nv = sys_mk_float(f);
            if (nv != 0) {
                return nv;
            }
        }
    }
    return v;
}

fn sys_verify_pair(e1, e2, v1, x1, v2, x2) {
    if (sys_zero_at(e1, v1, x1, v2, x2) == 0) {
        return 0;
    }
    if (sys_zero_at(e2, v1, x1, v2, x2) == 0) {
        return 0;
    }
    return 1;
}

# Solve one univariate residual with the same pipeline as solve_one.
fn solve_univariate(e, v) {
    solve_begin(e);
    let roots = solve_residual(e, v, 0);
    if (roots == 0) {
        let ns = solve_numeric(e, v);
        if (ns == 2) {
            roots = solve_numeric_list();
        } else {
            return 0;
        }
    }
    return solve_sort(solve_filter(roots, e, v));
}

# Solve eq_a for va, substitute the roots into eq_b, then solve for vb.
fn sys_collect_lin(eq_a, eq_b, va, vb, v1, v2, out) {
    let iso = sys_iso(eq_a, va);
    if (iso == 0) {
        return out;
    }
    let sub = sys_subst(eq_b, va, iso);
    if (sub == 0) {
        return out;
    }
    let sub2 = solve_simp(sub);
    if (sub2 != 0) {
        sub = sub2;
    }
    let roots = solve_univariate(sub, vb);
    if (roots == 0) {
        return out;
    }
    let i = 1;
    let rb = sys_list_at(roots, i);
    while (rb != 0) {
        let want = sys_norm_value(sys_subst(iso, vb, rb), rb);
        if (want != 0) {
            let x1 = 0;
            let x2 = 0;
            if (va == v1) {
                x1 = want;
                x2 = rb;
            } else {
                x1 = rb;
                x2 = want;
            }
            if (x1 != 0 && x2 != 0) {
                if (sys_verify_pair(eq_a, eq_b, v1, x1, v2, x2) == 1) {
                    out = sys_add_pair(out, x1, x2);
                }
            }
        }
        i = i + 1;
        rb = sys_list_at(roots, i);
    }
    return out;
}

# General elimination: let the univariate solver isolate va even when the
# equation is nonlinear in va (roots may contain vb symbolically).
fn sys_collect_gen(eq_a, eq_b, va, vb, v1, v2, out) {
    let roots = solve_univariate(eq_a, va);
    if (roots == 0) {
        return out;
    }
    let i = 1;
    let ra = sys_list_at(roots, i);
    while (ra != 0) {
        let sub = sys_subst(eq_b, va, ra);
        if (sub != 0) {
            let sub2 = solve_simp(sub);
            if (sub2 != 0) {
                sub = sub2;
            }
            let rb_roots = solve_univariate(sub, vb);
            if (rb_roots != 0) {
                let j = 1;
                let rb = sys_list_at(rb_roots, j);
                while (rb != 0) {
                    let want = sys_norm_value(sys_subst(ra, vb, rb), rb);
                    if (want != 0) {
                        let x1 = 0;
                        let x2 = 0;
                        if (va == v1) {
                            x1 = want;
                            x2 = rb;
                        } else {
                            x1 = rb;
                            x2 = want;
                        }
                        if (x1 != 0 && x2 != 0) {
                            if (sys_verify_pair(eq_a, eq_b, v1, x1, v2, x2) == 1) {
                                out = sys_add_pair(out, x1, x2);
                            }
                        }
                    }
                    j = j + 1;
                    rb = sys_list_at(rb_roots, j);
                }
            }
        }
        i = i + 1;
        ra = sys_list_at(roots, i);
    }
    return out;
}

fn sys_exact(e1, e2, v1, v2) {
    let out = empty_list();
    out = sys_collect_lin(e1, e2, v1, v2, v1, v2, out);
    out = sys_collect_lin(e1, e2, v2, v1, v1, v2, out);
    out = sys_collect_lin(e2, e1, v1, v2, v1, v2, out);
    out = sys_collect_lin(e2, e1, v2, v1, v1, v2, out);
    out = sys_collect_gen(e1, e2, v1, v2, v1, v2, out);
    out = sys_collect_gen(e1, e2, v2, v1, v1, v2, out);
    out = sys_collect_gen(e2, e1, v1, v2, v1, v2, out);
    out = sys_collect_gen(e2, e1, v2, v1, v1, v2, out);
    return out;
}

# One damped Newton run from (x0,y0); converged roots are appended to out.
fn sys_newton(out, e1, e2, v1, v2, x, y) {
    let it = 0;
    let conv = 0;
    let f1 = 0;
    let f2 = 0;
    while (it < 14 && conv == 0) {
        f1 = sys_eval(e1, v1, x, v2, y);
        let o1 = sys_eval_ok();
        f2 = sys_eval(e2, v1, x, v2, y);
        let o2 = sys_eval_ok();
        if (o1 == 0 || o2 == 0 || sys_is_finite(f1) == 0 || sys_is_finite(f2) == 0) {
            it = 14;
        } else {
            if (sys_abs(f1) + sys_abs(f2) < 1/100000000000) {
                conv = 1;
            } else {
                let hx = 1/1000000;
                let hy = 1/1000000;
                if (sys_abs(x) > 1) {
                    hx = sys_abs(x)/1000000;
                }
                if (sys_abs(y) > 1) {
                    hy = sys_abs(y)/1000000;
                }
                let g1x = sys_eval(e1, v1, x + hx, v2, y);
                let q1 = sys_eval_ok();
                let g1y = sys_eval(e1, v1, x, v2, y + hy);
                let q2 = sys_eval_ok();
                let g2x = sys_eval(e2, v1, x + hx, v2, y);
                let q3 = sys_eval_ok();
                let g2y = sys_eval(e2, v1, x, v2, y + hy);
                let q4 = sys_eval_ok();
                if (q1 == 0 || q2 == 0 || q3 == 0 || q4 == 0 || sys_is_finite(g1x) == 0 || sys_is_finite(g1y) == 0 || sys_is_finite(g2x) == 0 || sys_is_finite(g2y) == 0) {
                    it = 14;
                } else {
                    let j11 = (g1x - f1)/hx;
                    let j12 = (g1y - f1)/hy;
                    let j21 = (g2x - f2)/hx;
                    let j22 = (g2y - f2)/hy;
                    let det = j11*j22 - j12*j21;
                    if (sys_is_finite(det) == 0 || sys_abs(det) < 1/1000000000) {
                        it = 14;
                    } else {
                        let dx = ((0 - f1)*j22 + f2*j12)/det;
                        let dy = ((0 - f2)*j11 + f1*j21)/det;
                        x = x + dx;
                        y = y + dy;
                        if (sys_is_finite(x) == 0 || sys_is_finite(y) == 0 || sys_is_finite(dx) == 0 || sys_is_finite(dy) == 0) {
                            it = 14;
                        } else {
                            if (sys_abs(dx) + sys_abs(dy) < 1/10000000000) {
                                conv = 1;
                            } else {
                                it = it + 1;
                            }
                        }
                    }
                }
            }
        }
    }
    if (conv == 1) {
        f1 = sys_eval(e1, v1, x, v2, y);
        let r1 = sys_eval_ok();
        f2 = sys_eval(e2, v1, x, v2, y);
        let r2 = sys_eval_ok();
        if (r1 == 1 && r2 == 1 && sys_is_finite(f1) == 1 && sys_is_finite(f2) == 1 && sys_is_finite(x) == 1 && sys_is_finite(y) == 1) {
            if (sys_abs(f1) + sys_abs(f2) < 1/10000000) {
                if (sys_abs(x) < 1000000 && sys_abs(y) < 1000000) {
                    let nx = sys_mk_float(x);
                    let ny = sys_mk_float(y);
                    if (nx != 0 && ny != 0) {
                        out = sys_add_pair(out, nx, ny);
                    }
                }
            }
        }
    }
    return out;
}

fn sys_numeric(e1, e2, v1, v2) {
    if (sys_has_trig(e1) == 1 || sys_has_trig(e2) == 1) {
        return 0;
    }
    let out = empty_list();
    let k = 0;
    while (k < 9) {
        let x0 = 0 - 3 + (k % 3) * 3;
        let y0 = 0 - 3 + ((k - (k % 3)) / 3) * 3;
        out = sys_newton(out, e1, e2, v1, v2, x0, y0);
        k = k + 1;
    }
    if (sys_list_at(out, 1) == 0) {
        k = 0;
        while (k < 9) {
            let x0 = 0 - 12 + (k % 3) * 12;
            let y0 = 0 - 12 + ((k - (k % 3)) / 3) * 12;
            out = sys_newton(out, e1, e2, v1, v2, x0, y0);
            k = k + 1;
        }
    }
    return out;
}

fn solve_system_2x2() {
    let e1 = solve_eq(1);
    let e2 = solve_eq(2);
    let v1 = solve_var(1);
    let v2 = solve_var(2);
    let ex = sys_exact(e1, e2, v1, v2);
    if (sys_list_at(ex, 1) != 0) {
        return sys_pairs_result(ex);
    }
    let nu = sys_numeric(e1, e2, v1, v2);
    if (nu == 0) {
        return solve_err("solve 暂不支持该方程组");
    }
    return sys_pairs_result(nu);
}
