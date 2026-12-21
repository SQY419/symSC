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
native is_zero_strong(a);
native sys_nl_op(op, a, b, c);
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
native mkvar(v);
native mkadd(a, b);
native mkmul(a, b);
native mkpow(a, b);
native mkpowexpr(a, b);
native mkneg(a);
native mksqrt(a);
native simp(a);
native iszero(a);
native sign(a);
native nk(a);
native na(a);
native nb(a);
native nnum(a);
native nden(a);
native isone(a);
native sys_check_param(e);
native cs_op(op, a, b, c);
native sx_op(op, a, b, c);
native ntxt(a);
native same(a, b);
native alg_op(op, a, b, c);
native sp_op(op, a, b, c);
native as_op(op, a, b, c);
native la_op(op, a, b, c);
native nt_modmul(a, b, m);

fn empty_list() {
    list_begin();
    return list_end();
}

fn sl_real_sgn(x) {
    if (iszero(x)) { return 0; }
    let s = sign(x);
    if (s != 4) { return s; }
    let es = sl_eval_sgn(x);
    if (es == 1 || es == -1) { return es; }
    if (es == 0 && is_zero_strong(x)) { return 0; }
    return 4;
}

fn sl_norm_rad_root(v) {
    if (v == 0) { return 0; }
    if (sl_tt_has_sym_den(v) == 1 && sl_sys_has_float(v) == 0 && laplace_main(26, v, 0, 0) == 0 && alg_op(62, 1, v, 0) == 0 && sl_ra_has_sqrt(v) == 1) {
        let rv = sl_ra_walk(v);
        if (rv != 0 && rv != v) {
            let sv = solve_simp(rv);
            if (sv != 0) { return sv; }
            return rv;
        }
    }
    return v;
}

fn sl_norm_rad_list(roots) {
    if (roots == 0 || nk(roots) != K_LIST) { return roots; }
    let n = sys_nl_op(7, roots, 0, 0);
    if (n == 0) { return roots; }
    sx_op(4, 15, 0, 0);
    let i = 1;
    while (i <= n) {
        sx_op(4, 16, sl_norm_rad_root(sys_list_at(roots, i)), 0);
        i = i + 1;
    }
    return sx_op(4, 17, 0, 0);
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

fn quadratic_d(a, b, c, disc) {
    let s = sl_real_sgn(disc);
    if (s == -1) {
        return empty_list();
    }
    let den = mkmul(mknum(2, 1), a);
    let invd = mkpow(den, -1);
    let c0 = 0;
    if (nk(a) == K_NUM) {
        c0 = mkmul(mkneg(b), invd);
    } else {
        c0 = solve_simp(mkmul(mkneg(b), invd));
    }
    if (s == 0) {
        list_begin();
        list_add(c0);
        return list_end();
    }
    let sq = 0;
    let fast_rad = 0;
    if (nk(a) == K_NUM && sys_nl_op(12, disc, 0, 0) == 1) {
        sq = mkmul(mksqrt(disc), invd);
        fast_rad = 1;
    } else {
        sq = solve_simp(mkmul(mksqrt(disc), invd));
    }
    let r1 = 0;
    let r2 = 0;
    if (fast_rad == 1) {
        r1 = mkadd(c0, mkneg(sq));
        r2 = mkadd(c0, sq);
    } else {
        if (nk(a) == K_NUM) {
            r1 = simp(mkadd(c0, mkneg(sq)));
            r2 = simp(mkadd(c0, sq));
        } else {
            r1 = solve_simp(mkadd(c0, mkneg(sq)));
            r2 = solve_simp(mkadd(c0, sq));
        }
    }
    list_begin();
    list_add(r1);
    list_add(r2);
    return list_end();
}

fn quadratic(a, b, c) {
    if ((nk(a) == K_NUM && nnum(a) < 0) || (nk(a) != K_NUM && sl_real_sgn(a) == -1)) {
        a = mkneg(a);
        b = mkneg(b);
        c = mkneg(c);
    }
    let disc = solve_simp(mkadd(mkpow(b, 2), mkneg(mkmul(mknum(4, 1), mkmul(a, c)))));
    return quadratic_d(a, b, c, disc);
}

fn radical_roots(a, b, n) {
    let rhs = solve_simp(mkmul(mkneg(b), mkpow(a, -1)));
    let s = sl_real_sgn(rhs);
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

fn solve_poly_high(d) {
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
    if (d >= 4 && d % 2 == 0) {
        let m = d / 2;
        let comp_ok = 1;
        k = 1;
        while (k < d) {
            if (k != m && !iszero(poly_coef(k))) {
                comp_ok = 0;
            }
            k = k + 1;
        }
        if (comp_ok == 1) {
            let ca = poly_coef(d);
            let cb = poly_coef(m);
            let cc = poly_coef(0);
            let us = quadratic(ca, cb, cc);
            if (us == 0) { return 0; }
            let nu = sys_nl_op(7, us, 0, 0);
            let out = empty_list();
            let ui = 1;
            while (ui <= nu) {
                let uval = sys_list_at(us, ui);
                let rr = radical_roots(mknum(1, 1), mkneg(uval), m);
                if (rr != 0) { out = solve_merge(out, rr); }
                ui = ui + 1;
            }
            return out;
        }
    }
    if (d == 4) {
        let c4 = poly_coef(4);
        let c3 = poly_coef(3);
        let c2 = poly_coef(2);
        let c1 = poly_coef(1);
        let c0 = poly_coef(0);
        if (!iszero(c3)) {
            let h = solve_simp(mkmul(mkneg(c3), mkpow(mkmul(mknum(4, 1), c4), -1)));
            let h2 = mkmul(h, h);
            let h3 = mkmul(h2, h);
            let q1_raw = mkadd(mkadd(mkmul(mkmul(mknum(4, 1), c4), h3), mkmul(mkmul(mknum(3, 1), c3), h2)), mkadd(mkmul(mkmul(mknum(2, 1), c2), h), c1));
            let q1 = solve_simp(q1_raw);
            if (q1 != 0 && (iszero(q1) || is_zero_strong(q1))) {
                let h4 = mkmul(h2, h2);
                let q2 = solve_simp(mkadd(mkadd(mkmul(mkmul(mknum(6, 1), c4), h2), mkmul(mkmul(mknum(3, 1), c3), h)), c2));
                let q0 = solve_simp(mkadd(mkadd(mkadd(mkmul(c4, h4), mkmul(c3, h3)), mkmul(c2, h2)), mkadd(mkmul(c1, h), c0)));
                let us2 = quadratic(c4, q2, q0);
                if (us2 == 0) { return 0; }
                let nu2 = sys_nl_op(7, us2, 0, 0);
                let out2 = empty_list();
                let j2 = 1;
                while (j2 <= nu2) {
                    let uv2 = sys_list_at(us2, j2);
                    let y_roots = radical_roots(mknum(1, 1), mkneg(uv2), 2);
                    let ny = sys_nl_op(7, y_roots, 0, 0);
                    let ky = 1;
                    while (ky <= ny) {
                        let xr = solve_simp(mkadd(sys_list_at(y_roots, ky), h));
                        list_begin();
                        list_add(xr);
                        out2 = solve_merge(out2, list_end());
                        ky = ky + 1;
                    }
                    j2 = j2 + 1;
                }
                return out2;
            }
            if (!iszero(c0) && !iszero(c1)) {
                let pchk = solve_simp(mkadd(mkmul(mkpow(c3, 2), c0), mkneg(mkmul(mkpow(c1, 2), c4))));
                if (pchk != 0 && (iszero(pchk) || is_zero_strong(pchk))) {
                    let lam = solve_simp(mkmul(c1, mkpow(c3, -1)));
                    let c2_adj = solve_simp(mkadd(c2, mkneg(mkmul(mkmul(mknum(2, 1), lam), c4))));
                    let us3 = quadratic(c4, c3, c2_adj);
                    if (us3 == 0) { return 0; }
                    let nu3 = sys_nl_op(7, us3, 0, 0);
                    let out3 = empty_list();
                    let j3 = 1;
                    while (j3 <= nu3) {
                        let uv3 = sys_list_at(us3, j3);
                        let xr3 = quadratic(mknum(1, 1), mkneg(uv3), lam);
                        if (xr3 != 0) { out3 = solve_merge(out3, xr3); }
                        j3 = j3 + 1;
                    }
                    return out3;
                }
            }
        }
    }
    if (d >= 3) {
        let ro_res = sl_solve_poly_high_rootof(d);
        if (ro_res != 0) { return ro_res; }
    }
    return solve_unsupported();
}

fn sl_solve_poly_high_rootof(d) {
    let i = 0;
    while (i <= d) {
        let ci = poly_coef(i);
        if (ci == 0 || nt_modmul(ci, 0, -10) == 0) {
            return 0;
        }
        nt_modmul(0, 0, -11);
        nt_modmul(0, 0, -11);
        i = i + 1;
    }
    alg_op(8, 1, K_VEC, 0);
    i = 0;
    while (i <= d) {
        alg_op(8, 2, poly_coef(i), 0);
        i = i + 1;
    }
    let vcoef = alg_op(8, 3, 0, 0);
    if (vcoef == 0) { return 0; }
    list_begin();
    let k = 1;
    while (k <= d) {
        let rk = sl_ro_make(vcoef, mknum(k, 1));
        if (rk == 0) {
            alg_op(8, 5, 0, 0);
            return 0;
        }
        if (cs_op(3, 1, rk, 0) == 1) {
            k = d + 1;
        } else {
            list_add(rk);
            k = k + 1;
        }
    }
    return solve_sort(list_end());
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
    return solve_poly_high(d);
}

fn solve_poly(e, v) {
    solve_poly_reset();
    let ok0 = poly_prep(e, v);
    if (ok0 == 1) {
        let d0 = poly_deg();
        if (d0 == 0) {
            let c00 = simp(poly_coef(0));
            if (iszero(c00)) {
                return solve_err("solve 方程有无穷多解");
            }
            return empty_list();
        }
        if (d0 == 1) {
            return linear(poly_coef(1), poly_coef(0));
        }
        if (d0 == 2) {
            let qa = poly_coef(2);
            let qb = poly_coef(1);
            let qc = poly_coef(0);
            if ((nk(qa) == K_NUM && nnum(qa) < 0) || (nk(qa) != K_NUM && sl_real_sgn(qa) == -1)) {
                qa = mkneg(qa);
                qb = mkneg(qb);
                qc = mkneg(qc);
            }
            let disc = solve_simp(mkadd(mkpow(qb, 2), mkneg(mkmul(mknum(4, 1), mkmul(qa, qc)))));
            if (sys_nl_op(15, disc, 0, 0) == 0) {
                return quadratic_d(qa, qb, qc, disc);
            }
        }
    }
    let fp = solve_factor_prep(e, v);
    if (fp == 1) {
        let nf = solve_factor_count();
        if (nf > 0) {
            list_begin();
            let fi = 1;
            while (fi <= nf) {
                list_add(solve_factor(fi));
                fi = fi + 1;
            }
            let flist = list_end();
            let roots = empty_list();
            let i = 1;
            while (i <= nf) {
                let r = factor_roots(sys_list_at(flist, i), v);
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
    return solve_poly_high(d);
}

fn solve_residual(e, v, depth) {
    if (depth > 8) {
        return solve_unsupported();
    }
    let st = sl_solve_prep(e, v, depth);
    if (st == 0) {
        return solve_unsupported();
    }
    if (st == 1) {
        let r = solve_poly(solve_poly_expr(), v);
        if (r == 0) {
            return 0;
        }
        if (solve_atom_count() > 0) {
            r = sl_solve_atom_subst(r);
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
            inv = sl_solve_invert_one(u, solve_uval(), v, depth);
        } else {
            let ru = solve_ru();
            let ur = solve_residual(ru, "_su", depth + 1);
            if (ur == 0) {
                return 0;
            }
            inv = sl_solve_invert_list(u, ur, v, depth);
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

fn sl_flatten_1d_vecs(res) {
    let n = sys_nl_op(7, res, 0, 0);
    list_begin();
    let i = 1;
    while (i <= n) {
        let vi = sys_list_at(res, i);
        if (nk(vi) == K_LIST) {
            list_add(sys_list_at(vi, 1));
        } else {
            list_add(vi);
        }
        i = i + 1;
    }
    return solve_sort(list_end());
}

fn sl_find_step_node(n, v) {
    if (n == 0 || sl_sx_count_var(n, v) == 0) { return 0; }
    let k = nk(n);
    if (k == K_UNKNOWN) {
        let nm = ntxt(n);
        if (nm == "floor" || nm == "ceil") { return n; }
    }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_PSI) {
        let r = sl_find_step_node(na(n), v);
        if (r != 0) { return r; }
        return sl_find_step_node(nb(n), v);
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_UNKNOWN) {
        return sl_find_step_node(na(n), v);
    }
    return 0;
}

fn sl_solve_step_eq(e, v) {
    let fn_nd = sl_find_step_node(e, v);
    if (fn_nd == 0) { return 0; }
    let er = sl_sx_replace(e, fn_nd, mkvar("_su"));
    if (er == 0 || sl_sx_count_var(er, v) != 0) { return 0; }
    let er2 = sx_op(1, 12, er, 0);
    if (er2 != 0) { er = er2; }
    if (sl_sx_linear_u(er, "_su") != 1) { return 0; }
    let ca = sx_op(1, 6, 1, 0);
    let cb = sx_op(1, 6, 2, 0);
    if (ca == 0 || iszero(ca) || sl_sx_count_var(ca, v) != 0 || sl_sx_count_var(cb, v) != 0) { return 0; }
    let c = solve_simp(mkmul(mkneg(cb), mkpow(ca, -1)));
    if (c == 0 || as_op(18, 22, c, 0) == 0) { return 0; }
    if (as_op(18, 12, c, 0) == 0) {
        return empty_list();
    }
    let u = na(fn_nd);
    let nm = ntxt(fn_nd);
    let cnd = 0;
    if (nm == "floor") {
        let c1 = as_op(11, c, u, 3);
        let c2 = as_op(11, u, mkadd(c, mknum(1, 1)), 0);
        cnd = as_op(11, c1, c2, 6);
    } else {
        let c1 = as_op(11, mkadd(c, mknum(-1, 1)), u, 0);
        let c2 = as_op(11, u, c, 3);
        cnd = as_op(11, c1, c2, 6);
    }
    let f_iv = sl_iq_solve_node(cnd, v, 0);
    if (f_iv == 0) {
        la_op(21, 0, 0, 0);
        return 0;
    }
    let cnt = as_op(1, 3, f_iv, 0);
    list_begin();
    let k = 1;
    while (k <= cnt) {
        list_add(sl_iq_seg_ast(v, as_op(2, f_iv, k, 1), as_op(2, f_iv, k, 2), as_op(2, f_iv, k, 3), as_op(2, f_iv, k, 4), as_op(2, f_iv, k, 5), as_op(2, f_iv, k, 6)));
        k = k + 1;
    }
    let out = list_end();
    as_op(1, 2, 0, 0);
    return out;
}

fn sl_poly_real_csolve(e, v) {
    if (cs_op(3, 1, e, 0) == 1) { return 0; }
    let deg = sp_op(5, e, v, -1);
    if (deg < 3 || deg > 16) { return 0; }
    let cr = csolve(e, v);
    la_op(21, 0, 0, 0);
    if (cr == 0 || nk(cr) != K_LIST) { return 0; }
    let n = sys_nl_op(7, cr, 0, 0);
    list_begin();
    let i = 1;
    while (i <= n) {
        let ri = sys_list_at(cr, i);
        if (ri != 0 && cs_op(3, 1, ri, 0) == 0) {
            list_add(ri);
        }
        i = i + 1;
    }
    return solve_sort(list_end());
}

fn sl_pick_poly_or_num_roots(e, v, r_num) {
    let r_cs = sl_poly_real_csolve(e, v);
    if (r_cs == 0) { return r_num; }
    if (r_num == 0) { return r_cs; }
    let cnt_num = sys_nl_op(7, r_num, 0, 0);
    let cnt_cs = sys_nl_op(7, r_cs, 0, 0);
    if (cnt_cs > cnt_num) { return r_cs; }
    let i = 1;
    while (i <= cnt_cs) {
        let fv = sx_op(3, 1, sys_list_at(r_cs, i), 0);
        if (sx_op(3, 2, 0, 0) == 1 && sl_sx_abs(fv) > 99) {
            return r_cs;
        }
        i = i + 1;
    }
    return r_num;
}

fn solve_one() {
    let e = solve_eq(1);
    let v = solve_var(1);
    if (cs_op(3, 1, e, 0) == 1) {
        if (sl_cx_pair(e) == 1) {
            let re_e = solve_simp(alg_op(61, 1, 0, 0));
            let im_e = solve_simp(alg_op(61, 2, 0, 0));
            if (re_e != 0 && im_e != 0 && cs_op(3, 1, re_e, 0) == 0 && cs_op(3, 1, im_e, 0) == 0) {
                let zr = is_zero_strong(re_e);
                let zi = is_zero_strong(im_e);
                if (zr == 1 && zi == 1) {
                    return solve_err("solve 方程有无穷多解");
                }
                if (zr == 1) {
                    e = im_e;
                } else {
                    if (zi == 1) {
                        e = re_e;
                    } else {
                        list_begin();
                        list_add(re_e);
                        list_add(im_e);
                        let ceqs = list_end();
                        list_begin();
                        list_add(mkvar(v));
                        let cvars = list_end();
                        let cres = solve_nl_sys(ceqs, cvars, 0);
                        if (cres != 0) {
                            return sl_flatten_1d_vecs(cres);
                        }
                        return solve_err("solve 暂不支持该方程");
                    }
                }
            }
        }
    }
    solve_begin(e);
    let roots = solve_residual(e, v, 0);
    let used_num = 0;
    if (roots == 0) {
        if (laplace_main(15, e, 6, 0) == 1) {
            let st_res = sl_solve_step_eq(e, v);
            if (st_res != 0) { return st_res; }
        }
        let ns = solve_numeric(e, v);
        let r_num = 0;
        if (ns == 2) { r_num = solve_numeric_list(); }
        else { if (ns == 1) { r_num = empty_list(); } }
        roots = sl_pick_poly_or_num_roots(e, v, r_num);
        if (roots != 0 && sys_nl_op(7, roots, 0, 0) > 0) {
            used_num = 1;
        } else {
            return solve_err("solve 暂不支持该方程");
        }
    }
    if (used_num == 0 && sys_nl_op(12, e, 0, 0) == 1) {
        return solve_sort(sl_norm_rad_list(roots));
    }
    return solve_sort(sl_norm_rad_list(sl_solve_filter(roots, e, v)));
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
        while (p <= n && is_zero_strong(sys_get(p, c))) {
            p = p + 1;
        }
        if (p <= n) {
            if (p != r) {
                let js = c;
                while (js <= m) {
                    let tmp = sys_get(r, js);
                    sys_set(r, js, sys_get(p, js));
                    sys_set(p, js, tmp);
                    js = js + 1;
                }
                let tr = sys_rhs(r);
                sys_set_rhs(r, sys_rhs(p));
                sys_set_rhs(p, tr);
            }
            let pivot = sys_get(r, c);
            sys_set(r, c, mknum(1, 1));
            let j = c + 1;
            while (j <= m) {
                sys_set(r, j, solve_simp(divq(sys_get(r, j), pivot)));
                j = j + 1;
            }
            sys_set_rhs(r, solve_simp(divq(sys_rhs(r), pivot)));
            sys_nl_op(20, 15, r, c);
            let ri = 1;
            while (ri <= n) {
                if (ri != r && !is_zero_strong(sys_get(ri, c))) {
                    let f = sys_get(ri, c);
                    sys_set(ri, c, mknum(0, 1));
                    let jc = c + 1;
                    while (jc <= m) {
                        sys_set(ri, jc, solve_simp(mkadd(sys_get(ri, jc), mkneg(mkmul(f, sys_get(r, jc))))));
                        jc = jc + 1;
                    }
                    sys_set_rhs(ri, solve_simp(mkadd(sys_rhs(ri), mkneg(mkmul(f, sys_rhs(r))))));
                }
                ri = ri + 1;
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
            if (!is_zero_strong(sys_get(i, j))) {
                nz = 1;
            }
            j = j + 1;
        }
        if (nz == 0 && !is_zero_strong(sys_rhs(i))) {
            return empty_list();
        }
        i = i + 1;
    }
    if (rank < m) {
        return solve_err("solve 方程组有无穷多解");
    }

    i = 1;
    while (i <= rank) {
        let pc = sys_nl_op(20, 16, i, 0);
        sys_x_set(pc, solve_simp(sys_rhs(i)));
        i = i + 1;
    }

    list_begin();
    i = 1;
    while (i <= m) {
        list_add(sys_x_get(i));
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
    if (iszero(sd) || is_zero_strong(sd)) {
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
    let cp = sl_sys_check_param(sd);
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
    if (rb == 0) {
        let fv = sys_nl_op(16, v, 0, 0);
        if (fv != 0) {
            return fv;
        }
    }
    if (sl_tt_has_sym_den(v) == 1 && sl_sys_has_float(v) == 0 && laplace_main(26, v, 0, 0) == 0 && alg_op(62, 1, v, 0) == 0 && sl_ra_has_sqrt(v) == 1) {
        let rv0 = sl_ra_walk(v);
        if (rv0 != 0) {
            v = rv0;
        }
    }
    let s = solve_simp(v);
    if (s != 0) {
        v = s;
    }
    if (sl_sys_has_float(v) == 1) {
        let f = sys_eval(v, "_na", 0, "_nb", 0);
        if (sys_eval_ok() == 1) {
            let nv = sys_mk_float(f);
            if (nv != 0) {
                return nv;
            }
        }
    }
    return sl_norm_rad_root(v);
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
    let hf = sl_sys_has_float(e);
    if (hf == 1 && sys_nl_op(14, e, v, 0) == 1) {
        let ns0 = solve_numeric(e, v);
        if (ns0 == 2) {
            return solve_sort(solve_numeric_list());
        }
        return empty_list();
    }
    if (hf == 0 && sys_nl_op(12, e, 0, 0) == 1) {
        let pr = solve_poly(e, v);
        if (pr != 0) {
            return solve_sort(sl_norm_rad_list(pr));
        }
    }
    solve_begin(e);
    let roots = solve_residual(e, v, 0);
    let used_num = 0;
    if (roots == 0) {
        let ns = solve_numeric(e, v);
        let r_num = 0;
        if (ns == 2) { r_num = solve_numeric_list(); }
        else { if (ns == 1) { r_num = empty_list(); } }
        roots = sl_pick_poly_or_num_roots(e, v, r_num);
        if (roots != 0 && sys_nl_op(7, roots, 0, 0) > 0) {
            used_num = 1;
        } else {
            return 0;
        }
    }
    if (used_num == 0 && sys_nl_op(12, e, 0, 0) == 1) {
        return solve_sort(sl_norm_rad_list(roots));
    }
    return solve_sort(sl_norm_rad_list(sl_solve_filter(roots, e, v)));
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
    if (sl_defint_has_trig(e1) == 1 || sl_defint_has_trig(e2) == 1) {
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

# ---- Hybrid layered multivariate nonlinear solver (2..4 variables) ----------

fn sys_vec_same(va, vb) {
    let n = sys_nl_op(7, va, 0, 0);
    if (n != sys_nl_op(7, vb, 0, 0)) { return 0; }
    let i = 1;
    while (i <= n) {
        if (sys_close(sys_list_at(va, i), sys_list_at(vb, i)) == 0) {
            return 0;
        }
        i = i + 1;
    }
    return 1;
}

fn sys_push_vec(out, vec) {
    let n = sys_nl_op(7, out, 0, 0);
    list_begin();
    let i = 1;
    while (i <= n) {
        list_add(sys_list_at(out, i));
        i = i + 1;
    }
    list_add(vec);
    return list_end();
}

fn sys_add_vec(out, vec) {
    let n = sys_nl_op(7, out, 0, 0);
    let i = 1;
    while (i <= n) {
        if (sys_vec_same(sys_list_at(out, i), vec) == 1) {
            return out;
        }
        i = i + 1;
    }
    list_begin();
    i = 1;
    while (i <= n) {
        list_add(sys_list_at(out, i));
        i = i + 1;
    }
    list_add(vec);
    return list_end();
}

fn sys_zero_expr(sd) {
    if (sd == 0 || nk(sd) == K_UN) { return 0; }
    if (iszero(sd) || is_zero_strong(sd)) { return 1; }
    let sg = sign(sd);
    if (sg == 1 || sg == -1) { return 0; }
    let f = sys_eval(sd, "_sa", 0, "_sb", 0);
    if (sys_eval_ok() == 1) {
        if (sys_is_finite(f) == 1 && sys_abs(f) < 1/1000000) { return 1; }
        return 0;
    }
    let cp = sl_sys_check_param(sd);
    if (cp == 1) { return 1; }
    if (cp == -1) { return 0; }
    return 0;
}

fn sys_verify_vec_gb(eqs, vars, vec) {
    let ne = sys_nl_op(7, eqs, 0, 0);
    let nv = sys_nl_op(7, vars, 0, 0);
    let has_f = 0;
    let k = 1;
    while (k <= nv) {
        if (sl_sys_has_float(sys_list_at(vec, k)) == 1) { has_f = 1; }
        k = k + 1;
    }
    if (has_f == 0) {
        return sys_verify_vec(eqs, vars, vec);
    }
    let i = 1;
    while (i <= ne) {
        let r = sys_list_at(eqs, i);
        let j = 1;
        while (j <= nv) {
            let vn = sys_nl_op(9, sys_list_at(vars, j), 0, 0);
            r = sys_subst(r, vn, sys_list_at(vec, j));
            if (r == 0) { return 0; }
            j = j + 1;
        }
        if (sys_nl_op(13, r, 0, 0) == 0) { return 0; }
        i = i + 1;
    }
    return 1;
}

fn sys_verify_vec(eqs, vars, vec) {
    let ne = sys_nl_op(7, eqs, 0, 0);
    let nv = sys_nl_op(7, vars, 0, 0);
    let i = 1;
    while (i <= ne) {
        let r = sys_list_at(eqs, i);
        let j = 1;
        while (j <= nv) {
            let vn = sys_nl_op(9, sys_list_at(vars, j), 0, 0);
            r = sys_subst(r, vn, sys_list_at(vec, j));
            if (r == 0) { return 0; }
            j = j + 1;
        }
        let sd = solve_simp(r);
        if (sys_zero_expr(sd) == 0) { return 0; }
        i = i + 1;
    }
    return 1;
}

fn sys_insert_at(vec, pos, val) {
    let n = sys_nl_op(7, vec, 0, 0);
    list_begin();
    let i = 1;
    while (i <= n + 1) {
        if (i < pos) { list_add(sys_list_at(vec, i)); }
        else {
            if (i == pos) { list_add(val); }
            else { list_add(sys_list_at(vec, i - 1)); }
        }
        i = i + 1;
    }
    return list_end();
}

fn sys_drop_at(lst, pos) {
    let n = sys_nl_op(7, lst, 0, 0);
    list_begin();
    let i = 1;
    while (i <= n) {
        if (i != pos) { list_add(sys_list_at(lst, i)); }
        i = i + 1;
    }
    return list_end();
}

fn sys_subst_list(eqs, skip_i, vn, repl) {
    let ne = sys_nl_op(7, eqs, 0, 0);
    list_begin();
    let i = 1;
    while (i <= ne) {
        if (i != skip_i) {
            let s = sys_subst(sys_list_at(eqs, i), vn, repl);
            if (s == 0) { return 0; }
            let s2 = solve_simp(s);
            if (s2 != 0) { s = s2; }
            if (!iszero(s)) {
                if (sys_nl_op(12, s, 0, 0) == 1 || !is_zero_strong(s)) {
                    list_add(s);
                }
            }
        }
        i = i + 1;
    }
    return list_end();
}

fn sys_eval_back(expr, sub_vars, sv) {
    let cur = expr;
    let nv = sys_nl_op(7, sub_vars, 0, 0);
    let has_f = 0;
    let j = 1;
    while (j <= nv) {
        let vn = sys_nl_op(9, sys_list_at(sub_vars, j), 0, 0);
        let rv = sys_list_at(sv, j);
        if (sl_sys_has_float(rv) == 1) { has_f = 1; }
        cur = sys_subst(cur, vn, rv);
        if (cur == 0) { return 0; }
        j = j + 1;
    }
    return sys_norm_value(cur, has_f);
}

fn sys_lin_complete(eq_a, va, vb) {
    let er = sx_op(1, 12, eq_a, 0);
    if (er == 0) { er = eq_a; }
    if (sl_sx_linear_u(er, va) != 1) { return 0; }
    let r0 = sys_subst(er, va, mknum(0, 1));
    if (r0 == 0) { return 0; }
    let s0 = solve_simp(r0);
    if (s0 != 0) { r0 = s0; }
    if (sl_sx_count_var(r0, vb) == 0 && !iszero(r0) && !is_zero_strong(r0)) {
        return 1;
    }
    return 0;
}

# Layer 2: symmetric bivariate Sylvester resultant elimination (2x2 polynomial)
fn sys_layer2_sylvester(e1, e2, v1, v2) {
    if (sl_sys_has_float(e1) == 1 || sl_sys_has_float(e2) == 1) {
        return 0;
    }
    let res = sys_nl_op(4, e1, e2, v2);
    if (res == 0) {
        return 0;
    }
    if (iszero(res) || is_zero_strong(res)) {
        return -1;
    }
    let r1s = solve_univariate(res, v1);
    if (r1s == 0) {
        return 0;
    }
    let out = empty_list();
    let i = 1;
    let x1 = sys_list_at(r1s, i);
    while (x1 != 0) {
        let s1 = sys_subst(e1, v1, x1);
        let s2 = sys_subst(e2, v1, x1);
        if (s1 != 0 && s2 != 0) {
            let s1s = solve_simp(s1);
            if (s1s != 0) { s1 = s1s; }
            let s2s = solve_simp(s2);
            if (s2s != 0) { s2 = s2s; }
            let pick = s1;
            if (iszero(s1) || is_zero_strong(s1) || sys_nl_op(6, s1, v2, 0) == 0) {
                pick = s2;
            }
            if (pick != 0 && sys_nl_op(6, pick, v2, 0) == 1) {
                let r2s = solve_univariate(pick, v2);
                if (r2s != 0) {
                    let j = 1;
                    let x2 = sys_list_at(r2s, j);
                    while (x2 != 0) {
                        let nx2 = sys_norm_value(x2, x1);
                        if (nx2 != 0 && sys_verify_pair(e1, e2, v1, x1, v2, nx2) == 1) {
                            out = sys_add_pair(out, x1, nx2);
                        }
                        j = j + 1;
                        x2 = sys_list_at(r2s, j);
                    }
                }
            }
        }
        i = i + 1;
        x1 = sys_list_at(r1s, i);
    }
    return out;
}

# Factor univariate elimination polynomial and solve each factor individually so
# rational/quadratic factors keep exact symbolic roots alongside irreducible higher-degree ones.
fn solve_univariate_gb(poly, var) {
    solve_poly_reset();
    if (solve_factor_prep(poly, var) == 1) {
        let nf = solve_factor_count();
        if (nf > 1) {
            list_begin();
            let fi = 1;
            while (fi <= nf) {
                list_add(solve_factor(fi));
                fi = fi + 1;
            }
            let flist = list_end();
            let merged = 0;
            fi = 1;
            while (fi <= nf) {
                let fac = sys_list_at(flist, fi);
                let rf = solve_univariate(fac, var);
                if (rf != 0) {
                    merged = solve_merge(merged, rf);
                }
                fi = fi + 1;
            }
            if (merged == 0) { return empty_list(); }
            return solve_sort(merged);
        }
    }
    return solve_univariate(poly, var);
}

fn sys_filter_2d(cands, eqs, vars) {
    if (cands == 0) { return 0; }
    if (sys_nl_op(7, eqs, 0, 0) <= 2) { return cands; }
    let out = empty_list();
    let cn = sys_nl_op(7, cands, 0, 0);
    let ci = 1;
    while (ci <= cn) {
        let vec = sys_list_at(cands, ci);
        if (sys_verify_vec(eqs, vars, vec) == 1) {
            out = sys_add_vec(out, vec);
        }
        ci = ci + 1;
    }
    return out;
}

# Recursive hybrid layered solver for multivariate systems (returns list of vectors, or 0 on unsupported)
fn solve_nl_sys(eqs, vars, depth) {
    if (depth > 16) { return 0; }
    let ne = sys_nl_op(7, eqs, 0, 0);
    let nv = sys_nl_op(7, vars, 0, 0);
    if (nv == 0 || ne == 0) { return 0; }
    if (nv == 1) {
        let v1 = sys_nl_op(9, sys_list_at(vars, 1), 0, 0);
        let ei = 1;
        let best_e = 0;
        let best_deg = 999999;
        let fb_e = 0;
        while (ei <= ne) {
            let ce = sys_list_at(eqs, ei);
            if (sys_nl_op(6, ce, v1, 0) == 1) {
                if (fb_e == 0) { fb_e = ce; }
                let dg = sp_op(5, ce, v1, -1);
                if (dg >= 1 && dg < best_deg) {
                    best_deg = dg;
                    best_e = ce;
                }
            } else {
                if (sys_zero_expr(ce) == 0) { return empty_list(); }
            }
            ei = ei + 1;
        }
        let target = best_e;
        if (target == 0) { target = fb_e; }
        if (target == 0) { return 0; }
        let roots = solve_univariate(target, v1);
        if (roots == 0 && fb_e != 0 && fb_e != target) {
            roots = solve_univariate(fb_e, v1);
            target = fb_e;
        }
        if (roots == 0) { return 0; }
        let out1 = empty_list();
        let ri = 1;
        let rv = sys_list_at(roots, ri);
        let fast_uniq = (ne == 1 && sl_sys_has_float(target) == 0);
        while (rv != 0) {
            list_begin();
            list_add(rv);
            let vec1 = list_end();
            if (fast_uniq) {
                out1 = sys_push_vec(out1, vec1);
            } else {
                if (ne == 1 || sys_verify_vec(eqs, vars, vec1) == 1) {
                    out1 = sys_add_vec(out1, vec1);
                }
            }
            ri = ri + 1;
            rv = sys_list_at(roots, ri);
        }
        return out1;
    }

    # Layer 1: order-independent linear-first elimination (Tier 1 > Tier 2 > Tier 3)
    let best_tier = 99;
    let best_j = 99;
    let best_i = 0;
    let best_iso = 0;
    let i = 1;
    while (i <= ne) {
        let eq = sys_list_at(eqs, i);
        let j = 1;
        while (j <= nv && !(best_tier == 1 && j > best_j)) {
            let vn = sys_nl_op(9, sys_list_at(vars, j), 0, 0);
            let tr = sys_nl_op(1, eq, vn, vars);
            if (tr > 0) {
                let iso = sys_nl_op(2, 0, 0, 0);
                let take = 0;
                if (tr < best_tier) {
                    take = 1;
                } else {
                    if (tr == best_tier) {
                        if (tr <= 2) {
                            # Polynomial tiers: strictly order-independent tie-break (var_idx, nd_sig)
                            if (j < best_j) { take = 1; }
                            else {
                                if (j == best_j && sys_nl_op(3, iso, best_iso, 0) == 1) { take = 1; }
                            }
                        }
                        # Tier 3 (transcendental): keep first occurrence for baseline compatibility
                    }
                }
                if (take == 1) {
                    best_tier = tr;
                    best_j = j;
                    best_i = i;
                    best_iso = iso;
                }
            }
            j = j + 1;
        }
        i = i + 1;
    }
    if (best_i > 0) {
        let bvn = sys_nl_op(9, sys_list_at(vars, best_j), 0, 0);
        let sub_eqs = sys_subst_list(eqs, best_i, bvn, best_iso);
        if (sub_eqs != 0 && sys_nl_op(7, sub_eqs, 0, 0) > 0) {
            let sub_vars = sys_drop_at(vars, best_j);
            let sub_sols = solve_nl_sys(sub_eqs, sub_vars, depth + 1);
            if (sub_sols != 0) {
                let all_poly = 0;
                if (best_tier == 1) {
                    all_poly = sys_nl_op(10, eqs, 0, 0);
                }
                let out_l1 = empty_list();
                let sn = sys_nl_op(7, sub_sols, 0, 0);
                let si = 1;
                while (si <= sn) {
                    let sv = sys_list_at(sub_sols, si);
                    let val_j = sys_eval_back(best_iso, sub_vars, sv);
                    if (val_j != 0) {
                        let full = sys_insert_at(sv, best_j, val_j);
                        if (all_poly == 1) {
                            out_l1 = sys_push_vec(out_l1, full);
                        } else {
                            if (sys_verify_vec(eqs, vars, full) == 1) {
                                out_l1 = sys_add_vec(out_l1, full);
                            }
                        }
                    }
                    si = si + 1;
                }
                # Tier 1 polynomial rational-const elimination is 100% equivalence-preserving:
                # return immediately and NEVER run reverse nonlinear radical sys_collect_gen!
                if (best_tier == 1 || sys_nl_op(7, out_l1, 0, 0) > 0) {
                    return out_l1;
                }
            }
        }
    }

    # Layer 2 (parametric 2x2 polynomial) + baseline-compatible 2x2 nonlinear handling
    if (ne >= 2 && nv == 2) {
        let e1 = sys_list_at(eqs, 1);
        let e2 = sys_list_at(eqs, 2);
        if (sl_sys_has_float(e1) == 0 && sl_sys_has_float(e2) == 0) {
            let v1 = sys_nl_op(9, sys_list_at(vars, 1), 0, 0);
            let v2 = sys_nl_op(9, sys_list_at(vars, 2), 0, 0);
            let has_p = sys_nl_op(8, eqs, vars, 0);
            if (has_p == 1) {
                let syl_p = sys_layer2_sylvester(e1, e2, v1, v2);
                if (syl_p == -1) { return 0; }
                if (syl_p != 0) {
                    return sys_filter_2d(syl_p, eqs, vars);
                }
            } else {
                let out_g = empty_list();
                let done_lin = 0;
                out_g = sys_collect_lin(e1, e2, v1, v2, v1, v2, out_g);
                if (sys_nl_op(7, out_g, 0, 0) > 0 && sys_lin_complete(e1, v1, v2) == 1) { done_lin = 1; }
                if (done_lin == 0) {
                    out_g = sys_collect_lin(e1, e2, v2, v1, v1, v2, out_g);
                    if (sys_nl_op(7, out_g, 0, 0) > 0 && sys_lin_complete(e1, v2, v1) == 1) { done_lin = 1; }
                }
                if (done_lin == 0) {
                    out_g = sys_collect_lin(e2, e1, v1, v2, v1, v2, out_g);
                    if (sys_nl_op(7, out_g, 0, 0) > 0 && sys_lin_complete(e2, v1, v2) == 1) { done_lin = 1; }
                }
                if (done_lin == 0) {
                    out_g = sys_collect_lin(e2, e1, v2, v1, v1, v2, out_g);
                    if (sys_nl_op(7, out_g, 0, 0) > 0 && sys_lin_complete(e2, v2, v1) == 1) { done_lin = 1; }
                }
                if (done_lin == 0) {
                    if (sys_lin_complete(e1, v1, v2) == 1) {
                        out_g = sys_collect_gen(e1, e2, v1, v2, v1, v2, out_g);
                        if (sys_nl_op(7, out_g, 0, 0) > 0) { done_lin = 1; }
                    }
                    if (done_lin == 0 && sys_lin_complete(e1, v2, v1) == 1) {
                        out_g = sys_collect_gen(e1, e2, v2, v1, v1, v2, out_g);
                        if (sys_nl_op(7, out_g, 0, 0) > 0) { done_lin = 1; }
                    }
                    if (done_lin == 0 && sys_lin_complete(e2, v1, v2) == 1) {
                        out_g = sys_collect_gen(e2, e1, v1, v2, v1, v2, out_g);
                        if (sys_nl_op(7, out_g, 0, 0) > 0) { done_lin = 1; }
                    }
                    if (done_lin == 0 && sys_lin_complete(e2, v2, v1) == 1) {
                        out_g = sys_collect_gen(e2, e1, v2, v1, v1, v2, out_g);
                        if (sys_nl_op(7, out_g, 0, 0) > 0) { done_lin = 1; }
                    }
                }
                if (done_lin == 0) {
                    out_g = sys_collect_gen(e1, e2, v1, v2, v1, v2, out_g);
                    out_g = sys_collect_gen(e1, e2, v2, v1, v1, v2, out_g);
                    out_g = sys_collect_gen(e2, e1, v1, v2, v1, v2, out_g);
                    out_g = sys_collect_gen(e2, e1, v2, v1, v1, v2, out_g);
                }
                out_g = sys_filter_2d(out_g, eqs, vars);
                if (sys_nl_op(7, out_g, 0, 0) > 0) {
                    return out_g;
                }
                let syl_np = sys_layer2_sylvester(e1, e2, v1, v2);
                if (syl_np == -1) {
                    let probe = empty_list();
                    let sk = -2;
                    while (sk <= 2 && sys_nl_op(7, probe, 0, 0) < 2) {
                        let xval = mknum(sk, 1);
                        let sub1 = solve_simp(sys_subst(e1, v1, xval));
                        let sub2 = solve_simp(sys_subst(e2, v1, xval));
                        let pk = sub1;
                        if (pk == 0 || iszero(pk) || is_zero_strong(pk) || sys_nl_op(6, pk, v2, 0) == 0) { pk = sub2; }
                        if (pk != 0 && sys_nl_op(6, pk, v2, 0) == 1) {
                            let ry = solve_univariate(pk, v2);
                            la_op(21, 0, 0, 0);
                            if (ry != 0) {
                                let yi = 1;
                                let yv = sys_list_at(ry, yi);
                                while (yv != 0) {
                                    list_begin(); list_add(xval); list_add(yv);
                                    let pv2 = list_end();
                                    if (sys_verify_vec(eqs, vars, pv2) == 1) {
                                        probe = sys_add_vec(probe, pv2);
                                    }
                                    yi = yi + 1;
                                    yv = sys_list_at(ry, yi);
                                }
                            }
                        }
                        sk = sk + 1;
                    }
                    if (sys_nl_op(7, probe, 0, 0) >= 2) {
                        return solve_err("solve 方程组有无穷多解");
                    }
                    return 0;
                }
                if (syl_np != 0) {
                    let f_np = sys_filter_2d(syl_np, eqs, vars);
                    if (sys_nl_op(7, f_np, 0, 0) > 0) {
                        return f_np;
                    }
                }
            }
        }
    }

    # Layer 3: parameter-free 2..8 var total degree <= 4 lex Gröbner triangular back-subst
    # (2x2 systems are already exhaustively handled by Layer 2 Sylvester + Layer 4 Newton)
    if ((nv >= 3 || ne > 2) && nv >= 2 && nv <= 8 && sys_nl_op(8, eqs, vars, 0) == 0) {
        let gb_st = sys_nl_op(5, eqs, vars, 0);
        if (gb_st == 2) {
            return empty_list();
        }
        if (gb_st == 1) {
            let gb = groebner();
            if (gb != 0) {
                let gn = sys_nl_op(7, gb, 0, 0);
                if (gn == 1) {
                    let g0 = sys_list_at(gb, 1);
                    if (iszero(g0) == 0 && sys_nl_op(6, g0, sys_nl_op(9, sys_list_at(vars, 1), 0, 0), 0) == 0 && sys_nl_op(6, g0, sys_nl_op(9, sys_list_at(vars, 2), 0, 0), 0) == 0) {
                        return empty_list();
                    }
                }
                if (gn >= 2) {
                    let glast = sys_list_at(gb, gn);
                    let vlast = sys_nl_op(9, sys_list_at(vars, nv), 0, 0);
                    let only_last = 1;
                    let vi = 1;
                    while (vi < nv) {
                        let ov = sys_nl_op(9, sys_list_at(vars, vi), 0, 0);
                        if (sys_nl_op(6, glast, ov, 0) == 1) { only_last = 0; }
                        vi = vi + 1;
                    }
                    if (only_last == 1 && sys_nl_op(6, glast, vlast, 0) == 1) {
                        let rks = solve_univariate_gb(glast, vlast);
                        if (rks != 0) {
                            let out_gb = empty_list();
                            let gb_head = sys_drop_at(gb, gn);
                            let sub_vars3 = sys_drop_at(vars, nv);
                            let ri = 1;
                            let rk = sys_list_at(rks, ri);
                            while (rk != 0) {
                                let sub_eqs3 = sys_subst_list(gb_head, 0, vlast, rk);
                                if (sub_eqs3 != 0 && sys_nl_op(7, sub_eqs3, 0, 0) > 0) {
                                    let sub_s3 = solve_nl_sys(sub_eqs3, sub_vars3, depth + 1);
                                    if (sub_s3 != 0) {
                                        let sn3 = sys_nl_op(7, sub_s3, 0, 0);
                                        let si3 = 1;
                                        while (si3 <= sn3) {
                                            let full3 = sys_insert_at(sys_list_at(sub_s3, si3), nv, rk);
                                            if (sys_verify_vec_gb(eqs, vars, full3) == 1) {
                                                out_gb = sys_add_vec(out_gb, full3);
                                            }
                                            si3 = si3 + 1;
                                        }
                                    }
                                }
                                sys_nl_op(11, 0, 0, 0);
                                ri = ri + 1;
                                rk = sys_list_at(rks, ri);
                            }
                            return out_gb;
                        }
                    }
                }
            }
        }
    }

    # Layer 4: non-polynomial 2x2 fallback
    if (ne >= 2 && nv == 2) {
        let e1 = sys_list_at(eqs, 1);
        let e2 = sys_list_at(eqs, 2);
        let v1 = sys_nl_op(9, sys_list_at(vars, 1), 0, 0);
        let v2 = sys_nl_op(9, sys_list_at(vars, 2), 0, 0);
        let nu = sys_numeric(e1, e2, v1, v2);
        if (nu != 0) { return sys_filter_2d(nu, eqs, vars); }
    }
    return 0;
}

fn solve_system_2x2() {
    let ne = solve_n();
    let nv = solve_var_n();
    list_begin();
    let i = 1;
    while (i <= ne) {
        list_add(solve_eq(i));
        i = i + 1;
    }
    let eqs = list_end();
    list_begin();
    i = 1;
    while (i <= nv) {
        list_add(mkvar(solve_var(i)));
        i = i + 1;
    }
    let vars = list_end();
    let res = solve_nl_sys(eqs, vars, 0);
    if (res == 0) {
        return solve_err("solve 暂不支持该方程组");
    }
    if (nv == 1) {
        return sl_flatten_1d_vecs(res);
    }
    return sys_pairs_result(res);
}

# ---- Complex polynomial solver (csolve) ----------------------------------

fn sl_cs_linear_root() {
    let a = cs_op(1, 1, 1, 0);
    let b = cs_op(1, 1, 0, 0);
    let r = solve_simp(mkmul(mkneg(b), mkpow(a, -1)));
    return cs_op(3, 2, r, 0);
}

fn sl_cs_quadratic_roots() {
    let a = cs_op(1, 1, 2, 0);
    let b = cs_op(1, 1, 1, 0);
    let c = cs_op(1, 1, 0, 0);
    if (cs_op(3, 1, a, 0) == 1 || cs_op(3, 1, b, 0) == 1 || cs_op(3, 1, c, 0) == 1) {
        let four = mkmul(mkmul(mknum(4, 1), a), c);
        let disc = cs_op(3, 2, solve_simp(mkadd(mkpow(b, 2), mkneg(four))), 0);
        let dinv = mkpow(mkmul(mknum(2, 1), a), -1);
        let base = cs_op(3, 2, solve_simp(mkmul(mkneg(b), dinv)), 0);
        if (iszero(disc)) {
            cs_op(2, 2, base, 0);
        } else {
            let sqc = cs_op(3, 2, cs_op(3, 4, disc, 0), 0);
            let d1 = cs_op(3, 2, solve_simp(mkmul(sqc, dinv)), 0);
            cs_op(2, 2, cs_op(3, 2, solve_simp(mkadd(base, mkneg(d1))), 0), 0);
            cs_op(2, 2, cs_op(3, 2, solve_simp(mkadd(base, d1)), 0), 0);
        }
        return cs_op(2, 3, 0, 0);
    }
    if (cs_op(3, 3, a, 0) == 1) {
        a = mkneg(a);
        b = mkneg(b);
        c = mkneg(c);
    }
    let four = mkmul(mkmul(mknum(4, 1), a), c);
    let disc = solve_simp(mkadd(mkpow(b, 2), mkneg(four)));
    let dinv = mkpow(mkmul(mknum(2, 1), a), -1);
    let base = solve_simp(mkmul(mkneg(b), dinv));
    if (iszero(disc)) {
        cs_op(2, 2, base, 0);
    } else {
        if (cs_op(3, 3, disc, 0) == 1) {
            let nd = solve_simp(mkneg(disc));
            let sq = solve_simp(cs_op(3, 4, nd, 0));
            let im = solve_simp(mkmul(sq, dinv));
            cs_op(2, 2, cs_op(3, 5, base, mkneg(im)), 0);
            cs_op(2, 2, cs_op(3, 5, base, im), 0);
        } else {
            let sq = solve_simp(mkmul(cs_op(3, 4, disc, 0), dinv));
            cs_op(2, 2, solve_simp(mkadd(base, mkneg(sq))), 0);
            cs_op(2, 2, solve_simp(mkadd(base, sq)), 0);
        }
    }
    return cs_op(2, 3, 0, 0);
}

fn sl_cs_root_mag(mag, n) {
    if (n == 2) { return cs_op(3, 4, mag, 0); }
    return mkpowexpr(mag, mknum(1, n));
}

fn sl_cs_binomial_roots(n, rhs) {
    if (iszero(rhs)) {
        cs_op(2, 2, mknum(0, 1), 0);
        return cs_op(2, 3, 0, 0);
    }
    if (cs_op(3, 1, rhs, 0) == 1) {
        if (cs_op(3, 7, rhs, 0) == 1) {
            let re0 = cs_op(3, 8, 1, 0);
            let im0 = cs_op(3, 8, 2, 0);
            let theta0 = cs_op(3, 8, 3, 0);
            let mag2 = solve_simp(mkadd(mkpow(re0, 2), mkpow(im0, 2)));
            let mag = solve_simp(cs_op(3, 4, mag2, 0));
            let r = solve_simp(sl_cs_root_mag(mag, n));
            let piv = mkvar("pi");
            let invn = mknum(1, n);
            let k = 0;
            while (k < n) {
                let ang = theta0;
                if (k > 0) {
                    ang = solve_simp(mkadd(theta0, mkmul(mknum(2 * k, 1), piv)));
                }
                ang = solve_simp(mkmul(ang, invn));
                let cv = cs_op(3, 6, K_COS, ang);
                let sv = cs_op(3, 6, K_SIN, ang);
                let re = solve_simp(mkmul(r, cv));
                let im = solve_simp(mkmul(r, sv));
                cs_op(2, 2, cs_op(3, 5, re, im), 0);
                k = k + 1;
            }
            return cs_op(2, 3, 0, 0);
        }
    }
    let mag = rhs;
    let offset = 0;
    if (cs_op(3, 3, rhs, 0) == 1) {
        mag = solve_simp(mkneg(rhs));
        offset = 1;
    }
    let r = solve_simp(sl_cs_root_mag(mag, n));
    let piv = mkvar("pi");
    let k = 0;
    while (k < n) {
        let ang = mkmul(mknum(offset + 2 * k, n), piv);
        let cv = cs_op(3, 6, K_COS, ang);
        let sv = cs_op(3, 6, K_SIN, ang);
        let re = solve_simp(mkmul(r, cv));
        let im = solve_simp(mkmul(r, sv));
        cs_op(2, 2, cs_op(3, 5, re, im), 0);
        k = k + 1;
    }
    return cs_op(2, 3, 0, 0);
}

fn sl_cs_is_binomial(d) {
    let k = 1;
    while (k < d) {
        if (iszero(cs_op(1, 1, k, 0)) == 0) { return 0; }
        k = k + 1;
    }
    return 1;
}

fn sl_cs_solve_prepared(d) {
    if (d == 1) {
        cs_op(2, 2, sl_cs_linear_root(), 0);
        return cs_op(2, 3, 0, 0);
    }
    if (d == 2) {
        return sl_cs_quadratic_roots();
    }
    if (sl_cs_is_binomial(d) == 1) {
        let a = cs_op(1, 1, d, 0);
        let b = cs_op(1, 1, 0, 0);
        let rhs = solve_simp(mkmul(mkneg(b), mkpow(a, -1)));
        return sl_cs_binomial_roots(d, rhs);
    }
    return 0;
}

fn sl_cs_poly_rootof(d) {
    if (d < 3) { return 0; }
    let i = 0;
    while (i <= d) {
        let ci = cs_op(1, 1, i, 0);
        if (ci == 0 || nt_modmul(ci, 0, -10) == 0) {
            return 0;
        }
        nt_modmul(0, 0, -11);
        nt_modmul(0, 0, -11);
        i = i + 1;
    }
    alg_op(8, 1, K_VEC, 0);
    i = 0;
    while (i <= d) {
        alg_op(8, 2, cs_op(1, 1, i, 0), 0);
        i = i + 1;
    }
    let vcoef = alg_op(8, 3, 0, 0);
    if (vcoef == 0) { return 0; }
    cs_op(2, 1, 0, 0);
    let k = 1;
    while (k <= d) {
        let rk = sl_ro_make(vcoef, mknum(k, 1));
        if (rk == 0) { return 0; }
        cs_op(2, 2, rk, 0);
        k = k + 1;
    }
    return cs_op(2, 3, 0, 0);
}

fn sl_cs_try_factor(e, v) {
    let nf = cs_op(4, 3, e, v);
    if (nf <= 1) { return 0; }
    list_begin();
    let pfi = 1;
    while (pfi <= nf) {
        list_add(solve_factor(pfi));
        pfi = pfi + 1;
    }
    let flist = list_end();
    cs_op(2, 1, 0, 0);
    cs_op(2, 4, 0, 0);
    let fi = 1;
    while (fi <= nf) {
        let f = sys_list_at(flist, fi);
        let dp1 = cs_op(1, 2, f, v);
        if (dp1 == 0) { return 0; }
        let d = dp1 - 1;
        if (d >= 1) {
            let sub = sl_cs_solve_prepared(d);
            if (sub == 0) {
                if (d >= 3) {
                    sub = sl_cs_poly_rootof(d);
                }
                if (sub == 0 && d >= 3 && d <= 16) {
                    sub = sl_cs_numeric_roots(d);
                }
                if (sub == 0) { return 0; }
            }
            let cnt = cs_op(2, 7, sub, 0);
            let k = 1;
            while (k <= cnt) {
                cs_op(2, 5, cs_op(2, 8, sub, k), 0);
                k = k + 1;
            }
            cs_op(2, 1, 0, 0);
        }
        fi = fi + 1;
    }
    return cs_op(2, 6, 0, 0);
}

fn sl_cs_sf_trim(which) {
    let d = cs_op(5, 8, which, 0) - 1;
    let tbl = 2;
    if (which == 2) { tbl = 3; }
    if (which == 3) { tbl = 5; }
    while (d > 0 && is_zero_strong(cs_op(5, 4, tbl, d + 1)) == 1) {
        d = d - 1;
    }
    return d;
}

fn sl_cs_sf_divmod(da, db) {
    cs_op(5, 5, 1, 0);
    let i = 0;
    while (i <= da) {
        cs_op(5, 5, 3, cs_op(5, 4, 2, i + 1));
        i = i + 1;
    }
    let dq = da - db;
    if (dq < 0) {
        cs_op(5, 5, 2, mknum(0, 1));
        return 1;
    }
    i = 0;
    while (i <= dq) {
        cs_op(5, 5, 2, mknum(0, 1));
        i = i + 1;
    }
    let lb = cs_op(5, 4, 3, db + 1);
    if (is_zero_strong(lb) == 1) { return 0; }
    let k = dq;
    while (k >= 0) {
        let rk = cs_op(5, 4, 5, k + db + 1);
        if (is_zero_strong(rk) == 0) {
            let f = cs_op(3, 10, rk, lb);
            if (f == 0) { return 0; }
            cs_op(5, 6, k + 1, f);
            let j = 0;
            while (j <= db) {
                let prod = mkmul(f, cs_op(5, 4, 3, j + 1));
                let sub = cs_op(3, 9, mkadd(cs_op(5, 4, 5, k + j + 1), mkneg(prod)), 0);
                if (sub == 0) { return 0; }
                cs_op(5, 7, k + j + 1, sub);
                j = j + 1;
            }
        }
        k = k - 1;
    }
    return 1;
}

fn sl_cs_sqfree_reduce(d) {
    if (d < 2 || d > 12) { return 0; }
    cs_op(5, 1, 0, 0);
    let lc = cs_op(3, 9, cs_op(1, 1, d, 0), 0);
    if (lc == 0 || is_zero_strong(lc) == 1) { return 0; }
    let i = 0;
    while (i <= d) {
        let c = cs_op(3, 10, cs_op(1, 1, i, 0), lc);
        if (c == 0) { return 0; }
        cs_op(5, 2, c, 0);
        i = i + 1;
    }
    i = 1;
    while (i <= d) {
        let dc = cs_op(3, 9, mkmul(mknum(i, 1), cs_op(5, 4, 1, i + 1)), 0);
        if (dc == 0) { return 0; }
        cs_op(5, 3, dc, 0);
        i = i + 1;
    }
    let da = sl_cs_sf_trim(1);
    let db = sl_cs_sf_trim(2);
    let steps = 0;
    while (!((db == 0) && is_zero_strong(cs_op(5, 4, 3, 1)) == 1) && steps <= 24) {
        if (sl_cs_sf_divmod(da, db) == 0) { return 0; }
        let dr = sl_cs_sf_trim(3);
        cs_op(5, 9, db, 0);
        da = db;
        if (dr == 0 && is_zero_strong(cs_op(5, 4, 5, 1)) == 1) {
            cs_op(5, 3, mknum(0, 1), 0);
            db = 0;
        } else {
            let lr = cs_op(5, 4, 5, dr + 1);
            i = 0;
            while (i <= dr) {
                let rc = cs_op(3, 10, cs_op(5, 4, 5, i + 1), lr);
                if (rc == 0) { return 0; }
                cs_op(5, 3, rc, 0);
                i = i + 1;
            }
            db = dr;
        }
        steps = steps + 1;
    }
    if (steps > 24 || da < 1 || da >= d) { return 0; }
    cs_op(5, 10, d, da);
    if (sl_cs_sf_divmod(d, da) == 0) { return 0; }
    let rlen = cs_op(5, 8, 3, 0);
    let ri = 1;
    while (ri <= rlen) {
        if (is_zero_strong(cs_op(5, 4, 5, ri)) == 0) { return 0; }
        ri = ri + 1;
    }
    let qd = d - da;
    cs_op(5, 11, qd, 0);
    return qd;
}

fn csolve(e, v) {
    let dp1 = cs_op(1, 2, e, v);
    let d = 0;
    if (dp1 > 0) {
        d = dp1 - 1;
    } else {
        let gp1 = sl_cs_prep_general(e, v);
        if (gp1 > 0) {
            d = gp1 - 1;
        } else {
            return cs_op(4, 2, 1, 0);
        }
    }
    cs_op(2, 1, 0, 0);
    if (d == 0) {
        if (is_zero_strong(cs_op(1, 1, 0, 0)) == 1) {
            return cs_op(4, 2, 2, 0);
        }
        return cs_op(2, 3, 0, 0);
    }
    if (d <= 2 || sl_cs_is_binomial(d) == 1) {
        return sl_cs_solve_prepared(d);
    }
    if (cs_op(1, 4, 0, 0) == 0) {
        let fac = sl_cs_try_factor(e, v);
        if (fac != 0) { return fac; }
        let dp2 = cs_op(1, 2, e, v);
        if (dp2 > 0) {
            let d2 = dp2 - 1;
            let sf0 = sl_cs_sqfree_reduce(d2);
            if (sf0 >= 1) {
                d = sf0;
                if (d <= 2 || sl_cs_is_binomial(d) == 1) {
                    return sl_cs_solve_prepared(d);
                }
            } else {
                d = d2;
            }
            let er1 = sl_cs_poly_rootof(d);
            if (er1 != 0) { return er1; }
            let nr = sl_cs_numeric_roots(d);
            if (nr != 0) { return nr; }
        }
    } else {
        let sf1 = sl_cs_sqfree_reduce(d);
        if (sf1 >= 1) {
            d = sf1;
            if (d <= 2 || sl_cs_is_binomial(d) == 1) {
                return sl_cs_solve_prepared(d);
            }
        }
        let er2 = sl_cs_poly_rootof(d);
        if (er2 != 0) { return er2; }
        let nr2 = sl_cs_numeric_roots(d);
        if (nr2 != 0) { return nr2; }
    }
    return cs_op(4, 2, 3, 0);
}

# ---- Single-variable transcendental/radical equation rewriting (solvex) ---

fn sl_sx_abs(x) {
    if (x < 0) { return 0 - x; }
    return x;
}

fn sl_sx_sub(a, b) {
    if (b == 0) { return a; }
    let nb = mkneg(b);
    if (nb == 0) { return a; }
    return mkadd(a, nb);
}

fn sl_sx_replace(n, target, repl) {
    if (n == 0) { return 0; }
    if (n == target || same(n, target) == 1) { return repl; }
    let k = nk(n);
    if (k == K_ADD) { return mkadd(sl_sx_replace(na(n), target, repl), sl_sx_replace(nb(n), target, repl)); }
    if (k == K_MUL) { return mkmul(sl_sx_replace(na(n), target, repl), sl_sx_replace(nb(n), target, repl)); }
    if (k == K_POW) { return mkpow(sl_sx_replace(na(n), target, repl), nnum(n)); }
    if (k == K_POWE) { return mkpowexpr(sl_sx_replace(na(n), target, repl), sl_sx_replace(nb(n), target, repl)); }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX) {
        return sx_op(1, 1, k, sl_sx_replace(na(n), target, repl));
    }
    if (k == K_UNKNOWN) {
        return sp_op(13, n, sl_sx_replace(na(n), target, repl), 0);
    }
    return n;
}

fn sl_sx_make_uval() {
    let a = sx_op(1, 6, 1, 0);
    let b = sx_op(1, 6, 2, 0);
    if (b == 0) { b = mknum(0, 1); }
    let nb = mkneg(b);
    let inv = mkpow(a, -1);
    if (nb == 0 || inv == 0) { return 0; }
    let raw = mkmul(nb, inv);
    if (raw == 0) { return 0; }
    let sr = solve_simp(raw);
    if (sr != 0) { return sr; }
    return raw;
}

fn sl_sx_split_abs(r) {
    let a = sl_sx_find_kind(r, K_ABS);
    if (a == 0) { return 0; }
    let arg = na(a);
    let b1 = sl_sx_replace(r, a, arg);
    let b2 = sl_sx_replace(r, a, mkneg(arg));
    if (b1 == 0 || b2 == 0) { return 0; }
    sx_op(2, 1, 0, 0);
    sx_op(2, 2, b1, 0);
    sx_op(2, 2, b2, 0);
    return 1;
}

fn sl_sx_add_count(x) {
    if (nk(x) == K_ADD) { return sl_sx_add_count(na(x)) + sl_sx_add_count(nb(x)); }
    return 1;
}

fn sl_sx_add_nth(x, target, base) {
    if (nk(x) == K_ADD) {
        let lc = sl_sx_add_count(na(x));
        if (target <= base + lc) { return sl_sx_add_nth(na(x), target, base); }
        return sl_sx_add_nth(nb(x), target, base + lc);
    }
    return x;
}

fn sl_sx_sqrt_depth(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_SQRT) {
        return 1 + sl_sx_sqrt_depth(na(n));
    }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        let d1 = sl_sx_sqrt_depth(na(n));
        let d2 = sl_sx_sqrt_depth(nb(n));
        if (d2 > d1) { return d2; }
        return d1;
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX || k == K_UNKNOWN) {
        return sl_sx_sqrt_depth(na(n));
    }
    return 0;
}

fn sl_sx_has_node(n, target) {
    if (n == 0) { return 0; }
    if (n == target || same(n, target) == 1) { return 1; }
    let k = nk(n);
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        if (sl_sx_has_node(na(n), target) == 1) { return 1; }
        return sl_sx_has_node(nb(n), target);
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX || k == K_UNKNOWN) {
        return sl_sx_has_node(na(n), target);
    }
    return 0;
}

fn sl_sx_best_mul_sqrt(t, v, best, best_d) {
    let k = nk(t);
    if (k == K_MUL) {
        let b1 = sl_sx_best_mul_sqrt(na(t), v, best, best_d);
        let d1 = best_d;
        if (b1 != best) { d1 = sl_sx_sqrt_depth(b1); }
        return sl_sx_best_mul_sqrt(nb(t), v, b1, d1);
    }
    if (k == K_SQRT && sl_sx_count_var(t, v) > 0) {
        let d = sl_sx_sqrt_depth(t);
        if (d > best_d) { return t; }
    }
    if (k == K_POW && nden(t) == 1 && nnum(t) > 0 && (nnum(t) % 2 == 1) && nk(na(t)) == K_SQRT && sl_sx_count_var(na(t), v) > 0) {
        let sq = na(t);
        let d2 = sl_sx_sqrt_depth(sq);
        if (d2 > best_d) { return sq; }
    }
    return best;
}

fn sl_sx_term_sq_cnt(t, target_sq) {
    let k = nk(t);
    if (k == K_MUL) {
        return sl_sx_term_sq_cnt(na(t), target_sq) + sl_sx_term_sq_cnt(nb(t), target_sq);
    }
    if (t == target_sq || same(t, target_sq) == 1) { return 1; }
    if (k == K_POW && nden(t) == 1 && nnum(t) > 0 && (na(t) == target_sq || same(na(t), target_sq) == 1)) {
        return nnum(t);
    }
    return 0;
}

fn sl_sx_term_strip_sq(t, target_sq) {
    let k = nk(t);
    if (k == K_MUL) {
        let c1 = sl_sx_term_strip_sq(na(t), target_sq);
        let c2 = sl_sx_term_strip_sq(nb(t), target_sq);
        if (c1 == 0) { return c2; }
        if (c2 == 0) { return c1; }
        return mkmul(c1, c2);
    }
    if (t == target_sq || same(t, target_sq) == 1) { return 0; }
    if (k == K_POW && nden(t) == 1 && nnum(t) > 0 && (na(t) == target_sq || same(na(t), target_sq) == 1)) {
        return 0;
    }
    return t;
}

fn sl_sx_split_sqrt(r, v) {
    let nt = sl_sx_add_count(r);
    let target_sq = 0;
    let best_d = 0;
    let i = 1;
    while (i <= nt) {
        let nb_sq = sl_sx_best_mul_sqrt(sl_sx_add_nth(r, i, 0), v, target_sq, best_d);
        if (nb_sq != target_sq) {
            target_sq = nb_sq;
            best_d = sl_sx_sqrt_depth(target_sq);
        }
        i = i + 1;
    }
    if (target_sq == 0) { return 0; }
    let g = na(target_sq);
    let a_sum = 0;
    let b_sum = 0;
    i = 1;
    while (i <= nt) {
        let ti = sl_sx_add_nth(r, i, 0);
        let cnt = sl_sx_term_sq_cnt(ti, target_sq);
        if (cnt == 0) {
            if (b_sum == 0) { b_sum = ti; } else { b_sum = mkadd(b_sum, ti); }
        } else {
            let coef = sl_sx_term_strip_sq(ti, target_sq);
            if (coef == 0) { coef = mknum(1, 1); }
            let pairs = (cnt - (cnt % 2)) / 2;
            if (pairs > 0) { coef = mkmul(coef, mkpow(g, pairs)); }
            if (cnt % 2 == 1) {
                if (a_sum == 0) { a_sum = coef; } else { a_sum = mkadd(a_sum, coef); }
            } else {
                if (b_sum == 0) { b_sum = coef; } else { b_sum = mkadd(b_sum, coef); }
            }
        }
        i = i + 1;
    }
    if (a_sum == 0) { return 0; }
    if (sl_sx_has_node(a_sum, target_sq) == 1 || sl_sx_has_node(b_sum, target_sq) == 1) {
        return 0;
    }
    if (b_sum == 0 || iszero(b_sum)) {
        sx_op(2, 1, 0, 0);
        sx_op(2, 2, g, 0);
        if (sl_sx_count_var(a_sum, v) > 0) {
            sx_op(2, 2, a_sum, 0);
        }
        return 1;
    }
    let lhs = mkmul(mkmul(a_sum, a_sum), g);
    let rhs2 = mkmul(b_sum, b_sum);
    let res = mkadd(lhs, mkneg(rhs2));
    if (res == 0) { return 0; }
    sx_op(2, 1, 0, 0);
    sx_op(2, 2, res, 0);
    return 1;
}

fn sl_sx_log_value(base, val) {
    if (nk(base) == K_E) { return sx_op(1, 1, K_LN, val); }
    if (nk(base) == K_NUM && nk(val) == K_NUM && nden(base) == 1) {
        let b = nnum(base);
        if (b > 1) {
            let n = nnum(val);
            let d = nden(val);
            let cur = 0;
            let sg = 1;
            let ok = 1;
            if (n == 1 && d == 1) { cur = 1; }
            else {
                if (d == 1 && n > 1) { cur = n; }
                else {
                    if (n == 1 && d > 1) { cur = d; sg = -1; }
                    else { ok = 0; }
                }
            }
            let k = 0;
            while (cur > 1 && ok == 1 && k <= 64) {
                if (cur % b != 0) { ok = 0; }
                else { cur = cur / b; k = k + 1; }
            }
            if (ok == 1 && cur == 1) {
                if (sg == -1) { return mknum(0 - k, 1); }
                return mknum(k, 1);
            }
        }
    }
    let lnv = sx_op(1, 1, K_LN, val);
    let lnb = sx_op(1, 1, K_LN, base);
    if (lnv == 0 || lnb == 0) { return 0; }
    let inv = mkpow(lnb, -1);
    if (inv == 0) { return 0; }
    return mkmul(lnv, inv);
}

fn sl_sx_nth_root(val, n) {
    if (n == 2) { return sx_op(1, 1, K_SQRT, val); }
    if (n > 1 && n % 2 == 1 && sl_real_sgn(val) == -1) {
        let r = mkpowexpr(mkneg(val), mknum(1, n));
        if (r == 0) { return 0; }
        return mkneg(r);
    }
    return mkpowexpr(val, mknum(1, n));
}

fn sl_sx_invert_pow(base, n, val) {
    if (n == 0 || n < 0) { return 2; }
    if (n == 1) {
        let r1 = sl_sx_sub(base, val);
        if (r1 == 0) { return 2; }
        sx_op(2, 2, r1, 0);
        return 1;
    }
    if (n % 2 == 0) {
        let s = sl_real_sgn(val);
        if (s == -1) { return 0; }
        if (s == 0) {
            sx_op(2, 2, base, 0);
            return 1;
        }
        let root = sl_sx_nth_root(val, n);
        if (root == 0) { return 2; }
        let b1 = sl_sx_sub(base, root);
        let b2 = sl_sx_sub(base, mkneg(root));
        if (b1 == 0 || b2 == 0) { return 2; }
        sx_op(2, 2, b1, 0);
        sx_op(2, 2, b2, 0);
        return 1;
    }
    let root2 = sl_sx_nth_root(val, n);
    if (root2 == 0) { return 2; }
    let b3 = sl_sx_sub(base, root2);
    if (b3 == 0) { return 2; }
    sx_op(2, 2, b3, 0);
    return 1;
}

fn sl_sx_near(a, b) {
    if (sl_sx_abs(a - b) < 1/1000000000000) { return 1; }
    return 0;
}

fn sl_sx_pi_mul(n, d) {
    return mkmul(mknum(n, d), mkvar("pi"));
}

fn sl_sx_sin_base(val, c) {
    if (sl_sx_near(c, 0) == 1) { return mknum(0, 1); }
    if (sl_sx_near(c, 1) == 1) { return sl_sx_pi_mul(1, 2); }
    if (sl_sx_near(c, -1) == 1) { return sl_sx_pi_mul(-1, 2); }
    if (sl_sx_near(c, 1/2) == 1) { return sl_sx_pi_mul(1, 6); }
    if (sl_sx_near(c, -1/2) == 1) { return sl_sx_pi_mul(-1, 6); }
    if (sl_sx_near(c, 707106781186548 / 1000000000000000) == 1) { return sl_sx_pi_mul(1, 4); }
    if (sl_sx_near(c, -707106781186548 / 1000000000000000) == 1) { return sl_sx_pi_mul(-1, 4); }
    if (sl_sx_near(c, 866025403784439 / 1000000000000000) == 1) { return sl_sx_pi_mul(1, 3); }
    if (sl_sx_near(c, -866025403784439 / 1000000000000000) == 1) { return sl_sx_pi_mul(-1, 3); }
    return sx_op(1, 1, K_ASIN, val);
}

fn sl_sx_cos_base(val, c) {
    if (sl_sx_near(c, 1) == 1) { return mknum(0, 1); }
    if (sl_sx_near(c, 0) == 1) { return sl_sx_pi_mul(1, 2); }
    if (sl_sx_near(c, -1) == 1) { return sl_sx_pi_mul(1, 1); }
    if (sl_sx_near(c, 1/2) == 1) { return sl_sx_pi_mul(1, 3); }
    if (sl_sx_near(c, -1/2) == 1) { return sl_sx_pi_mul(2, 3); }
    if (sl_sx_near(c, 707106781186548 / 1000000000000000) == 1) { return sl_sx_pi_mul(1, 4); }
    if (sl_sx_near(c, -707106781186548 / 1000000000000000) == 1) { return sl_sx_pi_mul(3, 4); }
    if (sl_sx_near(c, 866025403784439 / 1000000000000000) == 1) { return sl_sx_pi_mul(1, 6); }
    if (sl_sx_near(c, -866025403784439 / 1000000000000000) == 1) { return sl_sx_pi_mul(5, 6); }
    return sx_op(1, 1, K_ACOS, val);
}

fn sl_sx_tan_base(val, c) {
    if (sl_sx_near(c, 0) == 1) { return mknum(0, 1); }
    if (sl_sx_near(c, 1) == 1) { return sl_sx_pi_mul(1, 4); }
    if (sl_sx_near(c, -1) == 1) { return sl_sx_pi_mul(-1, 4); }
    if (sl_sx_near(c, 1732050807568877 / 1000000000000000) == 1) { return sl_sx_pi_mul(1, 3); }
    if (sl_sx_near(c, -1732050807568877 / 1000000000000000) == 1) { return sl_sx_pi_mul(-1, 3); }
    if (sl_sx_near(c, 577350269189626 / 1000000000000000) == 1) { return sl_sx_pi_mul(1, 6); }
    if (sl_sx_near(c, -577350269189626 / 1000000000000000) == 1) { return sl_sx_pi_mul(-1, 6); }
    return sx_op(1, 1, K_ATAN, val);
}

fn sl_sx_apply_linear(expr, a, b) {
    let num = expr;
    if (b != 0 && iszero(b) == 0) { num = mkadd(expr, mkneg(b)); }
    if (num == 0) { return 0; }
    if (iszero(num)) { return mknum(0, 1); }
    let raw = mkmul(num, mkpow(a, -1));
    if (raw == 0) { return 0; }
    let s = solve_simp(raw);
    if (s != 0) { return s; }
    return raw;
}

fn sl_sx_norm_angle(base, tnode, tval) {
    let v = sx_op(3, 1, base, 0);
    if (sx_op(3, 2, 0, 0) == 0) { return base; }
    let cur = base;
    let i = 0;
    while (v < 0 && i < 4) {
        cur = mkadd(cur, tnode);
        v = v + tval;
        i = i + 1;
    }
    while (v >= tval - 1/1000000000000 && i < 8) {
        cur = mkadd(cur, mkneg(tnode));
        v = v - tval;
        i = i + 1;
    }
    return cur;
}

fn sl_sx_trig_family(base, period, kval, a, b) {
    let sum = base;
    if (iszero(kval) == 0) { sum = mkadd(base, mkmul(period, kval)); }
    return sl_sx_apply_linear(sum, a, b);
}

fn sl_sx_trig_enum(base, tnode, tval, lo, hi, a, b, av, bv) {
    let bval = sx_op(3, 1, base, 0);
    if (sx_op(3, 2, 0, 0) == 0 || av == 0) { return 2; }
    let dx = tval / av;
    let x0 = (bval - bv) / av;
    let kmin = 0;
    let kmax = 0;
    if (dx > 0) {
        kmin = sx_op(3, 4, (lo - x0) / dx, 0);
        kmax = sx_op(3, 3, (hi - x0) / dx, 0);
    } else {
        kmin = sx_op(3, 4, (hi - x0) / dx, 0);
        kmax = sx_op(3, 3, (lo - x0) / dx, 0);
    }
    if (kmin < -512) { kmin = -512; }
    if (kmax > 512) { kmax = 512; }
    if (kmax < kmin) { return 0; }
    if (kmax - kmin > 512) { return 2; }
    let cnt = 0;
    let k = kmin;
    while (k <= kmax) {
        let root = sl_sx_trig_family(base, tnode, mknum(k, 1), a, b);
        if (root != 0) {
            sx_op(2, 5, root, 0);
            cnt = 1;
        }
        k = k + 1;
    }
    return cnt;
}

fn sl_sx_pick_period_target(arg, nb, tnode) {
    let sa = sign(arg);
    if (sa == 1 && iszero(nb)) {
        let p1 = solve_simp(mkadd(nb, tnode));
        if (p1 != 0) { return p1; }
        return mkadd(nb, tnode);
    }
    if (sa == -1 || (sa == 3 && !iszero(nb))) {
        let m1 = solve_simp(mkadd(nb, mkneg(tnode)));
        if (m1 != 0) { return m1; }
        return mkadd(nb, mkneg(tnode));
    }
    return nb;
}

fn sl_sx_trig_append(u, val, v) {
    let kind = nk(u);
    let arg = na(u);
    let cv = sx_op(3, 1, val, 0);
    if (sx_op(3, 2, 0, 0) == 0) {
        if (kind == K_SIN || kind == K_COS) {
            if (sl_real_sgn(solve_simp(mkadd(val, mknum(-1, 1)))) == 1 || sl_real_sgn(solve_simp(mkadd(val, mknum(1, 1)))) == -1) {
                return 0;
            }
        }
        return 2;
    }
    if ((kind == K_SIN || kind == K_COS) && sl_sx_abs(cv) > 1 + 1/10000000000) { return 0; }
    let b1 = 0;
    let b2 = 0;
    if (kind == K_SIN) {
        b1 = sl_sx_sin_base(val, cv);
        b2 = mkadd(sl_sx_pi_mul(1, 1), mkneg(b1));
    } else {
        if (kind == K_COS) {
            b1 = sl_sx_cos_base(val, cv);
            b2 = mkneg(b1);
        } else {
            b1 = sl_sx_tan_base(val, cv);
        }
    }
    if (b1 == 0 || (kind != K_TAN && b2 == 0)) { return 2; }
    let tnode = 0;
    let tval = 0;
    let hi = 0;
    if (kind == K_TAN) {
        tnode = sl_sx_pi_mul(1, 1);
        tval = 3141592653589793 / 1000000000000000;
        hi = 3141592652589793 / 1000000000000000;
    } else {
        tnode = sl_sx_pi_mul(2, 1);
        tval = 6283185307179586 / 1000000000000000;
        hi = 6283185306179586 / 1000000000000000;
    }
    if (sl_sx_linear_u(arg, v) == 1) {
        let a = sx_op(1, 6, 1, 0);
        let b = sx_op(1, 6, 2, 0);
        let av = sx_op(3, 1, a, 0);
        let ok_a = sx_op(3, 2, 0, 0);
        let bv = sx_op(3, 1, b, 0);
        let ok_b = sx_op(3, 2, 0, 0);
        if (ok_a == 1 && ok_b == 1) {
            if (sx_op(2, 12, 0, 0) == 1) {
                let kv = mkvar("_k");
                let cnt = 0;
                let f1 = sl_sx_trig_family(sl_sx_norm_angle(b1, tnode, tval), tnode, kv, a, b);
                if (f1 != 0) { sx_op(2, 5, f1, 0); cnt = 1; }
                if (kind != K_TAN) {
                    let f2 = sl_sx_trig_family(sl_sx_norm_angle(b2, tnode, tval), tnode, kv, a, b);
                    if (f2 != 0) { sx_op(2, 5, f2, 0); cnt = 1; }
                }
                return cnt;
            }
            let s1 = sl_sx_trig_enum(b1, tnode, tval, 0, hi, a, b, av, bv);
            if (s1 == 2) { return 2; }
            let found = s1;
            if (kind != K_TAN) {
                let s2 = sl_sx_trig_enum(b2, tnode, tval, 0, hi, a, b, av, bv);
                if (s2 == 2) { return 2; }
                if (s2 == 1) { found = 1; }
            }
            return found;
        }
    }
    let nb1 = sl_sx_norm_angle(b1, tnode, tval);
    let snb1 = solve_simp(nb1);
    if (snb1 != 0) { nb1 = snb1; }
    let has_b2 = 0;
    let nb2 = 0;
    if (kind != K_TAN) {
        nb2 = sl_sx_norm_angle(b2, tnode, tval);
        let snb2 = solve_simp(nb2);
        if (snb2 != 0) { nb2 = snb2; }
        has_b2 = 1;
        if (same(nb1, nb2) == 1) {
            has_b2 = 0;
        } else {
            let nv1 = sx_op(3, 1, nb1, 0);
            let ok1 = sx_op(3, 2, 0, 0);
            let nv2 = sx_op(3, 1, nb2, 0);
            let ok2 = sx_op(3, 2, 0, 0);
            if (ok1 == 1 && ok2 == 1) {
                let dv = sl_sx_abs(nv1 - nv2);
                if (dv < 1/1000000000 || sl_sx_abs(dv - tval) < 1/1000000000) {
                    has_b2 = 0;
                }
            }
        }
    }
    if (sx_op(2, 12, 0, 0) == 1) {
        let kv2 = mkvar("_k");
        let br1 = sl_sx_sub(arg, mkadd(nb1, mkmul(tnode, kv2)));
        if (br1 == 0) { return 2; }
        sx_op(2, 2, br1, 0);
        if (has_b2 == 1) {
            let br2 = sl_sx_sub(arg, mkadd(nb2, mkmul(tnode, kv2)));
            if (br2 == 0) { return 2; }
            sx_op(2, 2, br2, 0);
        }
        return 1;
    }
    if (sl_sx_push_period_branches(arg, nb1, tnode, has_b2, v) == 0) { return 2; }
    if (has_b2 == 1) {
        if (sl_sx_push_period_branches(arg, nb2, tnode, 1, v) == 0) { return 2; }
    }
    return 1;
}

fn sl_sx_quad_shift_branch(arg, nb, tnode, max_hi, min_lo, v) {
    if (sp_op(5, arg, v, -1) != 2) { return 0; }
    let qa = sx_op(3, 1, sp_op(5, arg, v, 2), 0);
    if (sx_op(3, 2, 0, 0) == 0 || qa == 0) { return 0; }
    let qb = sx_op(3, 1, sp_op(5, arg, v, 1), 0);
    if (sx_op(3, 2, 0, 0) == 0) { return 0; }
    let qc = sx_op(3, 1, sp_op(5, arg, v, 0), 0);
    if (sx_op(3, 2, 0, 0) == 0) { return 0; }
    let nbf = sx_op(3, 1, nb, 0);
    if (sx_op(3, 2, 0, 0) == 0) { return 0; }
    let tvf = sx_op(3, 1, tnode, 0);
    if (sx_op(3, 2, 0, 0) == 0 || tvf <= 0) { return 0; }
    let m0 = qc - (qb * qb) / (4 * qa);
    let k0 = 0;
    if (qa > 0 && max_hi < m0 - 1 / 100000000000) {
        k0 = sx_op(3, 4, (m0 - nbf - 1 / 100000000000) / tvf, 0);
    }
    if (qa < 0 && min_lo > m0 + 1 / 100000000000) {
        k0 = sx_op(3, 3, (m0 - nbf + 1 / 100000000000) / tvf, 0);
    }
    if (k0 == 0 || sl_sx_abs(k0) > 1000000) { return 0; }
    let sh = solve_simp(mkadd(nb, mkmul(mknum(k0, 1), tnode)));
    if (sh == 0) { sh = mkadd(nb, mkmul(mknum(k0, 1), tnode)); }
    return sl_sx_sub(arg, sh);
}

fn sl_sx_push_period_branches(arg, nb, tnode, has_b2, v) {
    let tgt = sl_sx_pick_period_target(arg, nb, tnode);
    let pbr = sl_sx_sub(arg, tgt);
    if (pbr == 0) { return 0; }
    sx_op(2, 2, pbr, 0);
    let max_hi = sx_op(3, 1, tgt, 0);
    let ok_hi = sx_op(3, 2, 0, 0);
    let min_lo = max_hi;
    let sa = sign(arg);
    if (iszero(nb) == 1 && has_b2 == 0) {
        if (sa == 2 || sa == 4) {
            let p_hi = sl_sx_sub(arg, tnode);
            if (p_hi == 0) { return 0; }
            sx_op(2, 2, p_hi, 0);
            let fh = sx_op(3, 1, tnode, 0);
            if (ok_hi == 1 && sx_op(3, 2, 0, 0) == 1 && fh > max_hi) { max_hi = fh; }
        }
        if (sa == 3 || sa == 4) {
            let p_lo = sl_sx_sub(arg, mkneg(tnode));
            if (p_lo == 0) { return 0; }
            sx_op(2, 2, p_lo, 0);
            let fl = 0 - sx_op(3, 1, tnode, 0);
            if (ok_hi == 1 && sx_op(3, 2, 0, 0) == 1 && fl < min_lo) { min_lo = fl; }
        }
    } else {
        if (sa == 4 && iszero(nb) == 0) {
            let m1 = solve_simp(mkadd(nb, mkneg(tnode)));
            if (m1 == 0) { m1 = mkadd(nb, mkneg(tnode)); }
            let p_neg = sl_sx_sub(arg, m1);
            if (p_neg == 0) { return 0; }
            sx_op(2, 2, p_neg, 0);
            let fm = sx_op(3, 1, m1, 0);
            if (ok_hi == 1 && sx_op(3, 2, 0, 0) == 1 && fm < min_lo) { min_lo = fm; }
        }
    }
    if (ok_hi == 1) {
        let qsh = sl_sx_quad_shift_branch(arg, nb, tnode, max_hi, min_lo, v);
        if (qsh != 0) { sx_op(2, 2, qsh, 0); }
    }
    return 1;
}

fn sl_sx_invert_append(u, val, v) {
    let k = nk(u);
    if (k == K_EXP) {
        let s = sl_real_sgn(val);
        if (s == -1 || s == 0) { return 0; }
        let inv = sx_op(1, 1, K_LN, val);
        if (inv == 0) { return 2; }
        let r = sl_sx_sub(na(u), inv);
        if (r == 0) { return 2; }
        sx_op(2, 2, r, 0);
        return 1;
    }
    if (k == K_LN) {
        let inv = sx_op(1, 1, K_EXP, val);
        if (inv == 0) { return 2; }
        let r = sl_sx_sub(na(u), inv);
        if (r == 0) { return 2; }
        sx_op(2, 2, r, 0);
        return 1;
    }
    if (k == K_SQRT) {
        if (sl_real_sgn(val) == -1) { return 0; }
        let r = sl_sx_sub(na(u), mkmul(val, val));
        if (r == 0) { return 2; }
        sx_op(2, 2, r, 0);
        return 1;
    }
    if (k == K_ABS) {
        let sa = sl_real_sgn(val);
        if (sa == -1) { return 0; }
        let arg = na(u);
        if (sa == 0) {
            sx_op(2, 2, arg, 0);
            return 1;
        }
        let r4 = sl_sx_sub(arg, val);
        let r5 = mkadd(arg, val);
        if (r4 == 0 || r5 == 0) { return 2; }
        sx_op(2, 2, r4, 0);
        sx_op(2, 2, r5, 0);
        return 1;
    }
    if (k == K_SIN || k == K_COS || k == K_TAN) {
        return sl_sx_trig_append(u, val, v);
    }
    if (k == K_ASIN) {
        let pih = sl_sx_pi_mul(1, 2);
        if (sl_real_sgn(solve_simp(mkadd(val, mkneg(pih)))) == 1 || sl_real_sgn(solve_simp(mkadd(val, pih))) == -1) { return 0; }
        let cv = sx_op(3, 1, val, 0);
        if (sx_op(3, 2, 0, 0) == 1) {
            if (sl_sx_abs(cv) > 1570796326794897 / 1000000000000000 + 1/10000000000) { return 0; }
        }
        let inv = sx_op(1, 1, K_SIN, val);
        if (inv == 0) { return 2; }
        let sinv = solve_simp(inv);
        if (sinv != 0) { inv = sinv; }
        if (nk(inv) == K_UN) { return 0; }
        let r = sl_sx_sub(na(u), inv);
        if (r == 0) { return 2; }
        sx_op(2, 2, r, 0);
        return 1;
    }
    if (k == K_ACOS) {
        let pi1 = sl_sx_pi_mul(1, 1);
        if (sl_real_sgn(val) == -1 || sl_real_sgn(solve_simp(mkadd(val, mkneg(pi1)))) == 1) { return 0; }
        let cv = sx_op(3, 1, val, 0);
        if (sx_op(3, 2, 0, 0) == 1) {
            if (cv < 0 - 1/10000000000 || cv > 3141592653589793 / 1000000000000000 + 1/10000000000) { return 0; }
        }
        let inv = sx_op(1, 1, K_COS, val);
        if (inv == 0) { return 2; }
        let sinv = solve_simp(inv);
        if (sinv != 0) { inv = sinv; }
        if (nk(inv) == K_UN) { return 0; }
        let r = sl_sx_sub(na(u), inv);
        if (r == 0) { return 2; }
        sx_op(2, 2, r, 0);
        return 1;
    }
    if (k == K_ATAN) {
        let pih2 = sl_sx_pi_mul(1, 2);
        let dhi = solve_simp(mkadd(val, mkneg(pih2)));
        let dlo = solve_simp(mkadd(val, pih2));
        if (is_zero_strong(dhi) == 1 || is_zero_strong(dlo) == 1) { return 0; }
        let shi = sl_real_sgn(dhi);
        let slo = sl_real_sgn(dlo);
        if (shi == 1 || shi == 0 || slo == -1 || slo == 0) { return 0; }
        let inv = sx_op(1, 1, K_TAN, val);
        if (inv == 0) { return 0; }
        let sinv = solve_simp(inv);
        if (sinv != 0) { inv = sinv; }
        if (nk(inv) == K_UN) { return 0; }
        let r = sl_sx_sub(na(u), inv);
        if (r == 0) { return 2; }
        sx_op(2, 2, r, 0);
        return 1;
    }
    if (k == K_UNKNOWN) {
        let nm = ntxt(u);
        if (nm == "sinh") {
            let inv = sp_op(1, 4, val, 0);
            if (inv == 0) { return 2; }
            let r = sl_sx_sub(na(u), inv);
            if (r == 0) { return 2; }
            sx_op(2, 2, r, 0);
            return 1;
        }
        if (nm == "cosh") {
            let dm1 = solve_simp(mkadd(val, mknum(-1, 1)));
            if (dm1 == 0) { dm1 = mkadd(val, mknum(-1, 1)); }
            let sc = sl_real_sgn(dm1);
            if (sc == -1) { return 0; }
            if (sc == 0) {
                sx_op(2, 2, na(u), 0);
                return 1;
            }
            let inv = sp_op(1, 5, val, 0);
            if (inv == 0 || nk(inv) == K_UN) { return 2; }
            let r1 = sl_sx_sub(na(u), inv);
            let r2 = mkadd(na(u), inv);
            if (r1 == 0 || r2 == 0) { return 2; }
            sx_op(2, 2, r1, 0);
            sx_op(2, 2, r2, 0);
            return 1;
        }
        if (nm == "tanh") {
            let dt1 = solve_simp(mkadd(mknum(1, 1), mkneg(val)));
            let dt2 = solve_simp(mkadd(val, mknum(1, 1)));
            if (is_zero_strong(dt1) == 1 || is_zero_strong(dt2) == 1) { return 0; }
            let st1 = sl_real_sgn(dt1);
            let st2 = sl_real_sgn(dt2);
            if (st1 == -1 || st1 == 0 || st2 == -1 || st2 == 0) { return 0; }
            let inv = sp_op(1, 6, val, 0);
            if (inv == 0 || nk(inv) == K_UN) { return 0; }
            let r = sl_sx_sub(na(u), inv);
            if (r == 0) { return 2; }
            sx_op(2, 2, r, 0);
            return 1;
        }
        if (nm == "asinh") {
            let inv = sp_op(1, 1, val, 0);
            if (inv == 0) { return 2; }
            let r = sl_sx_sub(na(u), inv);
            if (r == 0) { return 2; }
            sx_op(2, 2, r, 0);
            return 1;
        }
        if (nm == "acosh") {
            if (sl_real_sgn(val) == -1) { return 0; }
            let inv = sp_op(1, 2, val, 0);
            if (inv == 0) { return 2; }
            let r = sl_sx_sub(na(u), inv);
            if (r == 0) { return 2; }
            sx_op(2, 2, r, 0);
            return 1;
        }
        if (nm == "atanh") {
            let inv = sp_op(1, 3, val, 0);
            if (inv == 0) { return 2; }
            let r = sl_sx_sub(na(u), inv);
            if (r == 0) { return 2; }
            sx_op(2, 2, r, 0);
            return 1;
        }
        return 2;
    }
    if (k == K_POW) {
        return sl_sx_invert_pow(na(u), nnum(u), val);
    }
    if (k == K_POWE) {
        let base = na(u);
        let ex = nb(u);
        let bv = sl_sx_count_var(base, v);
        let ev = sl_sx_count_var(ex, v);
        if (bv > 0 && ev == 0) {
            if (nk(ex) == K_NUM && nden(ex) == 1) { return sl_sx_invert_pow(base, nnum(ex), val); }
            return 2;
        }
        if (ev > 0 && bv == 0) {
            let sv = sl_real_sgn(val);
            let sb = sl_real_sgn(base);
            if (sv == -1 || sv == 0) { return 0; }
            if (sb == -1 || sb == 0 || isone(base)) { return 2; }
            let lv = sl_sx_log_value(base, val);
            if (lv == 0) { return 2; }
            let r6 = sl_sx_sub(ex, lv);
            if (r6 == 0) { return 2; }
            sx_op(2, 2, r6, 0);
            return 1;
        }
        return 2;
    }
    return 2;
}

fn sl_solve_invert_one(u, val, v, depth) {
    sx_op(2, 1, 0, 0);
    sx_op(2, 4, 0, 0);
    let res = sl_sx_invert_append(u, val, v);
    sx_op(2, 3, depth, 0);
    return res;
}

fn sl_solve_invert_list(u, roots, v, depth) {
    sx_op(2, 1, 0, 0);
    sx_op(2, 4, 0, 0);
    let st = 1;
    let any = 0;
    if (roots == 0 || nk(roots) != K_LIST) {
        st = sl_sx_invert_append(u, roots, v);
        if (st == 1) { any = 1; }
    } else {
        let n = sys_nl_op(7, roots, 0, 0);
        let i = 1;
        while (i <= n) {
            let res = sl_sx_invert_append(u, sys_list_at(roots, i), v);
            if (res == 2) { st = 2; }
            else { if (res == 1) { any = 1; } }
            i = i + 1;
        }
    }
    sx_op(2, 3, depth, 0);
    if (st == 2) { return 2; }
    if (any == 1) { return 1; }
    return 0;
}

fn sl_sx_collect_cands(n, v, mode) {
    if (n == 0) { return 0; }
    let k = nk(n);
    let wanted = 0;
    if (mode == 1) {
        if (k == K_SIN || k == K_COS || k == K_TAN) { wanted = 1; }
    } else {
        if (k == K_EXP || k == K_LN || k == K_SQRT || k == K_ABS || k == K_SIN || k == K_COS || k == K_TAN || k == K_ASIN || k == K_ACOS || k == K_ATAN || k == K_POW || k == K_POWE) { wanted = 1; }
        if (k == K_UNKNOWN) {
            let nm = ntxt(n);
            if (nm == "sinh" || nm == "cosh" || nm == "tanh" || nm == "asinh" || nm == "acosh" || nm == "atanh") { wanted = 1; }
        }
    }
    if (wanted == 1 && sl_sx_count_var(n, v) > 0) {
        sx_op(2, 14, n, 0);
    }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        sl_sx_collect_cands(na(n), v, mode);
        sl_sx_collect_cands(nb(n), v, mode);
    } else {
        if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX || k == K_UNKNOWN) {
            sl_sx_collect_cands(na(n), v, mode);
        }
    }
    return 1;
}

fn sl_sx_try_subst(r, v, mode) {
    sx_op(2, 13, 0, 0);
    sl_sx_collect_cands(r, v, mode);
    let nc = sx_op(2, 15, 0, 0);
    let i = 1;
    while (i <= nc) {
        let u = sx_op(2, 16, i, 0);
        let ru = sl_sx_replace(r, u, mkvar("_su"));
        if (ru != 0 && sl_sx_count_var(ru, v) == 0) {
            if (sl_sx_linear_u(ru, "_su") == 1) {
                let uval = sl_sx_make_uval();
                if (uval != 0) {
                    sx_op(2, 6, u, 1);
                    sx_op(2, 7, uval, 0);
                    return 1;
                }
            }
        }
        i = i + 1;
    }
    if (mode == 0) {
        i = 1;
        while (i <= nc) {
            let u2 = sx_op(2, 16, i, 0);
            let ru2 = sl_sx_replace(r, u2, mkvar("_su"));
            if (ru2 != 0 && sl_sx_count_var(ru2, v) == 0) {
                if (sx_op(1, 9, ru2, v) == 1) {
                    sx_op(2, 6, u2, 2);
                    sx_op(2, 7, 0, ru2);
                    return 1;
                }
            }
            i = i + 1;
        }
    }
    return 0;
}

fn sl_sx_has_hard(n, abs_big) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if ((k >= K_SIN && k <= K_ATAN) || k == K_E || k == K_PI || k == K_EULERGAMMA || k == K_POWE || k == K_SGN || k == K_UNKNOWN || k == K_PSI || k == K_APPROX) { return 1; }
    if (abs_big == 1 && (k == K_BIG || k == K_BIGFLOAT || k == K_FLOAT)) { return 1; }
    if (k == K_ADD || k == K_MUL) {
        if (sl_sx_has_hard(na(n), abs_big) == 1) { return 1; }
        return sl_sx_has_hard(nb(n), abs_big);
    }
    if (k == K_POW) { return sl_sx_has_hard(na(n), abs_big); }
    return 0;
}

fn sl_sx_is_atom(n, v, abs_big) {
    if (sl_sx_count_var(n, v) > 0) { return 0; }
    let k = nk(n);
    if (k == K_BIG || k == K_BIGFLOAT || k == K_FLOAT) {
        if (abs_big == 1) { return 1; }
        return 0;
    }
    if (k == K_NUM || k == K_VAR) { return 0; }
    if (k == K_ADD || k == K_MUL || k == K_POW) { return sl_sx_has_hard(n, abs_big); }
    return 1;
}

fn sl_sx_abs_walk(n, v, abs_big) {
    if (n == 0) { return 0; }
    if (sl_sx_is_atom(n, v, abs_big) == 1) {
        return sx_op(2, 11, n, 0);
    }
    let k = nk(n);
    if (k == K_ADD) { return mkadd(sl_sx_abs_walk(na(n), v, abs_big), sl_sx_abs_walk(nb(n), v, abs_big)); }
    if (k == K_MUL) { return mkmul(sl_sx_abs_walk(na(n), v, abs_big), sl_sx_abs_walk(nb(n), v, abs_big)); }
    if (k == K_POW) { return mkpow(sl_sx_abs_walk(na(n), v, abs_big), nnum(n)); }
    if (k == K_POWE) { return mkpowexpr(sl_sx_abs_walk(na(n), v, abs_big), sl_sx_abs_walk(nb(n), v, abs_big)); }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX) {
        return sx_op(1, 1, k, sl_sx_abs_walk(na(n), v, abs_big));
    }
    if (k == K_UNKNOWN) {
        return sp_op(13, n, sl_sx_abs_walk(na(n), v, abs_big), 0);
    }
    if (k == K_PSI) {
        return sp_op(13, n, sl_sx_abs_walk(na(n), v, abs_big), sl_sx_abs_walk(nb(n), v, abs_big));
    }
    return n;
}

fn sl_sx_abstract(root, v, abs_big) {
    sx_op(2, 9, 0, 0);
    sx_op(2, 10, 0, 0);
    if (root == 0) { return 0; }
    let r = sl_sx_abs_walk(root, v, abs_big);
    sx_op(2, 9, 1, 0);
    if (solve_atom_count() > 0 && r != 0) {
        return r;
    }
    sx_op(2, 9, 0, 0);
    return root;
}

fn sl_sx_exp_arg(t) {
    let k = nk(t);
    if (k == K_EXP) { return na(t); }
    if (k == K_POWE && nk(na(t)) == K_E) { return nb(t); }
    if (k == K_MUL) {
        let a = na(t);
        let b = nb(t);
        if (nk(a) == K_EXP && sl_sx_find_kind(b, K_VAR) == 0) { return na(a); }
        if (nk(b) == K_EXP && sl_sx_find_kind(a, K_VAR) == 0) { return na(b); }
        if (nk(a) == K_POWE && nk(na(a)) == K_E && sl_sx_find_kind(b, K_VAR) == 0) { return nb(a); }
        if (nk(b) == K_POWE && nk(na(b)) == K_E && sl_sx_find_kind(a, K_VAR) == 0) { return nb(b); }
    }
    return 0;
}

fn sl_sx_exp_coef(t) {
    let k = nk(t);
    if (k == K_EXP || k == K_POWE) { return mknum(1, 1); }
    let a = na(t);
    let b = nb(t);
    if (nk(a) == K_EXP || (nk(a) == K_POWE && nk(na(a)) == K_E)) { return b; }
    return a;
}

fn sl_sx_try_exp_eq(r) {
    if (r == 0 || nk(r) != K_ADD) { return 0; }
    let t1 = na(r);
    let t2 = nb(r);
    if (nk(t1) == K_ADD || nk(t2) == K_ADD) { return 0; }
    let a1 = sl_sx_exp_arg(t1);
    if (a1 == 0) { return 0; }
    let a2 = sl_sx_exp_arg(t2);
    if (a2 == 0) { return 0; }
    let c1 = sl_sx_exp_coef(t1);
    let c2 = sl_sx_exp_coef(t2);
    let ratio = sx_op(1, 13, mkmul(mkneg(c2), mkpow(c1, -1)), 0);
    if (ratio == 0 || sign(ratio) != 1) { return 0; }
    let diff = mkadd(a1, mkneg(a2));
    if (isone(ratio)) { return diff; }
    return mkadd(diff, mkneg(sx_op(1, 1, K_LN, ratio)));
}

fn sl_solve_prep(e, v, depth) {
    sx_op(1, 7, 0, 0);
    sx_op(2, 1, 0, 0);
    sx_op(2, 6, 0, 0);
    sx_op(2, 7, 0, 0);
    sx_op(2, 8, 0, 0);
    sx_op(2, 9, 0, 0);
    let vn = sx_op(1, 2, v, 0);
    let r = e;
    if (r == 0) { return 0; }
    let ab0 = sl_sx_abstract(r, vn, 0);
    if (solve_atom_count() > 0 && ab0 != 0 && ab0 != r) {
        if (sx_op(1, 8, ab0, vn) == 1) {
            sx_op(2, 8, ab0, 0);
            return 1;
        }
        sx_op(2, 9, 0, 0);
    }
    let cf = sx_op(1, 10, r, 0);
    if (cf != 0) { r = cf; }
    r = sx_op(1, 11, r, 0);
    let ex_eq = sl_sx_try_exp_eq(r);
    if (ex_eq != 0) { r = ex_eq; }
    if (sx_op(1, 8, r, vn) == 1) {
        sx_op(2, 8, r, 0);
        return 1;
    }
    if (sl_sx_try_subst(r, vn, 1) == 1) { return 5; }
    let ab1 = sl_sx_abstract(r, vn, 1);
    if (solve_atom_count() > 0 && ab1 != 0 && ab1 != r) {
        if (sx_op(1, 8, ab1, vn) == 1) {
            sx_op(2, 8, ab1, 0);
            return 1;
        }
        sx_op(2, 9, 0, 0);
    }
    let has_sq_pre = sl_sx_find_kind(r, K_SQRT);
    let re = sx_op(1, 12, r, 0);
    if (re == 0) { re = r; }
    if (has_sq_pre != 0 || sl_sx_find_kind(re, K_SQRT) != 0) {
        let rs = sx_op(1, 13, re, 0);
        if (rs != 0 && rs != re) {
            re = rs;
            let re2 = sx_op(1, 12, re, 0);
            if (re2 != 0) { re = re2; }
        }
    }
    if (sx_op(1, 8, re, vn) == 1) {
        sx_op(2, 8, re, 0);
        return 1;
    }
    r = re;
    if (sl_sx_find_kind(r, K_ABS) != 0) {
        if (sl_sx_split_abs(r) == 1) {
            sx_op(2, 3, depth, 0);
            return 2;
        }
    }
    if (sl_sx_find_kind(r, K_SQRT) != 0) {
        if (sl_sx_split_sqrt(r, vn) == 1) {
            sx_op(2, 3, depth, 0);
            return 2;
        }
    }
    if (sl_sx_try_subst(r, vn, 0) == 1) { return 5; }
    return 0;
}

fn sl_sx_eval_log_walk(cur, pw) {
    if (sx_op(5, 2, 0, 0) == 0 || sx_op(5, 6, 0, 0) == 0) { return 0; }
    if (cur == 0) { sx_op(5, 3, 0, 0); return 0; }
    if (pw == 0) { return 1; }
    let k = nk(cur);
    if (k == K_MUL) {
        sl_sx_eval_log_walk(na(cur), pw);
        if (sx_op(5, 2, 0, 0) == 1 && sx_op(5, 6, 0, 0) != 0) {
            sl_sx_eval_log_walk(nb(cur), pw);
        }
        return 1;
    }
    if (k == K_POW) { return sl_sx_eval_log_walk(na(cur), pw * nnum(cur)); }
    if (k == K_SQRT) { return sl_sx_eval_log_walk(na(cur), pw * (1 / 2)); }
    if (k == K_EXP) {
        let ev = sx_op(4, 7, na(cur), 0);
        if (sx_op(3, 2, 0, 0) == 1) { sx_op(5, 5, pw * ev, 0); }
        else { sx_op(5, 3, 0, 0); }
        return 1;
    }
    if (k == K_POWE && nk(na(cur)) == K_E) {
        let ev2 = sx_op(4, 7, nb(cur), 0);
        if (sx_op(3, 2, 0, 0) == 1) { sx_op(5, 5, pw * ev2, 0); }
        else { sx_op(5, 3, 0, 0); }
        return 1;
    }
    if (k == K_POWE) {
        let va = sx_op(4, 7, na(cur), 0);
        if (sx_op(3, 2, 0, 0) == 1 && va > 0) {
            let vb = sx_op(4, 7, nb(cur), 0);
            if (sx_op(3, 2, 0, 0) == 1) { sx_op(5, 5, pw * vb * sx_op(4, 13, va, 0), 0); return 1; }
        }
        sx_op(5, 3, 0, 0);
        return 0;
    }
    let v = sx_op(4, 7, cur, 0);
    if (sx_op(3, 2, 0, 0) != 1) { sx_op(5, 3, 0, 0); return 0; }
    if (v == 0) {
        if (pw > 0) { sx_op(5, 4, 0, 0); return 1; }
        sx_op(5, 3, 0, 0);
        return 0;
    }
    if (v < 0) {
        if (pw != sx_op(3, 3, pw, 0)) { sx_op(5, 3, 0, 0); return 0; }
        if (sl_sx_abs(pw) % 2 == 1) { sx_op(5, 4, -1, 0); }
    }
    if (sx_op(5, 2, 0, 0) == 1) {
        sx_op(5, 5, pw * sx_op(4, 13, sl_sx_abs(v), 0), 0);
    }
    return 1;
}

fn sl_sx_eval_log_term(t) {
    sx_op(5, 1, 0, 0);
    if (t == 0) { sx_op(5, 3, 0, 0); return 0; }
    sl_sx_eval_log_walk(t, 1);
    return sx_op(5, 2, 0, 0);
}

fn sl_sx_mul_cancel(e) {
    if (e == 0) { return 0; }
    if (nk(e) == K_MUL) {
        let r1 = sl_sx_mul_cancel(na(e));
        let r2 = sl_sx_mul_cancel(nb(e));
        let hz = 0;
        let bad = 0;
        let nnz = 0;
        if (r1 % 2 == 1 || r2 % 2 == 1) { hz = 1; }
        let b1 = (r1 - (r1 % 2)) / 2;
        let b2 = (r2 - (r2 % 2)) / 2;
        if (b1 % 2 == 1 || b2 % 2 == 1) { bad = 2; }
        if (r1 >= 4 || r2 >= 4) { nnz = 4; }
        return hz + bad + nnz;
    }
    if (nk(e) == K_ADD) {
        let cc = sl_sx_check_exp_cancel(e);
        if (cc == 1) { return 5; }
        if (cc == -1) { return 0; }
        return 4;
    }
    if (sl_sx_eval_log_term(e) == 0) { return 6; }
    if (sx_op(5, 6, 0, 0) == 0) { return 5; }
    return 0;
}

fn sl_sx_check_exp_cancel(e) {
    if (e == 0) { return 0; }
    let k = nk(e);
    if (k == K_ADD) {
        if (sl_sx_add_count(e) == 2) {
            let t1 = sl_sx_add_nth(e, 1, 0);
            let t2 = sl_sx_add_nth(e, 2, 0);
            if (sl_sx_eval_log_term(t1) == 1) {
                let s1 = sx_op(5, 6, 0, 0);
                let l1 = sx_op(5, 7, 0, 0);
                if (sl_sx_eval_log_term(t2) == 1) {
                    let s2 = sx_op(5, 6, 0, 0);
                    let l2 = sx_op(5, 7, 0, 0);
                    if (s1 == 0 && s2 == 0) { return 1; }
                    if (s1 == 0 - s2 && s1 != 0) {
                        let dl = sl_sx_abs(l1 - l2);
                        if (dl <= 1 / 1000000000) { return 1; }
                        if (dl > 1 / 1000000) { return -1; }
                        return 0;
                    }
                    if (s1 == s2 && s1 != 0) { return -1; }
                }
            }
        }
        return 0;
    }
    if (k == K_MUL) {
        let m = sl_sx_mul_cancel(e);
        let hz = m % 2;
        let bad = ((m - hz) / 2) % 2;
        if (hz == 1 && bad == 0) { return 1; }
        if (m < 4) { return -1; }
    }
    return 0;
}

fn sl_sys_check_param(e) {
    let ex_diff = sl_sx_try_exp_eq(e);
    if (ex_diff != 0) {
        let ev = sx_op(4, 7, ex_diff, 0);
        if (sx_op(3, 2, 0, 0) == 1) {
            if (sl_sx_abs(ev) <= 1 / 100000000) { return 1; }
            return -1;
        }
    }
    if (laplace_main(26, e, 0, 0) == 0) {
        let ce = sl_sx_check_exp_cancel(e);
        if (ce != 0) { return ce; }
    }
    return sx_op(4, 10, e, 0);
}

fn sl_sx_verify_one(cand, orig, vname) {
    sx_op(4, 1, vname, 0);
    let ev = sx_op(4, 2, cand, orig);
    if (ev == -1) { return -2; }
    let has_flt = 0;
    if (sl_sys_has_float(cand) == 1 || sl_sys_has_float(orig) == 1) { has_flt = 1; }
    let nd = sx_op(4, 3, 0, 0);
    let i = 1;
    while (i <= nd) {
        sx_op(4, 5, vname, cand);
        let d = sx_op(4, 6, sx_op(4, 4, i, 0), 0);
        if (d == 0) { return -2; }
        let d2 = sx_op(4, 18, d, 0);
        if (d2 < 0) { return -2; }
        if (d2 > 0) { d = d2; }
        if (sx_op(4, 8, d, 0) == 1) { return -2; }
        let dv = sx_op(4, 7, d, 0);
        let st = sx_op(3, 2, 0, 0);
        if (st == 1) {
            if (sl_sx_abs(dv) <= 1 / 1000000000000) { return -2; }
        } else {
            if (st == 2) {
                if (sx_op(4, 10, d, 1) != 1) { return -2; }
            } else {
                return -2;
            }
        }
        i = i + 1;
    }
    if (has_flt == 1 && ev == 1) { return 1; }
    sx_op(4, 5, vname, cand);
    let r = sx_op(4, 6, orig, 0);
    if (r == 0) { return 0; }
    let r2 = sx_op(4, 18, r, 0);
    if (r2 < 0) { return 0; }
    if (r2 > 0) { r = r2; }
    if (iszero(r) == 0) {
        let ex = sx_op(1, 12, r, 0);
        if (ex != 0) {
            let r3 = sx_op(4, 18, ex, 0);
            if (r3 < 0) { return 0; }
            if (r3 > 0) { r = r3; }
        }
    }
    if (iszero(r)) { return 1; }
    let rs = sx_op(4, 9, r, 0);
    if (rs == 1 || rs == -1) { return 0; }
    if (rs == 0) { return 1; }
    let rv = sx_op(4, 7, r, 0);
    let st2 = sx_op(3, 2, 0, 0);
    if (st2 == 1) {
        let rsc = 1;
        let cvf = sx_op(4, 7, cand, 0);
        if (sx_op(3, 2, 0, 0) == 1 && sl_sx_abs(cvf) > rsc) { rsc = sl_sx_abs(cvf); }
        if (nk(orig) == K_ADD) {
            sx_op(4, 5, vname, cand);
            let oa = sx_op(4, 6, na(orig), 0);
            if (oa != 0) {
                let oav = sx_op(4, 7, oa, 0);
                if (sx_op(3, 2, 0, 0) == 1 && sl_sx_abs(oav) > rsc) { rsc = sl_sx_abs(oav); }
            }
        }
        if (has_flt == 1) {
            if (sl_sx_abs(rv) <= (1 / 100000000) * rsc) { return 1; }
            return 0;
        }
        if (sl_sx_abs(rv) <= (1 / 100000000000) * rsc) { return 1; }
        return 0;
    }
    if (st2 == 2) {
        if (sx_op(4, 10, r, 0) == 1) { return 1; }
        return 0;
    }
    if (sl_sx_check_exp_cancel(r) == 1) { return 1; }
    return 0;
}

fn sl_sx_verify(cand, orig, vname) {
    if (sl_sx_count_var(cand, "_k") > 0) {
        let k_pass = 0;
        let k_nz = 0;
        let ki = 1;
        while (ki <= 9 && k_nz == 0 && k_pass < 3) {
            let kv = 0;
            if (ki == 2) { kv = 1; }
            else { if (ki == 3) { kv = -1; } else { if (ki == 4) { kv = 2; } else { if (ki == 5) { kv = -2; } else { if (ki == 6) { kv = 3; } else { if (ki == 7) { kv = -3; } else { if (ki == 8) { kv = 4; } else { if (ki == 9) { kv = -4; } } } } } } } }
            sx_op(4, 5, "_k", mknum(kv, 1));
            let ck = sx_op(4, 6, cand, 0);
            if (ck == 0) {
                k_nz = k_nz + 1;
            } else {
                let ck2 = sx_op(4, 18, ck, 0);
                if (ck2 > 0) { ck = ck2; }
                let vo = sl_sx_verify_one(ck, orig, vname);
                if (vo == 1) { k_pass = k_pass + 1; }
                else { if (vo != -2) { k_nz = k_nz + 1; } }
            }
            ki = ki + 1;
        }
        if (k_nz == 0 && k_pass >= 3) { return 1; }
        return 0;
    }
    if (sl_sx_verify_one(cand, orig, vname) == 1) { return 1; }
    return 0;
}

fn sl_solve_atom_subst(roots) {
    if (roots == 0 || nk(roots) != K_LIST) { return roots; }
    sx_op(4, 15, 0, 0);
    let n = sys_nl_op(7, roots, 0, 0);
    let i = 1;
    while (i <= n) {
        let r = sys_list_at(roots, i);
        let sr = sx_op(4, 14, r, 0);
        if (sr == 0) {
            if (alg_op(62, 1, r, 0) == 0) {
                sx_op(4, 16, r, 0);
            }
        } else {
            let s2 = sx_op(4, 18, sr, 0);
            if (s2 > 0) { sr = s2; }
            if (alg_op(62, 1, sr, 0) == 0) {
                sx_op(4, 16, sr, 0);
            }
        }
        i = i + 1;
    }
    return sx_op(4, 17, 0, 0);
}

fn sl_solve_filter(roots, orig, vname) {
    if (roots == 0 || nk(roots) != K_LIST) { return roots; }
    sx_op(4, 15, 0, 0);
    let n = sys_nl_op(7, roots, 0, 0);
    let i = 1;
    while (i <= n) {
        let c = sys_list_at(roots, i);
        if (sl_sx_verify(c, orig, vname) == 1) {
            sx_op(4, 16, c, 0);
        }
        i = i + 1;
    }
    return sx_op(4, 17, 0, 0);
}

fn sl_cs_p_add(a, b) {
    let la = cs_op(6, 5, a, 0);
    let lb = cs_op(6, 5, b, 0);
    let len = la;
    if (lb > len) { len = lb; }
    let dst = cs_op(6, 4, len, 0);
    cs_op(6, 7, dst, 0);
    let i = 0;
    while (i < len) {
        let ca = 0;
        let cb = 0;
        if (i < la) { ca = cs_op(6, 6, a, i); }
        if (i < lb) { cb = cs_op(6, 6, b, i); }
        let s = 0;
        if (ca == 0 || iszero(ca)) { s = cb; }
        else {
            if (cb == 0 || iszero(cb)) { s = ca; }
            else { s = mkadd(ca, cb); }
        }
        if (s == 0) { s = mknum(0, 1); }
        cs_op(6, 8, i, s);
        i = i + 1;
    }
    return dst;
}

fn sl_cs_p_mul(a, b) {
    let la = cs_op(6, 5, a, 0);
    let lb = cs_op(6, 5, b, 0);
    let len = la + lb - 1;
    if (len > 25) { return 0; }
    let dst = cs_op(6, 4, len, 0);
    cs_op(6, 7, dst, 0);
    let i = 0;
    while (i < la) {
        let ca = cs_op(6, 6, a, i);
        if (iszero(ca) == 0) {
            let j = 0;
            while (j < lb) {
                let cb = cs_op(6, 6, b, j);
                if (iszero(cb) == 0) {
                    let pr = mkmul(ca, cb);
                    if (pr == 0) { return 0; }
                    let cur = cs_op(6, 6, dst, i + j);
                    if (iszero(cur)) { cs_op(6, 8, i + j, pr); }
                    else {
                        let s = mkadd(cur, pr);
                        if (s == 0) { return 0; }
                        cs_op(6, 8, i + j, s);
                    }
                }
                j = j + 1;
            }
        }
        i = i + 1;
    }
    return dst;
}

fn sl_cs_p_pow(a, e) {
    if (e < 0 || e > 24) { return 0; }
    if (e == 0) { return cs_op(6, 2, mknum(1, 1), 0); }
    if (e == 1) { return a; }
    let acc = cs_op(6, 2, mknum(1, 1), 0);
    let base = a;
    let exp = e;
    while (exp > 0) {
        if (exp % 2 == 1) {
            acc = sl_cs_p_mul(acc, base);
            if (acc == 0) { return 0; }
        }
        exp = (exp - (exp % 2)) / 2;
        if (exp > 0) {
            base = sl_cs_p_mul(base, base);
            if (base == 0) { return 0; }
        }
    }
    return acc;
}

fn sl_cs_prep_walk(n, vn) {
    if (cs_op(6, 9, n, vn) == 0) { return cs_op(6, 2, n, 0); }
    let k = nk(n);
    if (k == K_VAR) { return cs_op(6, 3, 0, 0); }
    if (k == K_ADD || k == K_MUL) {
        let sa = sl_cs_prep_walk(na(n), vn);
        if (sa == 0) { return 0; }
        let sb = sl_cs_prep_walk(nb(n), vn);
        if (sb == 0) { return 0; }
        if (k == K_ADD) { return sl_cs_p_add(sa, sb); }
        return sl_cs_p_mul(sa, sb);
    }
    if (k == K_POW) {
        if (nden(n) != 1 || nnum(n) < 0 || nnum(n) > 24) { return 0; }
        let sa = sl_cs_prep_walk(na(n), vn);
        if (sa == 0) { return 0; }
        return sl_cs_p_pow(sa, nnum(n));
    }
    if (k == K_POWE) {
        let eb = nb(n);
        if (cs_op(6, 9, eb, vn) == 1 || nk(eb) != K_NUM || nden(eb) != 1 || nnum(eb) < 0 || nnum(eb) > 24) { return 0; }
        let sa = sl_cs_prep_walk(na(n), vn);
        if (sa == 0) { return 0; }
        return sl_cs_p_pow(sa, nnum(eb));
    }
    return 0;
}

fn sl_cs_prep_general(e, v) {
    cs_op(6, 1, 0, 0);
    if (e == 0) { return 0; }
    let vn = cs_op(6, 10, v, 0);
    let slot = sl_cs_prep_walk(e, vn);
    if (slot == 0) { return 0; }
    return cs_op(6, 11, slot, 0);
}

fn sl_nz_eval_r(deg, zr, zi, arr, is_deriv) {
    let rr = cs_op(7, 3, arr, deg + 1);
    let ri = cs_op(7, 4, arr, deg + 1);
    if (is_deriv == 1) { rr = deg * rr; ri = deg * ri; }
    let k = deg;
    if (is_deriv == 1) { k = deg - 1; }
    while (k >= 1) {
        let nr = rr * zr - ri * zi;
        let ni = rr * zi + ri * zr;
        if (is_deriv == 1) {
            rr = nr + k * cs_op(7, 3, arr, k + 1);
            ri = ni + k * cs_op(7, 4, arr, k + 1);
        } else {
            rr = nr + cs_op(7, 3, arr, k);
            ri = ni + cs_op(7, 4, arr, k);
        }
        k = k - 1;
    }
    return rr;
}

fn sl_nz_eval_i(deg, zr, zi, arr, is_deriv) {
    let rr = cs_op(7, 3, arr, deg + 1);
    let ri = cs_op(7, 4, arr, deg + 1);
    if (is_deriv == 1) { rr = deg * rr; ri = deg * ri; }
    let k = deg;
    if (is_deriv == 1) { k = deg - 1; }
    while (k >= 1) {
        let nr = rr * zr - ri * zi;
        let ni = rr * zi + ri * zr;
        if (is_deriv == 1) {
            rr = nr + k * cs_op(7, 3, arr, k + 1);
            ri = ni + k * cs_op(7, 4, arr, k + 1);
        } else {
            rr = nr + cs_op(7, 3, arr, k);
            ri = ni + cs_op(7, 4, arr, k);
        }
        k = k - 1;
    }
    return ri;
}

fn sl_cs_calc_scale(deg) {
    let rmax = 0;
    let k = 0;
    while (k < deg) {
        let cr = cs_op(7, 3, 1, k + 1);
        let ci = cs_op(7, 4, 1, k + 1);
        let mag = cs_op(7, 8, 1, cr * cr + ci * ci);
        if (mag > 0 && cs_op(7, 8, 5, mag) == 1) {
            let rk = cs_op(7, 8, 3, cs_op(7, 8, 2, mag) / (deg - k));
            if (cs_op(7, 8, 5, rk) == 1 && rk > rmax) { rmax = rk; }
        }
        k = k + 1;
    }
    if (rmax <= 0 || cs_op(7, 8, 5, rmax) == 0) { return 1; }
    return rmax;
}

fn sl_cs_build_scaled(deg, scale_r) {
    cs_op(7, 1, 2, 0);
    let k = 0;
    while (k <= deg) {
        cs_op(7, 2, 2, 0);
        cs_op(7, 5, cs_op(7, 3, 1, k + 1), cs_op(7, 4, 1, k + 1));
        k = k + 1;
    }
    let rp = 1;
    k = deg - 1;
    while (k >= 0) {
        rp = rp * scale_r;
        if (rp != 0 && cs_op(7, 8, 5, rp) == 1) {
            cs_op(7, 2, 2, k + 1);
            cs_op(7, 5, cs_op(7, 3, 2, k + 1) / rp, cs_op(7, 4, 2, k + 1) / rp);
        }
        k = k - 1;
    }
    return 1;
}

fn sl_cs_dk_solve_scaled(deg, scale_r) {
    cs_op(7, 1, 3, 0);
    let sr = 1;
    let si = 0;
    let k = 1;
    while (k <= deg) {
        cs_op(7, 2, 3, 0);
        cs_op(7, 5, sr, si);
        let nsr = sr * (4 / 10) - si * (9 / 10);
        let nsi = sr * (9 / 10) + si * (4 / 10);
        sr = nsr;
        si = nsi;
        k = k + 1;
    }
    let iter = 0;
    let maxd = 1;
    while (iter < 240 && maxd >= 1 / 10000000000000) {
        maxd = 0;
        k = 1;
        while (k <= deg) {
            let zr = cs_op(7, 3, 3, k);
            let zi = cs_op(7, 4, 3, k);
            let pr = sl_nz_eval_r(deg, zr, zi, 2, 0);
            let pi = sl_nz_eval_i(deg, zr, zi, 2, 0);
            let dr = 1;
            let di = 0;
            let j = 1;
            while (j <= deg) {
                if (j != k) {
                    let xr = zr - cs_op(7, 3, 3, j);
                    let xi = zi - cs_op(7, 4, 3, j);
                    let ndr = dr * xr - di * xi;
                    let ndi = dr * xi + di * xr;
                    dr = ndr;
                    di = ndi;
                }
                j = j + 1;
            }
            let den = dr * dr + di * di;
            let qr = 0;
            let qi = 0;
            if (den != 0 && cs_op(7, 8, 5, den) == 1) {
                qr = (pr * dr + pi * di) / den;
                qi = (pi * dr - pr * di) / den;
            }
            cs_op(7, 2, 3, k);
            cs_op(7, 5, zr - qr, zi - qi);
            let zmag = cs_op(7, 8, 1, zr * zr + zi * zi);
            if (zmag < 1) { zmag = 1; }
            let dmag = cs_op(7, 8, 1, qr * qr + qi * qi) / zmag;
            if (dmag > maxd) { maxd = dmag; }
            k = k + 1;
        }
        iter = iter + 1;
    }
    k = 1;
    while (k <= deg) {
        cs_op(7, 2, 3, k);
        cs_op(7, 5, cs_op(7, 3, 3, k) * scale_r, cs_op(7, 4, 3, k) * scale_r);
        k = k + 1;
    }
    return 1;
}

fn sl_cs_refine_newton(deg, k) {
    let zr = cs_op(7, 3, 3, k);
    let zi = cs_op(7, 4, 3, k);
    let it = 0;
    while (it < 16) {
        let pr = sl_nz_eval_r(deg, zr, zi, 1, 0);
        let pi = sl_nz_eval_i(deg, zr, zi, 1, 0);
        let pm = cs_op(7, 8, 1, pr * pr + pi * pi);
        if (pm == 0) { it = 16; }
        else {
            let ddr = sl_nz_eval_r(deg, zr, zi, 1, 1);
            let ddi = sl_nz_eval_i(deg, zr, zi, 1, 1);
            let dm = ddr * ddr + ddi * ddi;
            if (dm == 0) { it = 16; }
            else {
                let nr = zr - (pr * ddr + pi * ddi) / dm;
                let ni = zi - (pi * ddr - pr * ddi) / dm;
                let npr = sl_nz_eval_r(deg, nr, ni, 1, 0);
                let npi = sl_nz_eval_i(deg, nr, ni, 1, 0);
                let npm = cs_op(7, 8, 1, npr * npr + npi * npi);
                if (cs_op(7, 8, 5, npm) == 1 && npm < pm) { zr = nr; zi = ni; }
                else { it = 16; }
            }
        }
        it = it + 1;
    }
    cs_op(7, 2, 3, k);
    cs_op(7, 5, zr, zi);
    return 1;
}

fn sl_cs_try_shift_cluster(deg, c0_val) {
    cs_op(7, 1, 6, 0);
    let k = 0;
    while (k <= deg) {
        cs_op(7, 2, 6, 0);
        cs_op(7, 5, cs_op(1, 1, k, 0), 0);
        k = k + 1;
    }
    let cnode = mknum(c0_val, 1);
    let i = 1;
    while (i <= deg) {
        let j = deg - 1;
        while (j >= i - 1) {
            let prod = mkmul(cnode, cs_op(7, 3, 6, j + 2));
            let sum = sx_op(4, 18, mkadd(cs_op(7, 3, 6, j + 1), prod), 0);
            if (sum <= 0) { return 0; }
            cs_op(7, 2, 6, j + 1);
            cs_op(7, 5, sum, 0);
            j = j - 1;
        }
        i = i + 1;
    }
    cs_op(7, 1, 4, 0);
    k = 0;
    while (k <= deg) {
        cs_op(7, 2, 4, 0);
        cs_op(7, 5, cs_op(7, 3, 1, k + 1), cs_op(7, 4, 1, k + 1));
        k = k + 1;
    }
    cs_op(7, 1, 1, 0);
    k = 0;
    while (k <= deg) {
        if (cs_op(7, 6, cs_op(7, 3, 6, k + 1), 0) == 0) { return 0; }
        cs_op(7, 2, 1, 0);
        cs_op(7, 5, cs_op(7, 7, 1, 0), cs_op(7, 7, 2, 0));
        k = k + 1;
    }
    let lr = cs_op(7, 3, 1, deg + 1);
    let li = cs_op(7, 4, 1, deg + 1);
    let lden = lr * lr + li * li;
    if (lden == 0) { return 0; }
    k = 0;
    while (k <= deg) {
        let ar = cs_op(7, 3, 1, k + 1);
        let ai = cs_op(7, 4, 1, k + 1);
        cs_op(7, 2, 1, k + 1);
        cs_op(7, 5, (ar * lr + ai * li) / lden, (ai * lr - ar * li) / lden);
        k = k + 1;
    }
    let sr2 = sl_cs_calc_scale(deg);
    let rmin = sr2;
    k = 0;
    while (k < deg) {
        let cr = cs_op(7, 3, 1, k + 1);
        let ci = cs_op(7, 4, 1, k + 1);
        let m2 = cs_op(7, 8, 1, cr * cr + ci * ci);
        if (m2 > 0 && cs_op(7, 8, 5, m2) == 1) {
            let rk2 = cs_op(7, 8, 3, cs_op(7, 8, 2, m2) / (deg - k));
            if (cs_op(7, 8, 5, rk2) == 1 && rk2 > 0 && rk2 < rmin) { rmin = rk2; }
        }
        k = k + 1;
    }
    if (rmin > 0 && rmin < sr2) { sr2 = rmin; }
    cs_op(7, 1, 5, 0);
    k = 1;
    while (k <= deg) {
        cs_op(7, 2, 5, 0);
        cs_op(7, 5, cs_op(7, 3, 3, k), cs_op(7, 4, 3, k));
        k = k + 1;
    }
    sl_cs_build_scaled(deg, sr2);
    sl_cs_dk_solve_scaled(deg, sr2);
    k = 1;
    while (k <= deg) {
        sl_cs_refine_newton(deg, k);
        let yr = cs_op(7, 3, 3, k);
        let yi = cs_op(7, 4, 3, k);
        let ym = cs_op(7, 8, 1, yr * yr + yi * yi);
        if (ym < sl_sx_abs(c0_val) * (1 / 10)) {
            let best = 1;
            let bestd = -1;
            let cand_r = c0_val + yr;
            let cand_i = yi;
            let p = 1;
            while (p <= deg) {
                let dr = cs_op(7, 3, 5, p) - cand_r;
                let di = cs_op(7, 4, 5, p) - cand_i;
                let dd = dr * dr + di * di;
                if (bestd < 0 || dd < bestd) { bestd = dd; best = p; }
                p = p + 1;
            }
            cs_op(7, 2, 5, best);
            cs_op(7, 5, cand_r, cand_i);
        }
        k = k + 1;
    }
    cs_op(7, 1, 3, 0);
    k = 1;
    while (k <= deg) {
        cs_op(7, 2, 3, 0);
        cs_op(7, 5, cs_op(7, 3, 5, k), cs_op(7, 4, 5, k));
        k = k + 1;
    }
    cs_op(7, 1, 1, 0);
    k = 1;
    while (k <= deg + 1) {
        cs_op(7, 2, 1, 0);
        cs_op(7, 5, cs_op(7, 3, 4, k), cs_op(7, 4, 4, k));
        k = k + 1;
    }
    return 1;
}

fn sl_cs_numeric_roots(deg) {
    if (deg < 3 || deg > 16) { return 0; }
    cs_op(7, 1, 1, 0);
    cs_op(7, 7, 4, 0);
    let k = 0;
    while (k <= deg) {
        if (cs_op(7, 6, cs_op(1, 1, k, 0), 1) == 0) { return 0; }
        cs_op(7, 2, 1, 0);
        cs_op(7, 5, cs_op(7, 7, 1, 0), cs_op(7, 7, 2, 0));
        k = k + 1;
    }
    let lr = cs_op(7, 3, 1, deg + 1);
    let li = cs_op(7, 4, 1, deg + 1);
    let lden = lr * lr + li * li;
    if (lden == 0) { return 0; }
    k = 0;
    while (k <= deg) {
        let ar = cs_op(7, 3, 1, k + 1);
        let ai = cs_op(7, 4, 1, k + 1);
        cs_op(7, 2, 1, k + 1);
        cs_op(7, 5, (ar * lr + ai * li) / lden, (ai * lr - ar * li) / lden);
        k = k + 1;
    }
    let c0_zero = iszero(cs_op(1, 1, 0, 0));
    let scale_r = sl_cs_calc_scale(deg);
    sl_cs_build_scaled(deg, scale_r);
    sl_cs_dk_solve_scaled(deg, scale_r);
    k = 1;
    while (k <= deg) {
        sl_cs_refine_newton(deg, k);
        k = k + 1;
    }
    let has_im = cs_op(7, 7, 3, 0);
    if (has_im == 0) {
        cs_op(7, 1, 7, 0);
        k = 1;
        while (k <= deg) {
            let zr0 = cs_op(7, 3, 3, k);
            if (sl_sx_abs(zr0) > 10 && sl_sx_abs(zr0) < 1000000000) {
                let c0 = cs_op(7, 8, 4, zr0);
                if (c0 != 0) {
                    let seen = 0;
                    let nt = cs_op(7, 7, 5, 0);
                    let ti = 1;
                    while (ti <= nt && seen == 0) {
                        if (cs_op(7, 3, 7, ti) == c0) { seen = 1; }
                        ti = ti + 1;
                    }
                    if (seen == 0) {
                        let close = 0;
                        let p = 1;
                        while (p <= deg) {
                            if (p != k) {
                                let dx = cs_op(7, 3, 3, p) - zr0;
                                let dy = cs_op(7, 4, 3, p) - cs_op(7, 4, 3, k);
                                if (cs_op(7, 8, 1, dx * dx + dy * dy) < sl_sx_abs(zr0) * (1 / 4)) { close = 1; }
                            }
                            p = p + 1;
                        }
                        if (close == 1) {
                            cs_op(7, 2, 7, 0);
                            cs_op(7, 5, c0, 0);
                            sl_cs_try_shift_cluster(deg, c0);
                        }
                    }
                }
            }
            k = k + 1;
        }
    }
    k = 1;
    while (k <= deg) {
        let zr = cs_op(7, 3, 3, k);
        let zi = cs_op(7, 4, 3, k);
        let zsc = sl_sx_abs(zr);
        if (zsc < 1) { zsc = 1; }
        let itol = (1 / 100000000000) * zsc;
        if (has_im == 1) { itol = (1 / 1000000000000) * zsc; }
        if (sl_sx_abs(zi) < itol) { zi = 0; }
        if (zi != 0) {
            let isc2 = sl_sx_abs(zi);
            if (isc2 < 1) { isc2 = 1; }
            if (sl_sx_abs(zr) < (1 / 1000000000000) * isc2) { zr = 0; }
        }
        if (c0_zero == 1 && sl_sx_abs(zr) < 1 / 1000000000000) { zr = 0; }
        cs_op(7, 2, 3, k);
        cs_op(7, 5, zr, zi);
        k = k + 1;
    }
    if (has_im == 0) {
        let a = 1;
        while (a <= deg) {
            let ai = cs_op(7, 4, 3, a);
            if (ai < 0) {
                let ar = cs_op(7, 3, 3, a);
                let best_b = 0;
                let best_d = -1;
                let b = 1;
                while (b <= deg) {
                    let bi = cs_op(7, 4, 3, b);
                    if (bi > 0) {
                        let dr = sl_sx_abs(ar - cs_op(7, 3, 3, b));
                        let di = sl_sx_abs(ai + bi);
                        let rsc = sl_sx_abs(ar);
                        if (rsc < 1) { rsc = 1; }
                        let isc = sl_sx_abs(ai);
                        if (isc < 1) { isc = 1; }
                        if (dr <= (1 / 1000) * rsc && di <= (1 / 1000) * isc && (best_d < 0 || dr + di < best_d)) {
                            best_d = dr + di;
                            best_b = b;
                        }
                    }
                    b = b + 1;
                }
                if (best_b != 0) {
                    let rm = (ar + cs_op(7, 3, 3, best_b)) / 2;
                    let im = (sl_sx_abs(ai) + sl_sx_abs(cs_op(7, 4, 3, best_b))) / 2;
                    cs_op(7, 2, 3, a);
                    cs_op(7, 5, rm, 0 - im);
                    cs_op(7, 2, 3, best_b);
                    cs_op(7, 5, rm, im);
                }
            }
            a = a + 1;
        }
    }
    let i = 2;
    while (i <= deg) {
        let xr = cs_op(7, 3, 3, i);
        let xi = cs_op(7, 4, 3, i);
        let j = i - 1;
        let moving = 1;
        while (j >= 1 && moving == 1) {
            let jr = cs_op(7, 3, 3, j);
            let ji = cs_op(7, 4, 3, j);
            let x_before = 0;
            if (xi == 0 && ji != 0) { x_before = 1; }
            else {
                if (xi == 0 && ji == 0) {
                    if (xr < jr) { x_before = 1; }
                } else {
                    if (xi != 0 && ji != 0) {
                        x_before = sl_ro_a2_cx_before(xr, xi, jr, ji);
                    }
                }
            }
            if (x_before == 0) { moving = 0; }
            else {
                cs_op(7, 2, 3, j + 1);
                cs_op(7, 5, jr, ji);
                j = j - 1;
            }
        }
        cs_op(7, 2, 3, j + 1);
        cs_op(7, 5, xr, xi);
        i = i + 1;
    }
    cs_op(2, 1, 0, 0);
    k = 1;
    while (k <= deg) {
        let zr = cs_op(7, 3, 3, k);
        let zi = cs_op(7, 4, 3, k);
        if (zi == 0) {
            cs_op(2, 2, cs_op(7, 8, 6, zr), 0);
        } else {
            cs_op(2, 2, cs_op(3, 5, cs_op(7, 8, 6, zr), cs_op(7, 8, 6, zi)), 0);
        }
        k = k + 1;
    }
    return cs_op(2, 3, 0, 0);
}
