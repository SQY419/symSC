# Advanced Linear Algebra suite for symSC (Task 2).
# trace, rref, rank, inv, nullspace, charpoly, eigenvals, eigenvects.

native la_op(op, a, b, c);
native sp_op(op, a, b, c);
native is_zero_strong(e);

# Gauss-Jordan elimination to RREF on columns 1..piv_cols of the active la_buf frame
# (updating all total_cols columns in-place). Returns exact generic rank.
fn sl_la_gj_elim(rows, piv_cols) {
    let total_cols = la_op(3, 1, 0, 0);
    let r = 1;
    let c = 1;
    while (r <= rows && c <= piv_cols) {
        let p = r;
        while (p <= rows && is_zero_strong(la_op(4, p, c, 0)) == 1) {
            p = p + 1;
        }
        if (p <= rows) {
            if (p != r) {
                let sj = 1;
                while (sj <= total_cols) {
                    let tv = la_op(4, r, sj, 0);
                    la_op(5, r, sj, la_op(4, p, sj, 0));
                    la_op(5, p, sj, tv);
                    sj = sj + 1;
                }
            }
            let piv = la_op(4, r, c, 0);
            let inv_piv = la_op(8, mkpow(piv, -1), 0, 0);
            la_op(5, r, c, mknum(1, 1));
            let j = c + 1;
            while (j <= total_cols) {
                let rj = la_op(4, r, j, 0);
                if (is_zero_strong(rj) == 0) {
                    la_op(5, r, j, la_op(8, mkmul(rj, inv_piv), 0, 0));
                } else {
                    la_op(5, r, j, mknum(0, 1));
                }
                j = j + 1;
            }
            let i = 1;
            while (i <= rows) {
                if (i != r) {
                    let factor = la_op(4, i, c, 0);
                    if (is_zero_strong(factor) == 0) {
                        la_op(5, i, c, mknum(0, 1));
                        let k = c + 1;
                        while (k <= total_cols) {
                            let rk_val = la_op(4, r, k, 0);
                            if (is_zero_strong(rk_val) == 0) {
                                let sub = mkadd(la_op(4, i, k, 0), mkneg(mkmul(factor, rk_val)));
                                let sv = la_op(8, sub, 0, 0);
                                if (is_zero_strong(sv) == 1) {
                                    sv = mknum(0, 1);
                                }
                                la_op(5, i, k, sv);
                            }
                            k = k + 1;
                        }
                    } else {
                        la_op(5, i, c, mknum(0, 1));
                    }
                }
                i = i + 1;
            }
            r = r + 1;
        }
        c = c + 1;
    }
    return r - 1;
}

fn sl_la_row_piv_col(r, cols) {
    let c = 1;
    while (c <= cols) {
        if (is_zero_strong(la_op(4, r, c, 0)) == 0) {
            return c;
        }
        c = c + 1;
    }
    return 0;
}

fn sl_la_is_piv_col(col, rk, cols) {
    let r = 1;
    while (r <= rk) {
        if (sl_la_row_piv_col(r, cols) == col) {
            return 1;
        }
        r = r + 1;
    }
    return 0;
}

# Tolerance-aware partial-pivoting Gauss-Jordan RREF for float-eigenvalue (A - lam*I).
fn sl_la_gj_elim_num(n) {
    let scale = mknum(0, 1);
    let i = 1;
    while (i <= n) {
        let j = 1;
        while (j <= n) {
            let nv = la_op(23, 3, la_op(4, i, j, 0), 0);
            la_op(5, i, j, nv);
            if (la_op(23, 1, nv, scale) == 1) {
                scale = nv;
            }
            j = j + 1;
        }
        i = i + 1;
    }
    let r = 1;
    let c = 1;
    while (r <= n && c <= n) {
        let best_p = r;
        let best_v = la_op(4, r, c, 0);
        let p = r + 1;
        while (p <= n) {
            let cand = la_op(4, p, c, 0);
            if (la_op(23, 1, cand, best_v) == 1) {
                best_p = p;
                best_v = cand;
            }
            p = p + 1;
        }
        if (la_op(23, 2, best_v, scale) == 1 || (r == n && c == n)) {
            let zr = r;
            while (zr <= n) {
                la_op(5, zr, c, mknum(0, 1));
                zr = zr + 1;
            }
        } else {
            if (best_p != r) {
                let sj = 1;
                while (sj <= n) {
                    let tv = la_op(4, r, sj, 0);
                    la_op(5, r, sj, la_op(4, best_p, sj, 0));
                    la_op(5, best_p, sj, tv);
                    sj = sj + 1;
                }
            }
            let piv = la_op(4, r, c, 0);
            let inv_piv = la_op(23, 3, mkpow(piv, -1), 0);
            la_op(5, r, c, mknum(1, 1));
            let j2 = c + 1;
            while (j2 <= n) {
                let rj = la_op(4, r, j2, 0);
                if (iszero(rj) == 0) {
                    let qv = la_op(23, 3, mkmul(rj, inv_piv), 0);
                    la_op(5, r, j2, qv);
                } else {
                    la_op(5, r, j2, mknum(0, 1));
                }
                j2 = j2 + 1;
            }
            let ri = 1;
            while (ri <= n) {
                if (ri != r) {
                    let factor = la_op(4, ri, c, 0);
                    la_op(5, ri, c, mknum(0, 1));
                    if (iszero(factor) == 0) {
                        let k = c + 1;
                        while (k <= n) {
                            let rk_val = la_op(4, r, k, 0);
                            if (iszero(rk_val) == 0) {
                                let old_ik = la_op(4, ri, k, 0);
                                let prod_fk = la_op(23, 3, mkmul(factor, rk_val), 0);
                                let loc_sc = old_ik;
                                if (la_op(23, 1, prod_fk, loc_sc) == 1) { loc_sc = prod_fk; }
                                if (la_op(23, 1, scale, loc_sc) == 0) {
                                    let dmy = 0;
                                }
                                let sub = mkadd(old_ik, mkneg(prod_fk));
                                let sv = la_op(23, 3, sub, 0);
                                if (la_op(23, 2, sv, loc_sc) == 1) { sv = mknum(0, 1); }
                                la_op(5, ri, k, sv);
                            }
                            k = k + 1;
                        }
                    }
                }
                ri = ri + 1;
            }
            r = r + 1;
        }
        c = c + 1;
    }
    return r - 1;
}

fn sl_la_nullspace_from_rk(rk, cols, is_num) {
    la_op(15, 1, 0, 0);
    if (rk == cols) {
        return la_op(15, 3, 0, 0);
    }
    let f = 1;
    while (f <= cols) {
        if (sl_la_is_piv_col(f, rk, cols) == 0) {
            la_op(12, cols, 0, 0);
            la_op(13, f, mknum(1, 1), 0);
            let r = 1;
            while (r <= rk) {
                let pc = sl_la_row_piv_col(r, cols);
                if (pc > 0) {
                    let val = la_op(4, r, f, 0);
                    if (is_zero_strong(val) == 0) {
                        if (is_num == 1) {
                            la_op(13, pc, la_op(23, 3, mkneg(val), 0), 0);
                        } else {
                            la_op(13, pc, la_op(8, mkneg(val), 0, 0), 0);
                        }
                    }
                }
                r = r + 1;
            }
            let vec = la_op(14, cols, 0, 0);
            la_op(15, 2, vec, 0);
        }
        f = f + 1;
    }
    return la_op(15, 3, 0, 0);
}

# Build nullspace basis {v_1, ...} for the matrix currently on top of la_buf.
fn sl_la_nullspace_cur(rows, cols) {
    let rk = sl_la_gj_elim(rows, cols);
    return sl_la_nullspace_from_rk(rk, cols, 0);
}

fn sl_la_nullspace_num(n) {
    let rk = sl_la_gj_elim_num(n);
    if (rk >= n && n >= 1) {
        la_op(5, n, n, mknum(0, 1));
        rk = n - 1;
    }
    return sl_la_nullspace_from_rk(rk, n, 1);
}

# Faddeev-LeVerrier monic characteristic polynomial det(v * I_n - A).
fn sl_la_charpoly_err(mat, vname, err_code) {
    let n = la_op(1, mat, err_code, 0);
    if (n == 0) {
        return 0;
    }
    let vx = mkvar(vname);
    if (n == 1) {
        let a11 = la_op(4, 1, 1, 0);
        la_op(2, 0, 0, 0);
        return la_op(22, mkadd(vx, mkneg(a11)), 0, 0);
    }
    # Frame stack: [depth-2 = A], [depth-1 = M_k], [depth = scratch T]
    la_op(1, mat, 0, 0);
    la_op(11, n, n, 0);
    let poly = mkpow(vx, n);
    let k = 1;
    while (k <= n) {
        let tr = mknum(0, 1);
        let d = 1;
        while (d <= n) {
            tr = mkadd(tr, la_op(18, d, d, 1));
            d = d + 1;
        }
        let ck = la_op(22, mkmul(mknum(-1, k), tr), 0, 0);
        if (is_zero_strong(ck) == 0) {
            let term = ck;
            if (n - k > 0) {
                term = mkmul(ck, mkpow(vx, n - k));
            }
            poly = mkadd(poly, term);
        }
        if (k < n) {
            d = 1;
            while (d <= n) {
                la_op(17, d, d, la_op(22, mkadd(la_op(18, d, d, 1), ck), 0, 0));
                d = d + 1;
            }
            let i = 1;
            while (i <= n) {
                let j = 1;
                while (j <= n) {
                    let s = mknum(0, 1);
                    let p = 1;
                    while (p <= n) {
                        let a_ip = la_op(18, i, p, 2);
                        let b_pj = la_op(18, p, j, 1);
                        if (iszero(a_ip) == 0 && iszero(b_pj) == 0) {
                            s = mkadd(s, mkmul(a_ip, b_pj));
                        }
                        p = p + 1;
                    }
                    la_op(5, i, j, la_op(22, s, 0, 0));
                    j = j + 1;
                }
                i = i + 1;
            }
            i = 1;
            while (i <= n) {
                let j = 1;
                while (j <= n) {
                    la_op(17, i, j, la_op(4, i, j, 0));
                    j = j + 1;
                }
                i = i + 1;
            }
        }
        k = k + 1;
    }
    la_op(2, 0, 0, 0);
    la_op(2, 0, 0, 0);
    la_op(2, 0, 0, 0);
    return la_op(22, poly, 0, 0);
}

fn sl_la_list_has_eig(lst, val) {
    let cnt = la_op(15, 4, lst, 0);
    let i = 1;
    while (i <= cnt) {
        if (la_op(19, la_op(15, 5, lst, i), val, 0) == 1) {
            return 1;
        }
        i = i + 1;
    }
    return 0;
}

fn sl_la_append_sorted_eig(lst, val) {
    let nv = la_op(8, val, 0, 0);
    if (sl_la_list_has_eig(lst, nv) == 1) {
        return lst;
    }
    let cnt = la_op(15, 4, lst, 0);
    la_op(15, 1, 0, 0);
    let inserted = 0;
    let i = 1;
    while (i <= cnt) {
        let cur = la_op(15, 5, lst, i);
        if (inserted == 0 && la_op(19, nv, cur, 1) == 1) {
            la_op(15, 2, nv, 0);
            inserted = 1;
        }
        la_op(15, 2, cur, 0);
        i = i + 1;
    }
    if (inserted == 0) {
        la_op(15, 2, nv, 0);
    }
    return la_op(15, 3, 0, 0);
}

fn sl_la_merge_eig_list(acc, sub) {
    if (sub == 0 || nk(sub) != K_LIST) {
        return acc;
    }
    let cnt = la_op(15, 4, sub, 0);
    let i = 1;
    let out = acc;
    while (i <= cnt) {
        out = sl_la_append_sorted_eig(out, la_op(15, 5, sub, i));
        i = i + 1;
    }
    return out;
}

fn sl_la_solve_factor_eigs(fac, vname, acc) {
    if (sp_op(9, fac, vname, 0) == 1) {
        return acc;
    }
    let k = nk(fac);
    if (k == K_MUL) {
        let a1 = sl_la_solve_factor_eigs(na(fac), vname, acc);
        return sl_la_solve_factor_eigs(nb(fac), vname, a1);
    }
    if (k == K_POW && nden(fac) == 1 && nnum(fac) >= 1) {
        return sl_la_solve_factor_eigs(na(fac), vname, acc);
    }
    let r_cs = csolve(fac, vname);
    la_op(21, 0, 0, 0);
    if (r_cs != 0 && la_op(15, 4, r_cs, 0) > 0) {
        return sl_la_merge_eig_list(acc, r_cs);
    }
    let r_re = solve_univariate(fac, vname);
    la_op(21, 0, 0, 0);
    if (r_re != 0 && la_op(15, 4, r_re, 0) > 0) {
        return sl_la_merge_eig_list(acc, r_re);
    }
    return acc;
}

# Check if currently pushed n x n matrix is upper or lower triangular; returns 1 if so.
fn sl_la_cur_is_tri(n) {
    let up = 1;
    let lo = 1;
    let i = 1;
    while (i <= n) {
        let j = 1;
        while (j <= n) {
            if (i > j && is_zero_strong(la_op(4, i, j, 0)) == 0) {
                up = 0;
            }
            if (i < j && is_zero_strong(la_op(4, i, j, 0)) == 0) {
                lo = 0;
            }
            j = j + 1;
        }
        i = i + 1;
    }
    if (up == 1 || lo == 1) {
        return 1;
    }
    return 0;
}

fn sl_la_pick_eig_var(mat) {
    if (sp_op(9, mat, "__eig_l", 0) == 1) { return "__eig_l"; }
    if (sp_op(9, mat, "__eig_l1", 0) == 1) { return "__eig_l1"; }
    if (sp_op(9, mat, "__eig_l2", 0) == 1) { return "__eig_l2"; }
    return "__eig_l3";
}

fn sl_la_distinct_eigs(mat, err_code, cp, evar) {
    let n = la_op(1, mat, err_code, 0);
    if (n == 0) {
        return 0;
    }
    la_op(15, 1, 0, 0);
    let out = la_op(15, 3, 0, 0);
    if (sl_la_cur_is_tri(n) == 1) {
        let i = 1;
        while (i <= n) {
            out = sl_la_append_sorted_eig(out, la_op(4, i, i, 0));
            i = i + 1;
        }
        la_op(2, 0, 0, 0);
        return out;
    }
    la_op(2, 0, 0, 0);
    let fac_cp = sp_op(6, cp, evar, 0);
    out = sl_la_solve_factor_eigs(fac_cp, evar, out);
    if (la_op(15, 4, out, 0) == 0) {
        let r0 = csolve(cp, evar);
        la_op(21, 0, 0, 0);
        if (r0 != 0) {
            out = sl_la_merge_eig_list(out, r0);
        }
    }
    return out;
}

fn sl_la_alg_mult(cp, n, lam, evar, gap_base, max_m) {
    if (max_m <= 1) { return 1; }
    let m = 1;
    let fact_m = 1;
    let cur = la_op(20, cp, evar, 0);
    while (m < max_m && cur != 0) {
        fact_m = fact_m * m;
        let p_deg = n - m;
        let sc = fact_m;
        if (gap_base > 0) {
            let k = 0;
            while (k < p_deg) {
                sc = sc * gap_base;
                k = k + 1;
            }
        }
        la_op(23, 5, sc, 0);
        if (la_op(20, cur, evar, lam) == 1) {
            m = m + 1;
            cur = la_op(20, cur, evar, 0);
        } else {
            cur = 0;
        }
    }
    la_op(23, 5, 0, 0);
    return m;
}

fn linalg_main(op, a, b) {
    if (op == 1) {
        # trace(A)
        let n = la_op(1, a, 1, 0);
        if (n == 0) { return 0; }
        let s = mknum(0, 1);
        let i = 1;
        while (i <= n) {
            s = mkadd(s, la_op(4, i, i, 0));
            i = i + 1;
        }
        la_op(2, 0, 0, 0);
        return la_op(8, s, 0, 0);
    }
    if (op == 2) {
        # rref(A)
        let rows = la_op(1, a, 0, 0);
        if (rows == 0) { return 0; }
        let cols = la_op(3, 1, 0, 0);
        sl_la_gj_elim(rows, cols);
        let res = la_op(9, 1, cols, 0);
        la_op(2, 0, 0, 0);
        return res;
    }
    if (op == 3) {
        # rank(A)
        let rows = la_op(1, a, 0, 0);
        if (rows == 0) { return 0; }
        let cols = la_op(3, 1, 0, 0);
        let rk = sl_la_gj_elim(rows, cols);
        la_op(2, 0, 0, 0);
        return mknum(rk, 1);
    }
    if (op == 4) {
        # inv(A)
        let n = la_op(1, a, 2, 1);
        if (n == 0) { return 0; }
        let rk = sl_la_gj_elim(n, n);
        if (rk < n) {
            la_op(2, 0, 0, 0);
            return la_op(16, 1, 0, 0);
        }
        let inv_m = la_op(9, n + 1, 2 * n, 0);
        la_op(2, 0, 0, 0);
        return inv_m;
    }
    if (op == 5) {
        # nullspace(A)
        let rows = la_op(1, a, 0, 0);
        if (rows == 0) { return 0; }
        let cols = la_op(3, 1, 0, 0);
        let ns = sl_la_nullspace_cur(rows, cols);
        la_op(2, 0, 0, 0);
        return ns;
    }
    if (op == 6) {
        # charpoly(A, var)
        let n6 = la_op(1, a, 3, 0);
        if (n6 == 0) { return 0; }
        la_op(2, 0, 0, 0);
        if (sp_op(9, a, b, 0) == 0) {
            solve_err("charpoly 的变量与矩阵元素冲突");
            return 0;
        }
        return sl_la_charpoly_err(a, b, 3);
    }
    if (op == 7) {
        # eigenvals(A)
        let n = la_op(1, a, 4, 0);
        if (n == 0) { return 0; }
        la_op(2, 0, 0, 0);
        let evar = sl_la_pick_eig_var(a);
        let cp = sl_la_charpoly_err(a, evar, 4);
        if (cp == 0) { return 0; }
        return sl_la_distinct_eigs(a, 4, cp, evar);
    }
    if (op == 8) {
        # eigenvects(A)
        let n = la_op(1, a, 5, 0);
        if (n == 0) { return 0; }
        la_op(2, 0, 0, 0);
        let evar = sl_la_pick_eig_var(a);
        let cp = sl_la_charpoly_err(a, evar, 5);
        if (cp == 0) { return 0; }
        let eigs = sl_la_distinct_eigs(a, 5, cp, evar);
        if (eigs == 0) { return 0; }
        let cnt = la_op(15, 4, eigs, 0);
        la_op(15, 1, 0, 0);
        let used_mult = 0;
        let i = 1;
        while (i <= cnt) {
            let lam = la_op(15, 5, eigs, i);
            let max_m = n - used_mult - (cnt - i);
            if (max_m < 1) { max_m = 1; }
            let mult = 1;
            if (cnt == n) {
                mult = 1;
            } else {
                let gap = 0;
                let jg = 1;
                while (jg <= cnt) {
                    if (jg != i) {
                        let dg = la_op(23, 4, mkadd(lam, mkneg(la_op(15, 5, eigs, jg))), 0);
                        if (dg > gap) { gap = dg; }
                    }
                    jg = jg + 1;
                }
                if (gap <= 0) {
                    let lm_abs = la_op(23, 4, lam, 0);
                    if (lm_abs > 0) { gap = lm_abs; } else { gap = 1; }
                }
                mult = sl_la_alg_mult(cp, n, lam, evar, gap, max_m);
            }
            used_mult = used_mult + mult;
            la_op(1, a, 5, 0);
            let nlam = mkneg(lam);
            let di = 1;
            while (di <= n) {
                la_op(5, di, di, la_op(8, mkadd(la_op(4, di, di, 0), nlam), 0, 0));
                di = di + 1;
            }
            let vecs = 0;
            if (la_op(23, 0, lam, a) == 1) {
                vecs = sl_la_nullspace_num(n);
            } else {
                vecs = sl_la_nullspace_cur(n, n);
                if (la_op(15, 4, vecs, 0) == 0 && la_op(23, 4, lam, 0) >= 0) {
                    vecs = sl_la_nullspace_num(n);
                }
            }
            la_op(2, 0, 0, 0);
            la_op(15, 1, 0, 0);
            la_op(15, 2, lam, 0);
            la_op(15, 2, mknum(mult, 1), 0);
            la_op(15, 2, vecs, 0);
            let triple = la_op(15, 3, 0, 0);
            la_op(15, 2, triple, 0);
            i = i + 1;
        }
        return la_op(15, 3, 0, 0);
    }
    if (op == 9) {
        let n1 = la_op(15, 4, a, 0);
        la_op(15, 1, 0, 0);
        let i = 1;
        while (i <= n1) {
            let e1 = la_op(15, 5, a, i);
            if (nk(e1) == K_VEC) {
                la_op(15, 2, linalg_main(9, e1, 0), 0);
            } else {
                la_op(15, 2, la_op(8, e1, 0, 0), 0);
            }
            i = i + 1;
        }
        let tmp = la_op(15, 3, 0, 0);
        la_op(12, n1, 0, 0);
        i = 1;
        while (i <= n1) {
            la_op(13, i, la_op(15, 5, tmp, i), 0);
            i = i + 1;
        }
        return la_op(14, n1, 0, 0);
    }
    return 0;
}
