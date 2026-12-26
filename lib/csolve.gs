# Complex polynomial solver used by the csolve command.
#
# The real solver (lang/solve.sl on the VM) deliberately filters real roots.
# csolve reuses the same polynomial preparation and factor engine, but keeps
# the complex roots: linear, quadratic (negative discriminant), x^n = c and
# anything the real factorizer splits into those shapes.

list cs_roots;
list cs_all;

func cs_root_dup(node) {
    local i = 1;
    until i > length(cs_roots) {
        if nd_sig[cs_roots[i]] == nd_sig[$node] {
            return true;
        }
        i++;
    }
    return false;
}

proc cs_root_add node {
    if $node != 0 and cs_root_dup($node) == false {
        add $node to cs_roots;
    }
}

proc cs_all_add node {
    if $node == 0 { return 0; }
    local i = 1;
    until i > length(cs_all) {
        if nd_sig[cs_all[i]] == nd_sig[$node] {
            return 0;
        }
        i++;
    }
    add $node to cs_all;
}

func cs_list_from_roots() {
    ctb_begin K.List;
    local i = 1;
    until i > length(cs_roots) {
        ctb_add cs_roots[i];
        i++;
    }
    ctb_end;
    return ctb_out;
}

func cs_sqrt(a) {
    if $a != 0 and nd_kind[$a] == K.Big {
        local txt = nd_txt[$a];
        if length(txt) > 0 and txt[1] != "-" {
            bi_root_str txt, 2;
            if err == "" and bi_root_str != "" {
                local max_s = MAX_SAFE & "";
                if bi_cmp_str(bi_root_str, max_s) <= 0 {
                    mk_num bi_root_str + 0, 1;
                    return mk_num;
                }
                mk_big bi_root_str;
                return mk_big;
            }
            err = "";
        }
    }
    mk_func K.Sqrt, $a;
    return mk_func;
}

func cs_trig(kind, arg) {
    mk_func $kind, $arg;
    local r = mk_func;
    trig_simplify r;
    if err == "" and trig_simplify != 0 { r = trig_simplify; }
    return r;
}

# Coefficient of x^k in the prepared polynomial.
var cs_gmode = 0;
list cs_gcoefs;
var cs_gdeg = 0;

func cs_coef(k) {
    if cs_gmode == 1 {
        if $k < 0 or $k > cs_gdeg {
            mk_num 0, 1;
            return mk_num;
        }
        return cs_gcoefs[$k + 1];
    }
    return solve_poly_coef($k);
}

list cs_pco;
list cs_psb;
list cs_psl;
var cs_tmp_s = 0;

list nz_r;
list nz_i;
list nz_cr;
list nz_ci;
list nz_scr;
list nz_sci;
list nz_orig_cr;
list nz_orig_ci;
list nz_shift_c;
list nz_old_r;
list nz_old_i;
list nz_tried_c0;
var nz_or = 0;
var nz_oi = 0;
var cs_has_imag_coeff = false;
var cs_nz_sel = 1;
var cs_nz_idx = 0;

# ---- Q(i)[x] Euclidean monic square-free reduction (MATH-45) ---------------

list cs_sf_p;
list cs_sf_a;
list cs_sf_b;
list cs_sf_q;
list cs_sf_r;

func cs_csimp(e) {
    if $e == 0 { return 0; }
    local esav = err;
    err = "";
    local z = cx_normalize($e);
    if err != "" or z == 0 { err = ""; z = $e; }
    local s = solve_simp(z);
    if err != "" or s == 0 { err = ""; s = z; }
    local z2 = cx_normalize(s);
    if err == "" and z2 != 0 { s = z2; } else { err = ""; }
    err = esav;
    return s;
}

func cs_cdiv(a, b) {
    if is_zero_strong($b) { return 0; }
    if is_one($b) { return cs_csimp($a); }
    mk_pow $b, -1;
    mk_mul $a, mk_pow;
    return cs_csimp(mk_mul);
}

var cs_bi_re = 0;
var cs_bi_im = 0;
var cs_bi_th = 0;

func cs_op(op, a, b, c) {
    if $op == 1 {
        if $a == 1 { return cs_coef($b); }
        elif $a == 2 {
            cs_gmode = 0; err = "";
            local ok = solve_prep_single($b, $c);
            if err == "" and ok != 0 { return solve_deg + 1; }
            err = "";
            return 0;
        } else { return cs_gmode; }
    } elif $op == 2 {
        if $a == 1 { delete cs_roots; return 1; }
        elif $a == 2 { cs_root_add $b; return 1; }
        elif $a == 3 { return cs_list_from_roots(); }
        elif $a == 4 { delete cs_all; return 1; }
        elif $a == 5 { cs_all_add $b; return 1; }
        elif $a == 6 {
            delete cs_roots;
            local i = 1;
            until i > length(cs_all) { add cs_all[i] to cs_roots; i++; }
            return cs_list_from_roots();
        } elif $a == 7 { return nd_den[$b]; }
        else { return ct_elems[nd_num[$b] + $c - 1]; }
    } elif $op == 3 {
        if $a == 1 { if cx_needs($b) { return 1; } return 0; }
        elif $a == 2 {
            local se = err; err = "";
            local r = cx_normalize($b);
            if err != "" or r == 0 { err = se; return $b; }
            err = se; return r;
        } elif $a == 3 { if cx_is_neg_real($b) { return 1; } return 0; }
        elif $a == 4 { return cs_sqrt($b); }
        elif $a == 5 { return cx_build($b, $c); }
        elif $a == 6 { return cs_trig($b, $c); }
        elif $a == 7 {
            local se = err; err = "";
            cx_pair $b;
            if err == "" and cx_pok and is_zero(cx_pi) == false {
                local th = cx_arg(cx_pr, cx_pi);
                if cx_arg_ok and th != 0 {
                    cs_bi_re = cx_pr; cs_bi_im = cx_pi; cs_bi_th = th;
                    err = se; return 1;
                }
            }
            err = se; return 0;
        } elif $a == 8 {
            if $b == 1 { return cs_bi_re; }
            elif $b == 2 { return cs_bi_im; }
            else { return cs_bi_th; }
        } elif $a == 9 { return cs_csimp($b); }
        else { return cs_cdiv($b, $c); }
    } elif $op == 4 {
        if $a == 2 {
            if $b == 1 { set_err "csolve 只支持多项式方程"; }
            elif $b == 2 { set_err "csolve 方程有无穷多解"; }
            else { set_err "csolve 暂不支持该高次方程"; }
            return 0;
        } else {
            err = "";
            local fp = solve_factor_prep($b, $c);
            if err != "" or fp == 0 { err = ""; return 0; }
            return solve_factor_count();
        }
    } elif $op == 5 {
        if $a == 1 { delete cs_sf_p; delete cs_sf_a; delete cs_sf_b; return 1; }
        elif $a == 2 { add $b to cs_sf_p; add $b to cs_sf_a; return 1; }
        elif $a == 3 { add $b to cs_sf_b; return 1; }
        elif $a == 4 {
            if $b == 1 { return cs_sf_p[$c]; }
            elif $b == 2 { return cs_sf_a[$c]; }
            elif $b == 3 { return cs_sf_b[$c]; }
            elif $b == 4 { return cs_sf_q[$c]; }
            else { return cs_sf_r[$c]; }
        } elif $a == 5 {
            if $b == 1 { delete cs_sf_q; delete cs_sf_r; }
            elif $b == 2 { add $c to cs_sf_q; }
            else { add $c to cs_sf_r; }
            return 1;
        } elif $a == 6 { cs_sf_q[$b] = $c; return 1; }
        elif $a == 7 { cs_sf_r[$b] = $c; return 1; }
        elif $a == 8 {
            if $b == 1 { return length(cs_sf_a); }
            elif $b == 2 { return length(cs_sf_b); }
            else { return length(cs_sf_r); }
        } elif $a == 9 {
            delete cs_sf_a;
            local i = 0;
            until i > $b { add cs_sf_b[i + 1] to cs_sf_a; i++; }
            delete cs_sf_b;
            return 1;
        } elif $a == 10 {
            delete cs_sf_b;
            local i = 0;
            until i > $c { add cs_sf_a[i + 1] to cs_sf_b; i++; }
            delete cs_sf_a;
            i = 0;
            until i > $b { add cs_sf_p[i + 1] to cs_sf_a; i++; }
            return 1;
        } else {
            delete cs_gcoefs;
            local i = 0;
            until i > $b { add cs_csimp(cs_sf_q[i + 1]) to cs_gcoefs; i++; }
            cs_gmode = 1;
            cs_gdeg = $b;
            return 1;
        }
    } elif $op == 6 {
        if $a == 1 { cs_gmode = 0; delete cs_gcoefs; cs_gdeg = 0; delete cs_pco; delete cs_psb; delete cs_psl; return 1; }
        elif $a == 2 { add (length(cs_pco) + 1) to cs_psb; add 1 to cs_psl; add $b to cs_pco; return length(cs_psb); }
        elif $a == 3 {
            add (length(cs_pco) + 1) to cs_psb; add 2 to cs_psl;
            mk_num 0, 1; add mk_num to cs_pco; mk_num 1, 1; add mk_num to cs_pco;
            return length(cs_psb);
        } elif $a == 4 {
            add (length(cs_pco) + 1) to cs_psb; add $b to cs_psl;
            mk_num 0, 1; local z0 = mk_num;
            local k = 0; until k >= $b { add z0 to cs_pco; k++; }
            return length(cs_psb);
        } elif $a == 5 { return cs_psl[$b]; }
        elif $a == 6 { return cs_pco[cs_psb[$b] + $c]; }
        elif $a == 7 { cs_tmp_s = $b; return 1; }
        elif $a == 8 { cs_pco[cs_psb[cs_tmp_s] + $b] = $c; return 1; }
        elif $a == 9 { return ild_has_var($b, $c); }
        elif $a == 10 { return norm_ident($b); }
        else {
            local sb = cs_psb[$b]; local sl = cs_psl[$b]; local j = 0;
            until j >= sl {
                local cj = cs_pco[sb + j];
                err = ""; local sc = solve_simp(cj); if err == "" and sc != 0 { cj = sc; }
                err = ""; local ncj = cx_normalize(cj); if err == "" and ncj != 0 { cj = ncj; } else { err = ""; }
                add cj to cs_gcoefs; j++;
            }
            local d = sl - 1;
            until d <= 0 or is_zero(cs_gcoefs[d + 1]) == false { d--; }
            cs_gdeg = d; cs_gmode = 1;
            return d + 1;
        }
    } elif $op == 7 {
        if $a == 1 {
            if $b == 1 { delete nz_cr; delete nz_ci; }
            elif $b == 2 { delete nz_scr; delete nz_sci; }
            elif $b == 3 { delete nz_r; delete nz_i; }
            elif $b == 4 { delete nz_orig_cr; delete nz_orig_ci; }
            elif $b == 5 { delete nz_old_r; delete nz_old_i; }
            elif $b == 6 { delete nz_shift_c; }
            else { delete nz_tried_c0; }
            return 1;
        } elif $a == 2 { cs_nz_sel = $b; cs_nz_idx = $c; return 1; }
        elif $a == 3 {
            if $b == 1 { return nz_cr[$c]; }
            elif $b == 2 { return nz_scr[$c]; }
            elif $b == 3 { return nz_r[$c]; }
            elif $b == 4 { return nz_orig_cr[$c]; }
            elif $b == 5 { return nz_old_r[$c]; }
            elif $b == 6 { return nz_shift_c[$c]; }
            else { return nz_tried_c0[$c]; }
        } elif $a == 4 {
            if $b == 1 { return nz_ci[$c]; }
            elif $b == 2 { return nz_sci[$c]; }
            elif $b == 3 { return nz_i[$c]; }
            elif $b == 4 { return nz_orig_ci[$c]; }
            else { return nz_old_i[$c]; }
        } elif $a == 5 {
            if cs_nz_idx == 0 {
                if cs_nz_sel == 1 { add $b to nz_cr; add $c to nz_ci; }
                elif cs_nz_sel == 2 { add $b to nz_scr; add $c to nz_sci; }
                elif cs_nz_sel == 3 { add $b to nz_r; add $c to nz_i; }
                elif cs_nz_sel == 4 { add $b to nz_orig_cr; add $c to nz_orig_ci; }
                elif cs_nz_sel == 5 { add $b to nz_old_r; add $c to nz_old_i; }
                elif cs_nz_sel == 6 { add $b to nz_shift_c; }
                else { add $b to nz_tried_c0; }
            } else {
                if cs_nz_sel == 1 { nz_cr[cs_nz_idx] = $b; nz_ci[cs_nz_idx] = $c; }
                elif cs_nz_sel == 2 { nz_scr[cs_nz_idx] = $b; nz_sci[cs_nz_idx] = $c; }
                elif cs_nz_sel == 3 { nz_r[cs_nz_idx] = $b; nz_i[cs_nz_idx] = $c; }
                elif cs_nz_sel == 5 { nz_old_r[cs_nz_idx] = $b; nz_old_i[cs_nz_idx] = $c; }
                elif cs_nz_sel == 6 { nz_shift_c[cs_nz_idx] = $b; }
            }
            return 1;
        } elif $a == 6 {
            err = "";
            if cx_needs($b) {
                cx_pair $b;
                if err != "" or cx_pok == false { err = ""; return 0; }
                if $c == 1 and is_zero(cx_pi) == false { cs_has_imag_coeff = true; }
                eval_expr cx_pr;
                if err != "" or not is_finite_num(eval_expr) { err = ""; return 0; }
                nz_or = eval_expr;
                eval_expr cx_pi;
                if err != "" or not is_finite_num(eval_expr) { err = ""; return 0; }
                nz_oi = eval_expr;
                return 1;
            }
            eval_expr $b;
            if err != "" or not is_finite_num(eval_expr) { err = ""; return 0; }
            nz_or = eval_expr; nz_oi = 0; return 1;
        } elif $a == 7 {
            if $b == 1 { return nz_or; }
            elif $b == 2 { return nz_oi; }
            elif $b == 3 { if cs_has_imag_coeff { return 1; } return 0; }
            elif $b == 4 { cs_has_imag_coeff = false; return 1; }
            else { return length(nz_tried_c0); }
        } else {
            if $b == 1 { return sqrt($c); }
            elif $b == 2 { return ln($c); }
            elif $b == 3 { return antiln($c); }
            elif $b == 4 { return round($c); }
            elif $b == 5 { if is_finite_num($c) { return 1; } return 0; }
            else { return new_float($c); }
        }
    }
    return 0;
}

func csolve_poly_node(e, v) {
    return vm_csolve($e, $v);
}

proc csolve_build_node etext, vtext {
    csolve_build_node = 0;
    solve_reset;
    local et0 = strip_outer_parens($etext);
    local el0 = length(et0);
    if el0 >= 2 and ((et0[1] == "{" and et0[el0] == "}") or (et0[1] == "[" and et0[el0] == "]")) and find_close(et0, 1) == el0 {
        set_err "csolve 只支持单个方程";
        return 0;
    }
    local bcnt = 0;
    if trim($vtext) != "" {
        solve_parse_var_list $vtext;
        if err != "" { return 0; }
        if solve_nvars != 1 {
            set_err "solve 的变量无效";
            return 0;
        }
        bound_push solve_vars[1];
        bcnt = 1;
        solve_parse_equations $etext;
    } else {
        solve_parse_equations $etext;
        if err == "" and solve_mode == 1 {
            solve_infer_one_var;
            if err == "" and solve_nvars == 1 {
                bound_push solve_vars[1];
                bcnt = 1;
                if as_find_raw(solve_vars[1]) > 0 {
                    solve_parse_equations $etext;
                }
            }
        }
    }
    if err != "" {
        csolve_build_node = 0;
    } elif solve_mode != 1 {
        set_err "csolve 只支持单个方程";
    } elif solve_neq == 1 and solve_nvars == 1 {
        local cr = csolve_poly_node(solve_eqs[1], solve_vars[1]);
        if err == "" and cr != 0 {
            cr = solve_filter_raw_dens(cr);
        }
        csolve_build_node = cr;
    }
    repeat bcnt {
        bound_pop;
    }
}
