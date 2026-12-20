# pow2exp: rewrite every power a^b as e^(b*ln(a)).
# AST walker lives in lang/alg.sl; this file holds the raw PowE builder and
# the shared alg_op() native bridge for lang/alg.sl.

func p2e_make_exp(ex) {
    if $ex == 0 { return 0; }
    if is_zero($ex) {
        mk_num 1, 1;
        return mk_num;
    }
    mk_var "e";
    local en = mk_var;
    local id = new_node(K.PowE, en, $ex, 0, 1, "");
    if id != 0 {
        nd_sig[id] = "Q(" & nd_sig[en] & "," & nd_sig[$ex] & ")";
        nd_deg[id] = 0;
    }
    return id;
}

func pow2exp_rewrite(root) {
    if $root == 0 { return 0; }
    return vm_alg_run(1, $root, 0, 0);
}

# Full power/fraction normalization used by the Gosper bridge.  This is the
# same front part of the user simplify pipeline that keeps exponentials such
# as 2^(k+1)*2^(-k) as a single 2 before a rational ratio is extracted.
list alg_dbg;
proc alg_log e {
    pr_expr $e;
    add pr_out to alg_dbg;
}
func alg_simp_full(e) {
    err = "";
    delete alg_dbg;
    local cur = $e;
    rules_simplify cur;
    alg_log $e;
    if err != "" { err = ""; return $e; }
    cur = rules_simplify;
    alg_log cur;
    combine_powers cur;
    if err == "" and combine_powers != 0 { cur = combine_powers; }
    alg_log cur;
    combine_powers cur;
    if err == "" and combine_powers != 0 { cur = combine_powers; }
    alg_log cur;
    combine_fractions cur;
    if err == "" and combine_fractions != 0 { cur = combine_fractions; }
    alg_log cur;
    local fr = frac_ratio_norm(cur);
    if err == "" and fr != 0 { cur = fr; }
    alg_log cur;
    normalize_big_fraction cur;
    if err == "" and normalize_big_fraction != 0 { cur = normalize_big_fraction; }
    alg_log cur;
    if err != "" { err = ""; return $e; }
    ng_try_cancel_fraction cur;
    if ng_try_cancel_fraction != 0 and err == "" {
        rules_simplify ng_try_cancel_fraction;
        if err == "" { cur = rules_simplify; }
    }
    alg_log cur;
    if err != "" { err = ""; return $e; }
    local rit = 0;
    local rch = true;
    until rit >= 6 or rch == false or err != "" {
        local osig = nd_sig[cur];
        rationalize_expr cur;
        if err == "" and rationalize_expr != 0 and nd_sig[rationalize_expr] != osig {
            rules_simplify rationalize_expr;
            if err == "" { cur = rules_simplify; }
            rch = true;
        } else {
            rch = false;
        }
        rit++;
    }
    alg_log cur;
    poly_expandable cur;
    if poly_expandable {
        expand_expr cur;
        if err == "" { cur = expand_expr; }
        rules_simplify cur;
        if err == "" { cur = rules_simplify; }
    }
    alg_log cur;
    if err != "" { err = ""; return $e; }
    fn_tidy_nested cur;
    if err == "" and fn_tidy_nested != 0 { cur = fn_tidy_nested; }
    alg_log cur;
    if err != "" { err = ""; return $e; }
    local cxr = cx_normalize(cur);
    if err == "" and cxr != 0 { cur = cxr; }
    alg_log cur;
    if err != "" { err = ""; return $e; }
    local hs = specfunc_try_hyp_exp_any(cur);
    if err == "" and hs != 0 and is_zero(hs) { cur = hs; }
    alg_log cur;
    if err != "" { err = ""; return $e; }
    local th = trig_half_tidy(cur);
    if err == "" and th != 0 { cur = th; }
    alg_log cur;
    if err != "" { err = ""; return $e; }
    return cur;
}
func alg_op(op, a, b, c) {
    local res = 0;
    if $op == 1 {
        mk_func $a, $b;
        res = mk_func;
    } elif $op == 2 {
        new_func_raw $a, $b;
        res = new_func_raw;
    } elif $op == 3 {
        mk_genfunc nd_txt[$a], $b;
        res = mk_genfunc;
    } elif $op == 4 {
        res = p2e_make_exp($a);
    } elif $op == 5 {
        mk_undef;
        res = mk_undef;
    } elif $op == 6 {
        if nd_sig[$a] == nd_sig[$b] { res = 1; }
    } elif $op == 7 {
        if $a == 1 {
            local se = err; err = "";
            expand_expr $b;
            if err == "" and expand_expr != 0 { res = expand_expr; }
            err = se;
        } elif $a == 2 {
            local se = err; err = "";
            rules_simplify $b;
            if err == "" and rules_simplify != 0 { res = rules_simplify; }
            err = se;
        } elif $a == 3 {
            local se = err; err = "";
            trig_simplify $b;
            if err == "" and trig_simplify != 0 { res = trig_simplify; }
            err = se;
        } elif $a == 4 {
            tg_special $b, $c;
            res = tg_special;
        } elif $a == 5 {
            pc_has_var $b;
            if pc_has_var { res = 1; }
        } elif $a == 6 {
            if cx_needs($b) { res = 1; }
        } elif $a == 7 {
            if is_big($b) { res = 1; }
        } elif $a == 8 {
            res = MAX_TRIG_MULT;
        } elif $a == 9 {
            if $b == 1 { tt_fast_even = true; } else { tt_fast_even = false; }
        } elif $a == 10 {
            local pn = new_node(K.Pi, 0, 0, 0, 1, "");
            if pn != 0 { nd_sig[pn] = "PI"; nd_deg[pn] = 0; }
            res = pn;
        }
    } elif $op == 8 {
        if $a == 1 { ctb_begin $b; res = 1; }
        elif $a == 2 { ctb_add $b; res = 1; }
        elif $a == 3 { ctb_end; res = ctb_out; }
        elif $a == 4 { res = ct_elems[nd_num[$b] + $c - 1]; }
        elif $a == 5 { if ctb_depth > 0 { ctb_depth--; } res = 0; }
    } elif $op == 9 {
        mk_cmp $a, $b, $c;
        res = mk_cmp;
    } elif $op == 10 {
        tt_even_pow $a, $b, $c;
        res = tt_even_pow;
    } elif $op == 11 {
        if $a == 1 {
            rat_mul nd_num[$b], nd_den[$b], nd_num[$c], nd_den[$c];
            if rok { mk_num rn, rd; res = mk_num; } else { res = $b; }
        } elif $a == 2 {
            sign_of $b;
            res = sign_of;
            if res == 4 and is_big($b) {
                if length(nd_txt[$b]) > 0 and nd_txt[$b][1] == "-" { res = -1; } else { res = 1; }
            } elif res == 4 and nd_kind[$b] == K.BigFloat {
                if nd_num[$b] < 0 { res = -1; } elif nd_num[$b] > 0 { res = 1; }
            }
        } elif $a == 3 {
            mk_num nd_num[$b], 2 * nd_den[$b];
            res = mk_num;
        }
    } elif $op == 20 {
        res = ra_try_add_terms($a, $b);
    } elif $op == 21 {
        res = ra_cmp_zero_pair($a, $b, $c);
    } elif $op == 30 {
        apart_set_content $a, $b;
        res = 1;
    } elif $op == 31 {
        if $a == 1 { res = apart_cn; }
        elif $a == 2 { res = apart_cd; }
        elif $a == 3 { res = length(irr_soln); }
        elif $a == 4 { res = irr_colfi[$b]; }
        elif $a == 5 { res = irr_colk[$b]; }
        elif $a == 6 { res = irr_colx[$b]; }
        elif $a == 7 { res = irr_soln[$b]; }
        elif $a == 8 { res = length(irr_fac); }
        elif $a == 9 { res = irr_fac[$b]; }
        elif $a == 10 { res = irr_fmult[$b]; }
        elif $a == 11 { res = irr_fdeg[$b]; }
        elif $a == 12 { res = irr_part_ast; }
        elif $a == 13 { res = apart_neg; }
        elif $a == 14 { apart_neg = $b; res = $b; }
    } elif $op == 32 {
        apart_chain $a, $b;
        res = apart_chain;
    } elif $op == 33 {
        if irr_fdeg[$a] < irr_fdeg[$b] or (irr_fdeg[$a] == irr_fdeg[$b] and (nd_sig[irr_fac[$a]] < nd_sig[irr_fac[$b]] or (nd_sig[irr_fac[$a]] == nd_sig[irr_fac[$b]] and $a < $b))) {
            res = 1;
        }
    } elif $op == 34 {
        rat_div nd_num[$a], nd_den[$a], apart_cn, apart_cd;
        if rok == false or err != "" {
            if err == "" { set_err "部分分式系数溢出"; }
        } else {
            mk_num rn, rd;
            if mk_num == 0 or err != "" {
                if err == "" { set_err "部分分式构造失败"; }
            } else {
                res = mk_num;
            }
        }
    } elif $op == 35 {
        if err == "" {
            if $a == 1 { set_err "部分分式构造失败"; }
            elif $a == 2 { set_err "部分分式化简失败"; }
            else { set_err "部分分式累加溢出"; }
        }
    } elif $op == 36 {
        err = "";
        local src = integ_combine($a);
        if src == 0 or err != "" { err = ""; src = $a; }
        res = src;
    } elif $op == 37 {
        if $a == 1 { mk_mul $b, $c; res = mk_mul; } else { mk_add $b, $c; res = mk_add; }
    } elif $op >= 40 and $op < 60 {
        res = sqt_op($op - 40, $a, $b, $c);
    } elif $op == 60 {
        cx_or = $a; cx_oi = $b; res = 1;
    } elif $op == 61 {
        if $a == 1 { res = cx_or; } else { res = cx_oi; }
    } elif $op == 62 {
        if $a == 1 { if cx_needs($b) { res = 1; } }
        elif $a == 2 { res = cx_real_sign($b); }
        elif $a == 3 { res = cx_neg_clean($b); }
        elif $a == 4 { res = cx_trig_node($b, $c); }
        elif $a == 5 { if $b == 1 { cx_arg_ok = true; } else { cx_arg_ok = false; } res = 1; }
        elif $a == 6 { if cx_arg_ok { res = 1; } }
        elif $a == 7 { cx_pr = $b; cx_pi = $c; cx_pok = true; res = 1; }
    } elif $op == 63 {
        if $a == 1 { ap_bf_from_parts $b, $c; res = ap_bf_from_parts; }
        elif $a == 2 { ap_big $b; res = ap_big; }
        elif $a == 3 { mk_bigfloat $b; res = mk_bigfloat; }
        elif $a == 4 { mk_bf_add $b, $c; res = mk_bf_add; }
        elif $a == 5 { bf_parts $b, 2; if is_finite_num(bf_m2) { res = 1; } }
        elif $a == 6 { bf_parts $b, 1; if is_finite_num(bf_m1) and is_finite_num(bf_e1) { res = 1; } }
        elif $a == 7 {
            if $b == 1 { res = bf_m1; }
            elif $b == 2 { res = bf_e1; }
            elif $b == 3 { res = bf_es1; }
            elif $b == 4 { res = bf_m2; }
            else { res = bf_es2; }
        }
        elif $a == 8 { res = int_str($b); }
        elif $a == 10 { res = $b & fmt_zeros($c); }
        elif $a == 11 { res = substr($b, 1, $c); }
        elif $a == 12 { res = substr($b, $c, length($b)); }
        elif $a == 13 {
            if $c == 1 { res = bi_norm($b); }
            elif $c == 2 { if length($b) > 0 and $b[1] == "-" { res = 1; } }
            elif $c == 3 {
                if length($b) > 0 {
                    local lc = $b[length($b)];
                    if lc == "1" or lc == "3" or lc == "5" or lc == "7" or lc == "9" { res = 1; }
                }
            }
            elif $c == 4 { res = "-" & $b; }
            elif $c == 5 { if is_safe_int_str($b) { res = 1; } }
            else { res = $b + 0; }
        }
        elif $a == 14 {
            if $c == 1 { ap_float_to_frac $b; res = ap_fn_str; }
            else { res = ap_fd_str; }
        }
        elif $a == 15 { eval_func $b, $c; if err == "" { ap_bf_from_parts eval_func, 0; res = ap_bf_from_parts; } }
        elif $a == 16 { if is_big($b) { res = 1; } }
        elif $a == 17 { if is_bigfrac($b) { res = 1; } }
        elif $a == 18 { if is_container($b) { res = 1; } }
        elif $a == 20 { local capp = cx_approx_node($b); if err == "" and capp != 0 { res = capp; } elif err == "" { set_err "无法求数值近似"; } }
        elif $a == 22 { ap_bf_from_parts_str $b, $c; res = ap_bf_from_parts_str; }
        elif $a == 23 { res = new_node(K.E, 0, 0, 0, 1, ""); }
        elif $a == 24 {
            if $c == 1 { mk_bigfloat ("-1e" & $b); } else { mk_bigfloat ("1e" & $b); }
            res = mk_bigfloat;
        }
        elif $a == 26 {
            res = specfunc_bf_eval($b, $c);
        }
        elif $a == 27 {
            res = specfunc_psi_float($b, $c);
        }
        else {
            local qv = ($b & "e" & int_str($c)) + 0;
            if not is_finite_num(qv) { set_err "数值结果不是有限数"; res = 0; }
            else { res = qv; }
        }
    } elif $op == 64 {
        if $a == 1 {
            if $b == 1 { set_err "数值不是有限数"; }
            elif $b == 2 { set_err "sqrt 的定义域错误"; }
            elif $b == 3 { set_err "ln 的定义域错误"; }
            elif $b == 4 { set_err "log 的定义域错误"; }
            elif $b == 5 { set_err "指数过大"; }
            elif $b == 6 { set_err "零的负次幂无定义"; }
            elif $b == 7 { set_err "负数的非整数次幂需要复数"; }
            elif $b == 8 { set_err "asin 的定义域错误"; }
            elif $b == 9 { set_err "acos 的定义域错误"; }
            elif $b == 10 { set_err "除数为零"; }
            elif $b == 11 { set_err "阶乘参数必须是非负整数"; }
            elif $b == 12 { set_err "gamma 的定义域错误"; }
            elif $b == 13 { set_err "acosh 的定义域错误"; }
            elif $b == 14 { set_err "atanh 的定义域错误"; }
            elif $b == 15 { set_err "zeta 目前只支持实数 s > 1"; }
            else { set_err "数值结果不是有限数"; }
        } elif $a == 2 {
            err = "";
            ev_strict_underflow = true;
            eval_expr $b;
            ev_strict_underflow = false;
            if err == "" {
                if is_finite_num(eval_expr) { res = new_float(eval_expr); } else { res = -2; }
            } elif err == "数值结果不是有限数" {
                err = ""; res = -2;
            }
        } elif $a == 3 {
            if nd_kind[$b] == K.Var and substr(nd_txt[$b], 1, 5) == "sqrt(" and find_char(nd_txt[$b], "/") > 0 {
                local st = nd_txt[$b];
                local sp1 = find_char(st, "(");
                local sp2 = find_char(st, ")");
                ap_str_sci substr(st, sp1 + 1, sp2 - 1);
                ap_tmp_mn = ap_sci_m; ap_tmp_en = ap_sci_e;
                ap_str_sci substr(st, sp2 + 2, length(st));
                res = 1;
            }
        } elif $a == 5 {
            if $b == 1 { res = ap_sci_m; }
            elif $b == 2 { res = ap_sci_e; }
            elif $b == 3 { res = ap_tmp_mn; }
            else { res = ap_tmp_en; }
        } elif $a == 6 { res = new_float($b); }
        elif $a == 7 { local qv = (fmt_dec($b) & "e" & int_str($c)) + 0; if is_finite_num(qv) { res = new_float(qv); } }
        elif $a == 8 {
            if $b == 1 { res = sqrt($c); }
            elif $b == 2 { res = ln($c); }
            elif $b == 3 { res = log($c); }
            elif $b == 4 { res = round($c); }
            elif $b == 5 { if is_finite_num($c) { res = 1; } }
            elif $b == 6 { res = sin($c); }
            elif $b == 7 { res = cos($c); }
            elif $b == 8 { res = floor($c); }
            else { res = antiln($c); }
        } elif $a == 9 { mk_cmp $b, $c, nd_num[ap_tmp_cn]; res = mk_cmp; }
        elif $a == 10 { ap_tmp_cn = $b; res = 1; }
        elif $a == 11 { mk_genfunc nd_txt[$b], $c; res = mk_genfunc; }
        elif $a == 28 { res = specfunc_psi_approx_node($b); }
        else { mk_func $b, $c; res = mk_func; }
    } elif $op == 65 {
        if $a == 1 { ig_ok = true; ig_converged = true; ig_vname = norm_ident($b); env_clear; delete ig_lo; delete ig_hi; delete ig_dep; ig_sp = 0; res = 1; }
        elif $a == 2 {
            if $b == 1 { res = ig_lo0; }
            elif $b == 2 { res = ig_hi0; }
            elif $b == 3 { res = ig_mode; }
            elif $b == 4 { res = ig_ta; }
            elif $b == 5 { res = ig_tb; }
            elif $b == 6 { res = ig_wk0; }
            else { res = ig_sp; }
        } elif $a == 3 {
            if $b == 1 { res = ig_x[$c]; }
            elif $b == 2 { res = ig_wk[$c]; }
            else { res = ig_wg[$c]; }
        } elif $a == 4 {
            ig_sp++;
            if ig_sp > length(ig_lo) { add $b to ig_lo; add $c to ig_hi; add ig_tmp_d to ig_dep; }
            else { ig_lo[ig_sp] = $b; ig_hi[ig_sp] = $c; ig_dep[ig_sp] = ig_tmp_d; }
            res = 1;
        } elif $a == 5 { ig_tmp_d = $b; res = 1; }
        elif $a == 6 { ig_cur_l = ig_lo[ig_sp]; ig_cur_h = ig_hi[ig_sp]; ig_cur_d = ig_dep[ig_sp]; ig_sp--; res = 1; }
        elif $a == 7 {
            if $b == 1 { res = ig_cur_l; }
            elif $b == 2 { res = ig_cur_h; }
            elif $b == 3 { res = ig_cur_d; }
            elif $b == 4 { res = ig_panel_k; }
            else { res = ig_panel_err; }
        } elif $a == 8 {
            env_set ig_vname, $c; err = ""; eval_expr $b;
            if err != "" { err = ""; ig_eval_ok = false; res = 0; }
            else { ig_eval_ok = is_finite_num(eval_expr); if ig_eval_ok { res = eval_expr; } else { res = 0; } }
        } elif $a == 9 { if ig_eval_ok { res = 1; } }
        elif $a == 10 { if $b == 0 { ig_ok = false; } if $c == 0 { ig_converged = false; } env_clear; res = 1; }
        else { ig_panel_k = $b; ig_panel_err = $c; res = 1; }
    } elif $op == 66 {
        res = alg_simp_full($a);
    } elif $op == 67 {
        pr_expr $a;
        res = cmd_simplify_node(pr_out);
    } elif $op == 68 {
        psi_make $a, $b;
        res = psi_make;
    } elif $op == 69 {
        specfunc_raw "zeta", $a;
        res = specfunc_raw;
    }
    return res;
}
