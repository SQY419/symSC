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
var simp_core_busy = false;

proc simp_clr_err exact_mode {
    if not $exact_mode and err != "" and ("#" & err) != "#表达式过大" {
        err = "";
    }
}

proc simplify_ast_core root, exact_mode {
    simplify_ast_core = 0;
    if $root == 0 { return 0; }
    rules_simplify $root;
    if err != "" {
        simp_clr_err $exact_mode;
        if err == "" { simplify_ast_core = $root; }
        return 0;
    }
    local cur = rules_simplify;
    if nd_kind[cur] == K.Num or nd_kind[cur] == K.Big {
        simplify_ast_core = cur;
        return 0;
    }
    combine_powers cur;
    if err == "" and combine_powers != 0 { cur = combine_powers; }
    simp_clr_err $exact_mode;
    if err != "" { return 0; }
    combine_powers cur;
    if err == "" and combine_powers != 0 { cur = combine_powers; }
    simp_clr_err $exact_mode;
    if err != "" { return 0; }
    combine_fractions cur;
    if err == "" and combine_fractions != 0 { cur = combine_fractions; }
    simp_clr_err $exact_mode;
    if err != "" { return 0; }
    local fr = frac_ratio_norm(cur);
    if err == "" and fr != 0 { cur = fr; }
    simp_clr_err $exact_mode;
    if err != "" { return 0; }
    normalize_big_fraction cur;
    if err == "" and normalize_big_fraction != 0 { cur = normalize_big_fraction; }
    simp_clr_err $exact_mode;
    if err != "" { return 0; }
    ng_try_cancel_fraction cur;
    if ng_try_cancel_fraction != 0 and err == "" {
        rules_simplify ng_try_cancel_fraction;
        if err == "" { cur = rules_simplify; }
    }
    simp_clr_err $exact_mode;
    if err != "" { return 0; }
    if not ($exact_mode and simp_exact) {
        local rit = 0;
        local rch = true;
        until rit >= 6 or rch == false or err != "" {
            local osig = nd_sig[cur];
            rationalize_expr cur;
            if err == "" and rationalize_expr != 0 and nd_sig[rationalize_expr] != osig {
                rules_simplify rationalize_expr;
                if err == "" { cur = rules_simplify; }
                rch = true;
            } else { rch = false; }
            rit++;
        }
        simp_clr_err $exact_mode;
        if err != "" { return 0; }
        poly_expandable cur;
        if poly_expandable {
            expand_expr cur;
            if err == "" {
                cur = expand_expr;
                rules_simplify cur;
                if err == "" { cur = rules_simplify; }
            }
            simp_clr_err $exact_mode;
            if err != "" { return 0; }
        }
    }
    fn_tidy_nested cur;
    if err == "" and fn_tidy_nested != 0 { cur = fn_tidy_nested; }
    simp_clr_err $exact_mode;
    if err != "" { return 0; }
    local cxr = cx_normalize(cur);
    if err == "" and cxr != 0 { cur = cxr; }
    simp_clr_err $exact_mode;
    if err != "" { return 0; }
    local hs = specfunc_try_hyp_exp_any(cur);
    if err == "" and hs != 0 and is_zero(hs) { cur = hs; }
    simp_clr_err $exact_mode;
    if err != "" { return 0; }
    local th = trig_half_tidy(cur);
    if err == "" and th != 0 { cur = th; }
    simp_clr_err $exact_mode;
    if err != "" { return 0; }
    simplify_ast_core = cur;
}

func alg_simp_full(e) {
    if simp_core_busy { return sp_rsimp($e); }
    err = "";
    local s_ex = simp_exact;
    simp_core_busy = true;
    simplify_ast_core $e, false;
    simp_core_busy = false;
    simp_exact = s_ex;
    if ("#" & err) == "#表达式过大" { return 0; }
    err = "";
    if simplify_ast_core != 0 { return simplify_ast_core; }
    return $e;
}
func alg_op(op, a, b, c) {
    if $op == 1 {
        mk_func $a, $b;
        return mk_func;
    } elif $op == 2 {
        new_func_raw $a, $b;
        return new_func_raw;
    } elif $op == 3 {
        mk_genfunc nd_txt[$a], $b;
        return mk_genfunc;
    } elif $op == 4 {
        return p2e_make_exp($a);
    } elif $op == 5 {
        mk_undef;
        return mk_undef;
    } elif $op == 6 {
        if nd_sig[$a] == nd_sig[$b] { return 1; }
        return 0;
    } elif $op == 7 {
        if $a == 1 {
            local se7a = err; err = "";
            expand_expr $b;
            local r7a = 0;
            if err == "" and expand_expr != 0 { r7a = expand_expr; }
            err = se7a;
            return r7a;
        } elif $a == 2 {
            local se7b = err; err = "";
            rules_simplify $b;
            local r7b = 0;
            if err == "" and rules_simplify != 0 { r7b = rules_simplify; }
            err = se7b;
            return r7b;
        } elif $a == 3 {
            local se7c = err; err = "";
            trig_simplify $b;
            local r7c = 0;
            if err == "" and trig_simplify != 0 { r7c = trig_simplify; }
            err = se7c;
            return r7c;
        } elif $a == 4 {
            tg_special $b, $c;
            return tg_special;
        } elif $a == 5 {
            pc_has_var $b;
            if pc_has_var { return 1; }
            return 0;
        } elif $a == 6 {
            if cx_needs($b) { return 1; }
            return 0;
        } elif $a == 7 {
            if is_big($b) { return 1; }
            return 0;
        } elif $a == 8 {
            return MAX_TRIG_MULT;
        } elif $a == 9 {
            if $b == 1 { tt_fast_even = true; } else { tt_fast_even = false; }
            return 0;
        } elif $a == 10 {
            local pn = new_node(K.Pi, 0, 0, 0, 1, "");
            if pn != 0 { nd_sig[pn] = "PI"; nd_deg[pn] = 0; }
            return pn;
        }
        return 0;
    } elif $op == 8 {
        if $a == 1 { ctb_begin $b; return 1; }
        elif $a == 2 { ctb_add $b; return 1; }
        elif $a == 3 { ctb_end; return ctb_out; }
        elif $a == 4 { return ct_elems[nd_num[$b] + $c - 1]; }
        elif $a == 5 { if ctb_depth > 0 { ctb_depth--; } return 0; }
        return 0;
    } elif $op == 9 {
        mk_cmp $a, $b, $c;
        return mk_cmp;
    } elif $op == 10 {
        tt_even_pow $a, $b, $c;
        return tt_even_pow;
    } elif $op == 11 {
        if $a == 1 {
            rat_mul nd_num[$b], nd_den[$b], nd_num[$c], nd_den[$c];
            if rok { mk_num rn, rd; return mk_num; }
            return $b;
        } elif $a == 2 {
            sign_of $b;
            local s11 = sign_of;
            if s11 == 4 and is_big($b) {
                if length(nd_txt[$b]) > 0 and nd_txt[$b][1] == "-" { return -1; }
                return 1;
            } elif s11 == 4 and nd_kind[$b] == K.BigFloat {
                if nd_num[$b] < 0 { return -1; }
                elif nd_num[$b] > 0 { return 1; }
            }
            return s11;
        } elif $a == 3 {
            mk_num nd_num[$b], 2 * nd_den[$b];
            return mk_num;
        }
        return 0;
    } elif $op == 20 {
        return ra_try_add_terms($a, $b);
    } elif $op == 21 {
        return ra_cmp_zero_pair($a, $b, $c);
    } elif $op == 30 {
        apart_set_content $a, $b;
        return 1;
    } elif $op == 31 {
        if $a == 1 { return apart_cn; }
        elif $a == 2 { return apart_cd; }
        elif $a == 3 { return length(irr_soln); }
        elif $a == 4 { return irr_colfi[$b]; }
        elif $a == 5 { return irr_colk[$b]; }
        elif $a == 6 { return irr_colx[$b]; }
        elif $a == 7 { return irr_soln[$b]; }
        elif $a == 8 { return length(irr_fac); }
        elif $a == 9 { return irr_fac[$b]; }
        elif $a == 10 { return irr_fmult[$b]; }
        elif $a == 11 { return irr_fdeg[$b]; }
        elif $a == 12 { return irr_part_ast; }
        elif $a == 13 { return apart_neg; }
        elif $a == 14 { apart_neg = $b; return $b; }
        return 0;
    } elif $op == 32 {
        apart_chain $a, $b;
        return apart_chain;
    } elif $op == 33 {
        if irr_fdeg[$a] < irr_fdeg[$b] or (irr_fdeg[$a] == irr_fdeg[$b] and (nd_sig[irr_fac[$a]] < nd_sig[irr_fac[$b]] or (nd_sig[irr_fac[$a]] == nd_sig[irr_fac[$b]] and $a < $b))) {
            return 1;
        }
        return 0;
    } elif $op == 34 {
        rat_div nd_num[$a], nd_den[$a], apart_cn, apart_cd;
        if rok == false or err != "" {
            if err == "" { set_err "部分分式系数溢出"; }
            return 0;
        }
        mk_num rn, rd;
        if mk_num == 0 or err != "" {
            if err == "" { set_err "部分分式构造失败"; }
            return 0;
        }
        return mk_num;
    } elif $op == 35 {
        if err == "" {
            if $a == 1 { set_err "部分分式构造失败"; }
            elif $a == 2 { set_err "部分分式化简失败"; }
            else { set_err "部分分式累加溢出"; }
        }
        return 0;
    } elif $op == 36 {
        err = "";
        local src = integ_combine($a);
        if src == 0 or err != "" { err = ""; return $a; }
        return src;
    } elif $op == 37 {
        if $a == 1 { mk_mul $b, $c; return mk_mul; }
        mk_add $b, $c;
        return mk_add;
    } elif $op >= 40 and $op < 60 {
        return sqt_op($op - 40, $a, $b, $c);
    } elif $op == 60 {
        cx_or = $a; cx_oi = $b; return 1;
    } elif $op == 61 {
        if $a == 1 { return cx_or; }
        return cx_oi;
    } elif $op == 62 {
        if $a == 1 { if cx_needs($b) { return 1; } return 0; }
        elif $a == 2 { return cx_real_sign($b); }
        elif $a == 3 { return cx_neg_clean($b); }
        elif $a == 4 { return cx_trig_node($b, $c); }
        elif $a == 5 { if $b == 1 { cx_arg_ok = true; } else { cx_arg_ok = false; } return 1; }
        elif $a == 6 { if cx_arg_ok { return 1; } return 0; }
        elif $a == 7 { cx_pr = $b; cx_pi = $c; cx_pok = true; return 1; }
        return 0;
    } elif $op == 63 {
        if $a == 1 { ap_bf_from_parts $b, $c; return ap_bf_from_parts; }
        elif $a == 2 { ap_big $b; return ap_big; }
        elif $a == 3 { mk_bigfloat $b; return mk_bigfloat; }
        elif $a == 4 { mk_bf_add $b, $c; return mk_bf_add; }
        elif $a == 5 { bf_parts $b, 2; if is_finite_num(bf_m2) { return 1; } return 0; }
        elif $a == 6 { bf_parts $b, 1; if is_finite_num(bf_m1) and is_finite_num(bf_e1) { return 1; } return 0; }
        elif $a == 7 {
            if $b == 1 { return bf_m1; }
            elif $b == 2 { return bf_e1; }
            elif $b == 3 { return bf_es1; }
            elif $b == 4 { return bf_m2; }
            return bf_es2;
        }
        elif $a == 8 { return int_str($b); }
        elif $a == 10 { return $b & fmt_zeros($c); }
        elif $a == 11 { return substr($b, 1, $c); }
        elif $a == 12 { return substr($b, $c, length($b)); }
        elif $a == 13 {
            if $c == 1 { return bi_norm($b); }
            elif $c == 2 { if length($b) > 0 and $b[1] == "-" { return 1; } return 0; }
            elif $c == 3 {
                if length($b) > 0 {
                    local lc = $b[length($b)];
                    if lc == "1" or lc == "3" or lc == "5" or lc == "7" or lc == "9" { return 1; }
                }
                return 0;
            }
            elif $c == 4 { return "-" & $b; }
            elif $c == 5 { if is_safe_int_str($b) { return 1; } return 0; }
            return $b + 0;
        }
        elif $a == 14 {
            if $c == 1 { ap_float_to_frac $b; return ap_fn_str; }
            return ap_fd_str;
        }
        elif $a == 15 {
            eval_func $b, $c;
            if err == "" { ap_bf_from_parts eval_func, 0; return ap_bf_from_parts; }
            return 0;
        }
        elif $a == 16 { if is_big($b) { return 1; } return 0; }
        elif $a == 17 { if is_bigfrac($b) { return 1; } return 0; }
        elif $a == 18 { if is_container($b) { return 1; } return 0; }
        elif $a == 20 {
            local capp = cx_approx_node($b);
            if err == "" and capp != 0 { return capp; }
            if err == "" { set_err "无法求数值近似"; }
            return 0;
        }
        elif $a == 22 { ap_bf_from_parts_str $b, $c; return ap_bf_from_parts_str; }
        elif $a == 23 { return new_node(K.E, 0, 0, 0, 1, ""); }
        elif $a == 24 {
            if $c == 1 { mk_bigfloat ("-1e" & $b); } else { mk_bigfloat ("1e" & $b); }
            return mk_bigfloat;
        }
        elif $a == 27 {
            if $b == 1 { return psi_b2k[$c]; }
            if $b == 2 { return spc_lanczos[$c]; }
            if $b == 3 { psi_domain_undef = ($c == 1); return 1; }
            if $b == 4 { spc_gok = true; spc_gr = $c; return 1; }
            if $b == 5 { spc_gi = $c; return 1; }
            if $b == 6 { spc_pole = true; return 1; }
            if $b == 7 { if psi_domain_undef { return 1; } return 0; }
            return 0;
        }
        elif $a == 28 {
            return specfunc_fold_gamma_leaf($b);
        }
        local qv = ($b & "e" & int_str($c)) + 0;
        if not is_finite_num(qv) { set_err "数值结果不是有限数"; return 0; }
        return qv;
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
            elif $b == 16 { set_err "Psi 的阶数必须是非负整数"; }
            elif $b == 17 { set_err "Psi 的阶数过大"; }
            elif $b == 19 { set_err "未知函数 " & $c; }
            else { set_err "数值结果不是有限数"; }
            return 0;
        } elif $a == 2 {
            err = "";
            ev_strict_underflow = true;
            eval_expr $b;
            ev_strict_underflow = false;
            if err == "" {
                if is_finite_num(eval_expr) { return new_float(eval_expr); }
                return -2;
            } elif err == "数值结果不是有限数" {
                err = "";
                return -2;
            }
            return 0;
        } elif $a == 3 {
            if nd_kind[$b] == K.Var and substr(nd_txt[$b], 1, 5) == "sqrt(" and find_char(nd_txt[$b], "/") > 0 {
                local st = nd_txt[$b];
                local sp1 = find_char(st, "(");
                local sp2 = find_char(st, ")");
                ap_str_sci substr(st, sp1 + 1, sp2 - 1);
                ap_tmp_mn = ap_sci_m; ap_tmp_en = ap_sci_e;
                ap_str_sci substr(st, sp2 + 2, length(st));
                return 1;
            }
            return 0;
        } elif $a == 5 {
            if $b == 1 { return ap_sci_m; }
            elif $b == 2 { return ap_sci_e; }
            elif $b == 3 { return ap_tmp_mn; }
            return ap_tmp_en;
        } elif $a == 6 { return new_float($b); }
        elif $a == 7 {
            local qv7 = (fmt_dec($b) & "e" & int_str($c)) + 0;
            if is_finite_num(qv7) { return new_float(qv7); }
            return 0;
        }
        elif $a == 8 {
            if $b == 1 { return sqrt($c); }
            elif $b == 2 { return ln($c); }
            elif $b == 3 { return log($c); }
            elif $b == 4 { return round($c); }
            elif $b == 5 { if is_finite_num($c) { return 1; } return 0; }
            elif $b == 6 { return sin($c); }
            elif $b == 7 { return cos($c); }
            elif $b == 8 { return floor($c); }
            elif $b == 10 { return atan($c); }
            return antiln($c);
        } elif $a == 9 { mk_cmp $b, $c, nd_num[ap_tmp_cn]; return mk_cmp; }
        elif $a == 10 { ap_tmp_cn = $b; return 1; }
        elif $a == 11 { mk_genfunc nd_txt[$b], $c; return mk_genfunc; }
        elif $a == 28 { return specfunc_psi_approx_node($b); }
        mk_func $b, $c;
        return mk_func;
    } elif $op == 65 {
        if $a == 1 { ig_ok = true; ig_converged = true; ig_vname = norm_ident($b); env_clear; delete ig_lo; delete ig_hi; delete ig_dep; ig_sp = 0; return 1; }
        elif $a == 2 {
            if $b == 1 { return ig_lo0; }
            elif $b == 2 { return ig_hi0; }
            elif $b == 3 { return ig_mode; }
            elif $b == 4 { return ig_ta; }
            elif $b == 5 { return ig_tb; }
            elif $b == 6 { return ig_wk0; }
            return ig_sp;
        } elif $a == 3 {
            if $b == 1 { return ig_x[$c]; }
            elif $b == 2 { return ig_wk[$c]; }
            return ig_wg[$c];
        } elif $a == 4 {
            ig_sp++;
            if ig_sp > length(ig_lo) { add $b to ig_lo; add $c to ig_hi; add ig_tmp_d to ig_dep; }
            else { ig_lo[ig_sp] = $b; ig_hi[ig_sp] = $c; ig_dep[ig_sp] = ig_tmp_d; }
            return 1;
        } elif $a == 5 { ig_tmp_d = $b; return 1; }
        elif $a == 6 { ig_cur_l = ig_lo[ig_sp]; ig_cur_h = ig_hi[ig_sp]; ig_cur_d = ig_dep[ig_sp]; ig_sp--; return 1; }
        elif $a == 7 {
            if $b == 1 { return ig_cur_l; }
            elif $b == 2 { return ig_cur_h; }
            elif $b == 3 { return ig_cur_d; }
            elif $b == 4 { return ig_panel_k; }
            return ig_panel_err;
        } elif $a == 8 {
            env_set ig_vname, $c; err = ""; eval_expr $b;
            if err != "" { err = ""; ig_eval_ok = false; return 0; }
            ig_eval_ok = is_finite_num(eval_expr);
            if ig_eval_ok { return eval_expr; }
            return 0;
        } elif $a == 9 { if ig_eval_ok { return 1; } return 0; }
        elif $a == 10 { if $b == 0 { ig_ok = false; } if $c == 0 { ig_converged = false; } env_clear; return 1; }
        ig_panel_k = $b; ig_panel_err = $c; return 1;
    } elif $op == 66 {
        return alg_simp_full($a);
    } elif $op == 67 {
        pr_expr $a;
        return cmd_simplify_node(pr_out);
    } elif $op == 68 {
        psi_make $a, $b;
        return psi_make;
    } elif $op == 69 {
        specfunc_raw "zeta", $a;
        return specfunc_raw;
    } elif $op == 70 {
        if $a == 1 {
            if defint_eval_value_at($b, df_cur_vname, $c) { return 1; }
            return 0;
        }
        if $a == 2 { return defint_sample; }
        if $a == 3 {
            if $b == 1 { if $c == 0 { return length(df_dens); } return df_dens[$c]; }
            if $b == 2 { if $c == 0 { return length(df_logs); } return df_logs[$c]; }
            if $b == 3 { if $c == 0 { return length(df_cos_dens); } return df_cos_dens[$c]; }
            if $b == 4 { if $c == 0 { return length(df_sin_dens); } return df_sin_dens[$c]; }
            if $c == 0 { return length(df_trig_dens); }
            return df_trig_dens[$c];
        }
        if $a == 4 {
            if $b == 1 { ig_mode = $c; return 1; }
            if $b == 2 { ig_lo0 = $c; return 1; }
            if $b == 3 { ig_hi0 = $c; return 1; }
            if $b == 4 { ig_ta = $c; return 1; }
            if $b == 5 { ig_tb = $c; return 1; }
            if $b == 6 { if err == "" and ig_ok and ig_converged { return 1; } return 0; }
            if $b == 7 { defint_collect_singular $c, df_cur_vname; return 1; }
            if $b == 8 { df_bnd_ok = true; return $c; }
            if $b == 9 { df_bnd_ok = false; return 0; }
            if $b == 10 { return ig_lo0; }
            if $b == 11 { return ig_hi0; }
            if $b == 12 { return ig_ta; }
            return ig_tb;
        }
        return 0;
    } elif $op == 71 {
        if $a >= 5 { return ng_op($a, $b, $c); }
        if $a == 1 {
            if $b == 1 { return ng_ex; }
            if $b == 2 { return ng_grid; }
            if $b == 3 { return ng_mx; }
            if $b == 4 { return ng_my; }
            if $b == 5 { return ng_nv; }
            if $b == 6 { return ng_mode; }
            if $b == 7 { if ng_ok { return 1; } return 0; }
            if $b == 8 { ng_ok = false; return 0; }
            if $b == 9 { return ng_dims[$c]; }
            if $b == 10 { return ng_strides[$c]; }
            if $b == 11 { return ng_pts_off[$c]; }
            if $b == 12 { return ng_pts[$c]; }
            return ng_cmins[$c];
        }
        if $a == 2 {
            if $b == 0 {
                delete ng_iv_n; delete ng_iv_d; delete ng_ic_n; delete ng_ic_d;
                local q71 = 1; until q71 > $c { add 0 to ng_ic_n; add 1 to ng_ic_d; q71++; }
                return 1;
            }
            if $b == 1 { add ng_vals_n[$c] to ng_iv_n; add ng_vals_d[$c] to ng_iv_d; return 1; }
            if $b == 2 { delete ng_basis; local b71 = 1; until b71 > $c { add 0 to ng_basis; b71++; } ng_basis[1] = 1; rn_fn = 1; return 1; }
            if $b == 3 {
                local z71 = length(ng_basis) - 1;
                until z71 < 0 {
                    local prev71 = 0; if z71 > 0 { prev71 = ng_basis[z71]; }
                    ng_basis[z71 + 1] = prev71 - $c * ng_basis[z71 + 1];
                    z71--;
                }
                return 1;
            }
            if $b == 4 { rn_fn = $c; return 1; }
            if $b == 5 { if safe_mul_ok($b * 0 + rn_fn, $c) { rn_fn = rn_fn * $c; return 1; } ng_ok = false; return 0; }
            if $b == 6 {
                rat_div ng_iv_n[$c], ng_iv_d[$c], rn_fn, 1;
                if not rok { ng_ok = false; return 0; }
                rn_detn = rn; rn_detd = rd; return 1;
            }
            if $b == 7 {
                rat_mul rn_detn, rn_detd, ng_basis[$c], 1;
                if not rok { ng_ok = false; return 0; }
                rat_add ng_ic_n[$c], ng_ic_d[$c], rn, rd;
                if not rok { ng_ok = false; return 0; }
                ng_ic_n[$c] = rn; ng_ic_d[$c] = rd; return 1;
            }
            ng_vals_n[$b - 8] = ng_ic_n[$c]; ng_vals_d[$b - 8] = ng_ic_d[$c];
            return 1;
        }
        if $a == 3 {
            if $b == 0 { if ng_vals_n[$c] != 0 { return 1; } return 0; }
            if $b == 1 { delete ng_candmin; delete ng_delta; local c71 = 1; until c71 > $c { add 1000000 to ng_candmin; add 0 to ng_delta; c71++; } return 1; }
            if $b == 2 { if $c < ng_candmin[rn_fn] { ng_candmin[rn_fn] = $c; } return 1; }
            if $b == 3 { return ng_candmin[$c]; }
            if $b == 4 { ng_delta[$c] = rn_fn; return 1; }
            if $b == 5 { return ng_delta[$c]; }
            if $b == 6 { delete ng_exps; local e71 = 1; until e71 > $c { add 0 to ng_exps; e71++; } return 1; }
            if $b == 7 { ng_exps[$c] = rn_fn; return 1; }
            ng_term_ast ng_vals_n[$c], ng_vals_d[$c];
            return ng_term_ast;
        }
        if $a == 4 {
            if $b == 0 {
                err = ""; poly_reset; collect_vars_ast $c; poly_from_ast $c;
                if poly_from_ast == 0 or not poly_ok or pv_count <= 2 or err != "" {
                    if ("#" & err) != "#表达式过大" { err = ""; }
                    return 0;
                }
                rn_detn = poly_from_ast; return pv_count;
            }
            if $b == 1 { return pv_name[$c]; }
            if $b == 2 { delete ngc_keys; delete ngc_e1; delete ngc_e2; delete ngc_basts; return pt_count; }
            if $b == 3 { if pt_poly[$c] == rn_detn and pt_n[$c] != 0 { return 1; } return 0; }
            if $b == 4 { mk_num pt_n[$c], pt_d[$c]; return mk_num; }
            if $b == 5 { return pt_exp[($c - 1) * pv_count + rn_fn]; }
            if $b == 6 {
                local key71 = rn_fn & "," & rn_fd;
                local bi71 = 1;
                until bi71 > length(ngc_keys) {
                    if ("#" & ngc_keys[bi71]) == ("#" & key71) {
                        mk_add ngc_basts[bi71], $c; ngc_basts[bi71] = mk_add; return 1;
                    }
                    bi71++;
                }
                add key71 to ngc_keys; add rn_fn to ngc_e1; add rn_fd to ngc_e2; add $c to ngc_basts;
                return 1;
            }
            if $b == 7 { rn_fd = $c; return 1; }
            if $b == 8 { return length(ngc_basts); }
            if $b == 9 { return ngc_basts[$c]; }
            if $b == 10 { return ng_small_gcd($c, ngc_basts[rn_fn]); }
            if $b == 11 { if is_num_like($c) { return 1; } return 0; }
            if $b == 12 {
                err = "";
                ng_div_roots ngc_basts[$c], ngc_cont;
                if err != "" {
                    if ("#" & err) != "#表达式过大" { err = ""; }
                    return 0;
                }
                return ng_div_roots;
            }
            if $b == 13 { return ngc_e1[$c]; }
            if $b == 14 { return ngc_e2[$c]; }
            if $b == 15 { ngc_cont = $c; return 1; }
            ngc_prim = $c; return 1;
        }
        return 0;
    } elif $op == 72 {
        return bp_op($a, $b, $c);
    } elif $op == 73 {
        return sym_op($a, $b, $c);
    }
    return 0;
}
