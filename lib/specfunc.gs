# Special functions (hyperbolic, inverse hyperbolic, factorial, gamma, floor, ceil),
# linear algebra matrix buffer primitives (la_op), and Laplace helpers (sp_op).

func is_known_specfunc(nm) {
    local k = "#" & $nm;
    return k == "#sinh" or k == "#cosh" or k == "#tanh" or k == "#asinh" or k == "#acosh" or k == "#atanh" or k == "#factorial" or k == "#gamma" or k == "#floor" or k == "#ceil";
}

proc specfunc_raw nm, ch {
    specfunc_raw = new_node(K.Unknown, $ch, 0, 0, 1, $nm);
    if specfunc_raw != 0 {
        nd_sig[specfunc_raw] = "G" & $nm & "(" & nd_sig[$ch] & ")";
        nd_deg[specfunc_raw] = 1;
    }
}

# Exact BigInt factorial n! for 0 <= n <= limit.
func specfunc_fact_int(n) {
    if $n < 0 {
        set_err "阶乘参数必须是非负整数";
        return 0;
    }
    local maxn = 1000;
    if unlimited_mode { maxn = 5000; }
    if $n > maxn {
        set_err "阶乘参数过大";
        return 0;
    }
    if $n <= 1 {
        mk_num 1, 1;
        return mk_num;
    }
    return vm_laplace(12, $n, 0, 0);
}

func specfunc_gamma_half(m) {
    return vm_laplace(13, $m, 0, 0);
}

func specfunc_floor_ceil_rat(ns, ds, is_ceil) {
    return vm_laplace(14, $ns, $ds, $is_ceil);
}

# Verified floor/ceil on a variable-free real constant expression u.
func specfunc_floor_ceil_const(u, is_ceil) {
    if $u == 0 { return 0; }
    if is_int_node($u) { return $u; }
    if nd_kind[$u] == K.Num {
        return specfunc_floor_ceil_rat(int_str(nd_num[$u]), int_str(nd_den[$u]), $is_ceil);
    }
    if is_bigfrac($u) {
        bigfrac_text $u;
        local bf = bigfrac_text;
        local sl = find_char(bf, "/");
        if sl > 0 {
            return specfunc_floor_ceil_rat(substr(bf, 1, sl - 1), substr(bf, sl + 1, length(bf)), $is_ceil);
        }
        return int_str_node(bf);
    }
    if nd_kind[$u] == K.Float or nd_kind[$u] == K.BigFloat {
        cmp_float_to_rat $u;
        if cmp_rok {
            return specfunc_floor_ceil_rat(cmp_rn, cmp_rd, $is_ceil);
        }
    }
    if not cx_is_const_real($u) or cx_has_i($u) { return 0; }
    if is_zero_strong($u) {
        mk_num 0, 1;
        return mk_num;
    }
    local se = err;
    err = "";
    env_clear;
    eval_expr $u;
    local fv = eval_expr;
    local eok = (err == "" and is_finite_num(fv) and abs(fv) <= 100000000000000);
    err = se;
    if not eok { return 0; }
    local cand = floor(fv);
    if $is_ceil == 1 {
        cand = 0 - floor(0 - fv);
    }
    # Verify exact inequality bracket via mk_cmp (adjusting by +-1 if fv rounded across an integer)
    local step = 0;
    until step >= 3 {
        local lo_v = cand - $is_ceil;
        mk_num lo_v, 1; local lo_n = mk_num;
        mk_num lo_v + 1, 1; local hi_n = mk_num;
        local c_lo = as_cmp_nodes(lo_n, $u);
        local c_hi = as_cmp_nodes($u, hi_n);
        if c_lo == -1 and c_hi == -1 {
            if $is_ceil == 0 { return lo_n; }
            return hi_n;
        }
        if c_lo == 0 and $is_ceil == 0 { return lo_n; }
        if c_hi == 0 and $is_ceil == 1 { return hi_n; }
        if c_lo == 1 or (c_lo == 0 and $is_ceil == 1) { cand--; }
        elif c_hi == 1 or (c_hi == 0 and $is_ceil == 0) { cand++; }
        else { return 0; }
        step++;
    }
    return 0;
}

func specfunc_floor_ceil_add(u, is_ceil) {
    if as_cnt == 0 or nd_kind[$u] != K.Add { return 0; }
    return vm_laplace(7, $u, 0, $is_ceil);
}

# Non-recursive 1D/2D container mapper for special functions.
proc specfunc_map_cont nm, c {
    local outer_k = nd_kind[$c];
    local outer_n = nd_den[$c];
    local outer_s = nd_num[$c];
    ctb_begin outer_k;
    local i = 1;
    until i > outer_n or err != "" {
        local elem = ct_elems[outer_s + i - 1];
        if is_container(elem) {
            local inner_k = nd_kind[elem];
            local inner_n = nd_den[elem];
            local inner_s = nd_num[elem];
            ctb_begin inner_k;
            local j = 1;
            until j > inner_n or err != "" {
                specfunc_make $nm, ct_elems[inner_s + j - 1];
                local r2 = specfunc_make;
                if err == "" and r2 != 0 { ctb_add r2; }
                j++;
            }
            if err != "" { ctb_depth--; } else { ctb_end; ctb_add ctb_out; }
        } else {
            specfunc_make $nm, elem;
            local r1 = specfunc_make;
            if err == "" and r1 != 0 { ctb_add r1; }
        }
        i++;
    }
    if err != "" {
        ctb_depth--;
        specfunc_map_cont = 0;
    } else {
        ctb_end;
        specfunc_map_cont = ctb_out;
    }
}

proc specfunc_make nm, ch {
    if $ch == 0 or err != "" {
        specfunc_make = 0;
    } elif nd_kind[$ch] == K.UN {
        mk_undef;
        specfunc_make = mk_undef;
    } elif nd_kind[$ch] == K.Bool or nd_kind[$ch] == K.Nil {
        local cc = num_coerce($ch);
        specfunc_make $nm, cc;
    } elif is_container($ch) {
        specfunc_map_cont $nm, $ch;
        specfunc_make = specfunc_map_cont;
    } else {
        local k = "#" & $nm;
        local ck = nd_kind[$ch];
        if k == "#sinh" or k == "#cosh" or k == "#tanh" or k == "#asinh" or k == "#acosh" or k == "#atanh" {
            if is_zero($ch) and k != "#acosh" {
                if k == "#cosh" { mk_num 1, 1; } else { mk_num 0, 1; }
                specfunc_make = mk_num;
            } elif is_one($ch) and k == "#acosh" {
                mk_num 0, 1; specfunc_make = mk_num;
            } elif k == "#atanh" and (ck == K.Inf or is_one($ch) or (ck == K.Num and nd_num[$ch] == -1 and nd_den[$ch] == 1)) {
                mk_undef; specfunc_make = mk_undef;
            } elif ck == K.Inf {
                local sg = nd_num[$ch];
                if k == "#sinh" or k == "#asinh" { mk_inf sg; specfunc_make = mk_inf; }
                elif k == "#cosh" { mk_inf 1; specfunc_make = mk_inf; }
                elif k == "#tanh" { mk_num sg, 1; specfunc_make = mk_num; }
                elif sg > 0 { mk_inf 1; specfunc_make = mk_inf; }
                else { mk_undef; specfunc_make = mk_undef; }
            } elif ck == K.Unknown and ("#a" & $nm) == ("#" & nd_txt[$ch]) {
                local u = nd_a[$ch];
                local dom_ok = not cx_needs(u);
                if dom_ok and k == "#cosh" {
                    sign_of u;
                    if sign_of == -1 or sign_of == 0 or sign_of == 3 { dom_ok = false; }
                    elif cx_is_const_real(u) { mk_num 1, 1; if as_cmp_nodes(u, mk_num) == -1 { dom_ok = false; } }
                    elif as_cnt > 0 and as_cmp_one_sign(u) == -1 { dom_ok = false; }
                } elif dom_ok and k == "#tanh" {
                    if sg_is_out_of_unit(u) { dom_ok = false; }
                    elif cx_is_const_real(u) { mk_func K.Abs, u; local au = mk_func; mk_num 1, 1; if as_cmp_nodes(au, mk_num) >= 0 { dom_ok = false; } }
                }
                if dom_ok { specfunc_make = u; } else { specfunc_raw $nm, $ch; specfunc_make = specfunc_raw; }
            } elif ck == K.Unknown and ("#" & $nm) == ("#a" & nd_txt[$ch]) and not cx_needs(nd_a[$ch]) {
                if k == "#acosh" {
                    mk_func K.Abs, nd_a[$ch];
                    specfunc_make = mk_func;
                } else {
                    specfunc_make = nd_a[$ch];
                }
            } else {
                tg_neg_arg $ch;
                if tg_neg_arg != 0 and k != "#acosh" {
                    specfunc_raw $nm, tg_neg_arg;
                    if k == "#cosh" { specfunc_make = specfunc_raw; }
                    else { mk_neg specfunc_raw; specfunc_make = mk_neg; }
                } else {
                    specfunc_raw $nm, $ch;
                    specfunc_make = specfunc_raw;
                }
            }
        } elif k == "#factorial" {
            if ck == K.Inf {
                if nd_num[$ch] > 0 { mk_inf 1; specfunc_make = mk_inf; } else { mk_undef; specfunc_make = mk_undef; }
            } elif is_int_node($ch) {
                if is_big($ch) {
                    local bt = bi_norm(nd_txt[$ch]);
                    if length(bt) > 0 and bt[1] == "-" { set_err "阶乘参数必须是非负整数"; } else { set_err "阶乘参数过大"; }
                    specfunc_make = 0;
                } else { specfunc_make = specfunc_fact_int(nd_num[$ch]); }
            } elif ck == K.Num or ck == K.Float or ck == K.BigFloat or cx_has_i($ch) or cx_is_const_real($ch) {
                set_err "阶乘参数必须是非负整数"; specfunc_make = 0;
            } else { specfunc_raw "factorial", $ch; specfunc_make = specfunc_raw; }
        } elif k == "#gamma" {
            if ck == K.Inf {
                if nd_num[$ch] > 0 { mk_inf 1; specfunc_make = mk_inf; } else { mk_undef; specfunc_make = mk_undef; }
            } elif is_int_node($ch) {
                if is_big($ch) {
                    local bt = bi_norm(nd_txt[$ch]);
                    if ("#" & bt) == "#0" or (length(bt) > 0 and bt[1] == "-") { set_err "gamma 的定义域错误"; } else { set_err "阶乘参数过大"; }
                    specfunc_make = 0;
                } elif nd_num[$ch] <= 0 { set_err "gamma 的定义域错误"; specfunc_make = 0; }
                else { specfunc_make = specfunc_fact_int(nd_num[$ch] - 1); }
            } elif ck == K.Num and nd_den[$ch] == 2 and abs(nd_num[$ch]) <= 81 {
                specfunc_make = specfunc_gamma_half(nd_num[$ch]);
            } else { specfunc_raw "gamma", $ch; specfunc_make = specfunc_raw; }
        } elif k == "#floor" or k == "#ceil" {
            local is_c = 0;
            if k == "#ceil" { is_c = 1; }
            if ck == K.Inf or is_int_node($ch) or (as_cnt > 0 and as_int_parity($ch) >= 1) {
                specfunc_make = $ch;
            } else {
                local fc = specfunc_floor_ceil_const($ch, is_c);
                if fc != 0 { specfunc_make = fc; }
                else {
                    local fa = specfunc_floor_ceil_add($ch, is_c);
                    if fa != 0 { specfunc_make = fa; }
                    else { specfunc_raw $nm, $ch; specfunc_make = specfunc_raw; }
                }
            }
        } else {
            specfunc_raw $nm, $ch;
            specfunc_make = specfunc_raw;
        }
    }
}

# ---- Multiplicative hyperbolic & adjacent factorial cancellation ---------

list rms_stk;

proc rule_mul_specfunc node {
    rule_mul_specfunc = 0;
    if $node == 0 or nd_kind[$node] != K.Mul { return 0; }
    delete rms_stk;
    local sp = 1;
    local ucnt = 0;
    add $node to rms_stk;
    until sp == 0 or ucnt >= 2 {
        local x = rms_stk[sp];
        sp--;
        if nd_kind[x] == K.Mul {
            sp++; if sp > length(rms_stk) { add nd_b[x] to rms_stk; } else { rms_stk[sp] = nd_b[x]; }
            sp++; if sp > length(rms_stk) { add nd_a[x] to rms_stk; } else { rms_stk[sp] = nd_a[x]; }
        } elif nd_kind[x] == K.Unknown or (nd_kind[x] == K.Pow and nd_den[x] == 1 and nd_kind[nd_a[x]] == K.Unknown) {
            ucnt++;
        }
    }
    if ucnt >= 2 {
        rule_mul_specfunc = vm_laplace(6, $node, 0, 0);
    }
}

# ---- Numeric evaluation & BigFloat Lanczos/Stirling Gamma ----------------

func specfunc_lanczos_pos(z) {
    local a = 0.99999999999980993;
    a += 676.5203681218851 / $z;
    a += -1259.1392167224028 / ($z + 1);
    a += 771.32342877765313 / ($z + 2);
    a += -176.61502916214059 / ($z + 3);
    a += 12.507343278686905 / ($z + 4);
    a += -0.13857109526572012 / ($z + 5);
    a += 0.0000099843695780195716 / ($z + 6);
    a += 0.00000015056327351493116 / ($z + 7);
    local t = $z + 6.5;
    local lnv = 0.91893853320467274 + ($z - 0.5) * ln(t) - t + ln(a);
    return antiln(lnv);
}

func specfunc_gamma_float(x) {
    if not is_finite_num($x) {
        set_err "数值结果不是有限数";
        return 0;
    }
    if $x >= 0.5 {
        if $x > 171.6 {
            set_err "数值结果不是有限数";
            return 0;
        }
        local v = specfunc_lanczos_pos($x);
        if not is_finite_num(v) {
            set_err "数值结果不是有限数";
            return 0;
        }
        return v;
    }
    if $x == floor($x) {
        set_err "gamma 的定义域错误";
        return 0;
    }
    local zm = $x - 2 * floor($x / 2);
    local sp = sin(180 * zm);
    if abs(sp) <= 1e-15 {
        set_err "gamma 的定义域错误";
        return 0;
    }
    if 1 - $x > 171.6 {
        set_err "数值结果不是有限数";
        return 0;
    }
    local g1 = specfunc_lanczos_pos(1 - $x);
    local res = 3.1415926535897932 / (sp * g1);
    if not is_finite_num(res) {
        set_err "数值结果不是有限数";
        return 0;
    }
    return res;
}

func specfunc_eval_float(nm, x) {
    local k = "#" & $nm;
    if not is_finite_num($x) {
        set_err "数值结果不是有限数";
        return 0;
    }
    if k == "#sinh" {
        if abs($x) > 709 { set_err "数值结果不是有限数"; return 0; }
        if abs($x) < 0.00001 { return $x + ($x * $x * $x) / 6; }
        return 0.5 * (antiln($x) - antiln(0 - $x));
    }
    if k == "#cosh" {
        if abs($x) > 709 { set_err "数值结果不是有限数"; return 0; }
        return 0.5 * (antiln($x) + antiln(0 - $x));
    }
    if k == "#tanh" {
        if $x >= 22 { return 1; }
        if $x <= -22 { return -1; }
        local e2 = antiln(2 * $x);
        return (e2 - 1) / (e2 + 1);
    }
    if k == "#asinh" {
        local ax = abs($x);
        local v = 0;
        if ax > 100000000 { v = ln(2 * ax); }
        elif ax < 0.00001 { return $x - ($x * $x * $x) / 6; }
        else { v = ln(ax + sqrt(ax * ax + 1)); }
        if $x < 0 { return 0 - v; }
        return v;
    }
    if k == "#acosh" {
        if $x < 1 {
            set_err "acosh 的定义域错误";
            return 0;
        }
        if $x > 100000000 { return ln(2 * $x); }
        return ln($x + sqrt(($x - 1) * ($x + 1)));
    }
    if k == "#atanh" {
        if abs($x) >= 1 {
            set_err "atanh 的定义域错误";
            return 0;
        }
        return 0.5 * ln((1 + $x) / (1 - $x));
    }
    if k == "#gamma" {
        return specfunc_gamma_float($x);
    }
    if k == "#factorial" {
        if $x < 0 or $x != floor($x) {
            set_err "阶乘参数必须是非负整数";
            return 0;
        }
        return specfunc_gamma_float($x + 1);
    }
    if k == "#floor" { return floor($x); }
    if k == "#ceil" { return 0 - floor(0 - $x); }
    set_err "未知函数 " & $nm;
    return 0;
}

func specfunc_bf_from_log10(lg, sign_mul) {
    if not is_finite_num($lg) {
        set_err "数值结果不是有限数";
        return 0;
    }
    local ex = floor($lg);
    local frac = $lg - ex;
    local mm = $sign_mul * antiln(frac * 2.3025850929940457);
    if abs(mm) >= 10 { mm = mm / 10; ex++; }
    elif abs(mm) < 1 and mm != 0 { mm = mm * 10; ex--; }
    ap_bf_from_parts mm, ex;
    return ap_bf_from_parts;
}

func specfunc_stirling_log10(z) {
    local inv = 1 / $z;
    local inv2 = inv * inv;
    local corr = inv * (1 / 12 - inv2 * (1 / 360 - inv2 * (1 / 1260 - inv2 / 1680)));
    local lnv = 0.91893853320467274 + ($z - 0.5) * ln($z) - $z + corr;
    return lnv * 0.43429448190325183;
}

# BigFloat evaluator for K.Unknown special functions (called from sl_ap_bf_eval).
func specfunc_bf_eval(nm, bf_a) {
    if $bf_a == 0 { return 0; }
    bf_parts $bf_a, 1;
    local m = bf_m1;
    local ex = bf_e1;
    if not is_finite_num(m) or not is_finite_num(ex) {
        set_err "数值结果不是有限数";
        return 0;
    }
    if m != 0 {
        until abs(m) < 10 { m = m / 10; ex++; }
        until abs(m) >= 1 { m = m * 10; ex--; }
    }
    local k = "#" & $nm;
    if k == "#tanh" {
        if ex >= 2 {
            if m > 0 { mk_bigfloat "1e0"; } else { mk_bigfloat "-1e0"; }
            return mk_bigfloat;
        }
        if ex < -20 { return $bf_a; }
    }
    if k == "#sinh" or k == "#cosh" {
        if ex > 300 {
            set_err "指数过大";
            return 0;
        }
        if ex >= 2 {
            local xv = m * antiln(ex * 2.3025850929940457);
            local lg = abs(xv) * 0.43429448190325183 - 0.3010299956639812;
            local sg = 1;
            if k == "#sinh" and m < 0 { sg = -1; }
            return specfunc_bf_from_log10(lg, sg);
        }
    }
    if k == "#gamma" or k == "#factorial" {
        if ex > 12 {
            set_err "指数过大";
            return 0;
        }
        local zv = 0;
        if m != 0 and ex >= -300 {
            zv = m * antiln(ex * 2.3025850929940457);
        }
        if k == "#factorial" {
            if zv < 0 or zv != floor(zv) {
                set_err "阶乘参数必须是非负整数";
                return 0;
            }
            zv = zv + 1;
        }
        if zv > 150 {
            return specfunc_bf_from_log10(specfunc_stirling_log10(zv), 1);
        }
        if zv < -150 {
            if zv == floor(zv) {
                set_err "gamma 的定义域错误";
                return 0;
            }
            local zm = zv - 2 * floor(zv / 2);
            local sp = sin(180 * zm);
            if abs(sp) <= 1e-15 {
                set_err "gamma 的定义域错误";
                return 0;
            }
            local lg_den = specfunc_stirling_log10(1 - zv) + log(abs(sp));
            local lg_res = 0.49714987269413385 - lg_den;
            local sg2 = 1;
            if sp < 0 { sg2 = -1; }
            return specfunc_bf_from_log10(lg_res, sg2);
        }
    }
    if ex > 308 {
        if k == "#asinh" or k == "#acosh" {
            if k == "#acosh" and m < 0 {
                set_err "acosh 的定义域错误";
                return 0;
            }
            local lnv = ln(2 * abs(m)) + ex * 2.3025850929940457;
            if k == "#asinh" and m < 0 { lnv = 0 - lnv; }
            ap_bf_from_parts lnv, 0;
            return ap_bf_from_parts;
        }
        if k == "#atanh" {
            set_err "atanh 的定义域错误";
            return 0;
        }
        set_err "数值结果不是有限数";
        return 0;
    }
    local dv = 0;
    if m != 0 and ex >= -320 {
        dv = (fmt_dec(m) & "e" & int_str(ex)) + 0;
    }
    local fv = specfunc_eval_float($nm, dv);
    if err != "" { return 0; }
    ap_bf_from_parts fv, 0;
    return ap_bf_from_parts;
}

# ---- Stackable Matrix Buffer Primitives (la_op for lang/linalg.sl) -------

list la_buf;
list la_f_base;
list la_f_rows;
list la_f_cols;
var la_depth = 0;
list la_vec_buf;

func specfunc_try_hyp_exp_simp(root) {
    if $root == 0 or nd_kind[$root] != K.Add { return 0; }
    return vm_laplace(5, $root, 0, 0);
}

func specfunc_try_hyp_exp_any(root) {
    if $root == 0 or nd_kind[$root] != K.Add { return 0; }
    return vm_laplace(5, $root, 1, 0);
}

func sp_rsimp(x) {
    rules_simplify $x;
    if err == "" and rules_simplify != 0 { return rules_simplify; }
    err = "";
    return $x;
}

func sp_expsimp(x) {
    expand_expr $x;
    if err == "" and expand_expr != 0 { return sp_rsimp(expand_expr); }
    err = "";
    return $x;
}

func la_simp(x) {
    if $x == 0 { return 0; }
    local k = nd_kind[$x];
    if k == K.Num or k == K.Big { return $x; }
    local se = err;
    err = "";
    local cur = sp_rsimp($x);
    if nd_kind[cur] == K.Num or nd_kind[cur] == K.Big { err = se; return cur; }
    if cx_needs(cur) {
        local cx = cx_normalize(cur);
        if err == "" and cx != 0 { cur = cx; } else { err = ""; }
    }
    combine_fractions cur;
    if err == "" and combine_fractions != 0 { cur = combine_fractions; } else { err = ""; }
    ng_try_cancel_fraction cur;
    if err == "" and ng_try_cancel_fraction != 0 { cur = sp_rsimp(ng_try_cancel_fraction); } else { err = ""; }
    poly_expandable cur;
    if poly_expandable { cur = sp_expsimp(cur); }
    rationalize_expr cur;
    if err == "" and rationalize_expr != 0 { cur = sp_rsimp(rationalize_expr); } else { err = ""; }
    if cx_needs(cur) {
        local cx2 = cx_normalize(cur);
        if err == "" and cx2 != 0 { cur = cx2; } else { err = ""; }
    }
    err = se;
    return cur;
}

proc la_set_mat_err code {
    if $code == 1 { set_err "trace 需要方阵"; }
    elif $code == 2 { set_err "inv 需要方阵"; }
    elif $code == 3 { set_err "charpoly 需要方阵"; }
    elif $code == 4 { set_err "eigenvals 需要方阵"; }
    elif $code == 5 { set_err "eigenvects 需要方阵"; }
    else { set_err "矩阵参数无效"; }
}

func la_push_matrix(mat, err_code, aug_ident) {
    if not is_matrix($mat) {
        la_set_mat_err $err_code;
        return 0;
    }
    local r = nd_den[$mat];
    local c = nd_den[ct_elems[nd_num[$mat]]];
    if $err_code >= 1 and r != c {
        la_set_mat_err $err_code;
        return 0;
    }
    local total_c = c;
    if $aug_ident == 1 { total_c = 2 * r; }
    la_depth++;
    local base = length(la_buf) + 1;
    if la_depth > length(la_f_base) {
        add base to la_f_base;
        add r to la_f_rows;
        add total_c to la_f_cols;
    } else {
        la_f_base[la_depth] = base;
        la_f_rows[la_depth] = r;
        la_f_cols[la_depth] = total_c;
    }
    mk_num 0, 1;
    local z0 = mk_num;
    mk_num 1, 1;
    local o1 = mk_num;
    local i = 1;
    until i > r {
        local row = ct_elems[nd_num[$mat] + i - 1];
        local j = 1;
        until j > c {
            add la_simp(ct_elems[nd_num[row] + j - 1]) to la_buf;
            j++;
        }
        if $aug_ident == 1 {
            j = 1;
            until j > r {
                if i == j { add o1 to la_buf; } else { add z0 to la_buf; }
                j++;
            }
        }
        i++;
    }
    return r;
}

proc la_pop_matrix {
    if la_depth > 0 {
        local base = la_f_base[la_depth];
        until length(la_buf) < base {
            delete la_buf[length(la_buf)];
        }
        la_depth--;
    }
}

func la_eig_lt(a, b) {
    if $a == $b or nd_sig[$a] == nd_sig[$b] { return 0; }
    local se = err;
    err = "";
    cx_pair $a;
    local aok = (err == "" and cx_pok);
    local ar = cx_pr;
    local ai = cx_pi;
    err = "";
    cx_pair $b;
    local bok = (err == "" and cx_pok);
    local br = cx_pr;
    local bi = cx_pi;
    err = "";
    if aok and bok {
        env_clear; eval_expr ar; local arv = eval_expr; local ae1 = err; err = "";
        env_clear; eval_expr br; local brv = eval_expr; local be1 = err; err = "";
        if ae1 == "" and be1 == "" and is_finite_num(arv) and is_finite_num(brv) {
            if abs(arv - brv) > 1e-11 {
                err = se;
                if arv < brv { return 1; }
                return 0;
            }
            env_clear; eval_expr ai; local aiv = eval_expr; local ae2 = err; err = "";
            env_clear; eval_expr bi; local biv = eval_expr; local be2 = err; err = "";
            if ae2 == "" and be2 == "" and is_finite_num(aiv) and is_finite_num(biv) {
                if abs(aiv - biv) > 1e-11 {
                    err = se;
                    if aiv < biv { return 1; }
                    return 0;
                }
            }
        }
    }
    err = se;
    if nd_sig[$a] < nd_sig[$b] { return 1; }
    return 0;
}

func la_op(op, a, b, c) {
    local res = 0;
    if $op == 1 {
        res = la_push_matrix($a, $b, $c);
    } elif $op == 2 {
        la_pop_matrix;
        res = 1;
    } elif $op == 3 {
        if $a == 0 { res = la_f_rows[la_depth]; }
        else { res = la_f_cols[la_depth]; }
    } elif $op == 4 {
        local cols = la_f_cols[la_depth];
        res = la_buf[la_f_base[la_depth] + ($a - 1) * cols + $b - 1];
    } elif $op == 5 {
        local cols = la_f_cols[la_depth];
        la_buf[la_f_base[la_depth] + ($a - 1) * cols + $b - 1] = $c;
        res = $c;
    } elif $op == 7 {
        if is_zero_strong($a) { res = 1; }
    } elif $op == 8 {
        res = la_simp($a);
    } elif $op == 9 {
        local r = la_f_rows[la_depth];
        local cols = la_f_cols[la_depth];
        local base = la_f_base[la_depth];
        ctb_begin K.Vec;
        local i = 1;
        until i > r {
            ctb_begin K.Vec;
            local j = $a;
            until j > $b { ctb_add la_buf[base + (i - 1) * cols + j - 1]; j++; }
            ctb_end;
            ctb_add ctb_out;
            i++;
        }
        ctb_end;
        res = ctb_out;
    } elif $op == 11 {
        # Push an empty $a x $b zero matrix frame onto la_buf
        la_depth++;
        local base = length(la_buf) + 1;
        local total = $a * $b;
        if la_depth > length(la_f_base) {
            add base to la_f_base;
            add $a to la_f_rows;
            add $b to la_f_cols;
        } else {
            la_f_base[la_depth] = base;
            la_f_rows[la_depth] = $a;
            la_f_cols[la_depth] = $b;
        }
        mk_num 0, 1;
        local z0 = mk_num;
        local i = 1;
        until i > total {
            add z0 to la_buf;
            i++;
        }
        res = $a;
    } elif $op == 12 {
        delete la_vec_buf;
        mk_num 0, 1;
        local z = mk_num;
        local i = 1;
        until i > $a {
            add z to la_vec_buf;
            i++;
        }
        res = 1;
    } elif $op == 13 {
        la_vec_buf[$a] = $b;
        res = $b;
    } elif $op == 14 {
        ctb_begin K.Vec;
        local i = 1;
        until i > $a {
            ctb_add la_vec_buf[i];
            i++;
        }
        ctb_end;
        res = ctb_out;
    } elif $op == 15 {
        if $a == 1 { ctb_begin K.List; res = 1; }
        elif $a == 2 { ctb_add $b; res = 1; }
        elif $a == 3 { ctb_end; res = ctb_out; }
        elif $a == 4 { res = container_count($b); }
        elif $a == 5 { res = container_item($b, $c); }
    } elif $op == 16 {
        if $a == 1 { set_err "矩阵不可逆"; }
        res = 0;
    } elif $op == 17 {
        local d2 = la_depth - 1;
        local cols = la_f_cols[d2];
        la_buf[la_f_base[d2] + ($a - 1) * cols + $b - 1] = $c;
        res = $c;
    } elif $op == 18 {
        local off = 1;
        if $c >= 2 { off = $c; }
        local d2 = la_depth - off;
        local cols = la_f_cols[d2];
        res = la_buf[la_f_base[d2] + ($a - 1) * cols + $b - 1];
    } elif $op == 19 {
        if $c == 0 {
            mk_neg $b;
            mk_add $a, mk_neg;
            if is_zero_strong(mk_add) { res = 1; }
        } else {
            res = la_eig_lt($a, $b);
        }
    } elif $op == 20 {
        # Differentiate $a wrt var $b once ($c == 0) or test if $a($b = $c) is zero ($c != 0)
        if $c == 0 {
            diff_expr $a, $b;
            res = la_simp(diff_expr);
        } else {
            local se = err;
            err = "";
            subst_clear;
            subst_add $b, $c;
            subst_expr $a;
            local sv = subst_expr;
            if err == "" and sv != 0 {
                local cv = cx_normalize(la_simp(sv));
                if err == "" and cv != 0 { sv = cv; } else { err = ""; }
                if is_zero_strong(sv) { res = 1; }
            }
            err = se;
        }
    } elif $op == 21 {
        err = "";
        res = 1;
    } elif $op == 22 {
        local cur = sp_expsimp($a);
        local cr = cx_normalize(cur);
        if err == "" and cr != 0 { cur = cr; } else { err = ""; }
        res = cur;
    }
    return res;
}

# ---- Polynomial / Rational / Laplace Native Bridge (sp_op) ---------------

func sp_op(op, a, b, c) {
    local res = 0;
    if $op == 1 {
        local nm = "sinh";
        if $a == 2 { nm = "cosh"; }
        elif $a == 3 { nm = "tanh"; }
        elif $a == 4 { nm = "asinh"; }
        elif $a == 5 { nm = "acosh"; }
        elif $a == 6 { nm = "atanh"; }
        elif $a == 7 { nm = "factorial"; }
        elif $a == 8 { nm = "gamma"; }
        elif $a == 9 { nm = "floor"; }
        elif $a == 10 { nm = "ceil"; }
        specfunc_make nm, $b;
        res = specfunc_make;
    } elif $op == 2 {
        local cur = $a;
        local k = 1;
        until k > $c or err != "" {
            diff_expr cur, $b;
            if err == "" { cur = la_simp(diff_expr); }
            k++;
        }
        res = cur;
    } elif $op == 3 {
        subst_clear;
        subst_add $b, $c;
        subst_expr $a;
        if err == "" { res = la_simp(subst_expr); }
    } elif $op == 4 {
        res = vm_laplace(3, $a, $b, $c);
    } elif $op == 5 {
        res = vm_laplace(4, $a, $b, $c);
    } elif $op == 6 {
        local se = err;
        err = "";
        poly_reset;
        local fr = factor_run($a, $b, 1);
        if err != "" or fr == 0 { fr = $a; }
        err = se;
        res = fr;
    } elif $op == 7 {
        mk_func K.Sqrt, la_simp($a);
        local sr = la_simp(mk_func);
        if sr != 0 and nd_kind[sr] == K.Abs { sr = nd_a[sr]; }
        elif sr != 0 and nd_kind[sr] == K.Mul {
            if nd_kind[nd_a[sr]] == K.Abs { mk_mul nd_a[nd_a[sr]], nd_b[sr]; sr = mk_mul; }
            elif nd_kind[nd_b[sr]] == K.Abs { mk_mul nd_a[sr], nd_a[nd_b[sr]]; sr = mk_mul; }
        }
        res = sr;
    } elif $op == 8 {
        if $a == 1 { set_err "laplace 暂不支持该表达式"; }
        elif $a == 2 { set_err "ilaplace 需要真分式"; }
        elif $a == 3 { set_err "ilaplace 暂不支持该表达式"; }
    } elif $op == 9 {
        if is_const_node_in($a, $b) { res = 1; }
    } elif $op == 10 {
        local se = err;
        err = "";
        res = sp_expsimp($a);
        err = se;
    } elif $op == 11 {
        res = la_simp($a);
    } elif $op == 12 {
        if is_zero_strong($a) { res = 1; }
    } elif $op == 13 {
        if $c == 1 { specfunc_raw "floor", $b; res = specfunc_raw; }
        elif $c == 2 { specfunc_raw "ceil", $b; res = specfunc_raw; }
        elif nd_kind[$a] == K.Unknown { mk_genfunc nd_txt[$a], $b; res = mk_genfunc; }
        else { mk_func nd_kind[$a], $b; res = mk_func; }
    } elif $op == 14 {
        local se = err;
        err = "";
        if $b <= 1 {
            local cur = $a;
            combine_fractions cur;
            if err == "" and combine_fractions != 0 { cur = combine_fractions; } else { err = ""; }
            if $b == 0 { res = sp_rsimp(cur); }
            else {
                cur = sp_expsimp(cur);
                combine_powers cur;
                if err == "" and combine_powers != 0 { cur = combine_powers; } else { err = ""; }
                res = sp_rsimp(cur);
            }
        } elif $b == 2 {
            if nd_kind[$a] == K.Unknown {
                local nm = "#" & nd_txt[$a];
                if nm == "#sinh" { res = 1; }
                elif nm == "#cosh" { res = 2; }
                elif nm == "#tanh" { res = 3; }
                elif nm == "#factorial" { res = 7; }
            }
        } elif $b == 4 {
            res = as_int_parity($a);
        } elif $b == 5 {
            res = specfunc_floor_ceil_const($a, $c);
        } elif $b == 6 {
            local ak = nd_kind[$a];
            if ak == K.Num {
                if nd_den[$a] == 1 {
                    if nd_num[$a] % 2 == 0 { res = 2; } else { res = 3; }
                }
            } elif is_big($a) {
                local bt = bi_norm(nd_txt[$a]);
                if length(bt) > 0 {
                    local lc = bt[length(bt)];
                    if lc == "0" or lc == "2" or lc == "4" or lc == "6" or lc == "8" { res = 2; } else { res = 3; }
                }
            } elif ak == K.Var {
                local idx = as_find_var(nd_txt[$a]);
                if idx > 0 and as_dom[idx] >= 1 { res = as_dom[idx]; }
            } elif ak == K.Unknown {
                local fnm = "#" & nd_txt[$a];
                if fnm == "#floor" or fnm == "#ceil" or fnm == "#factorial" { res = 1; }
            }
        } elif $b == 7 {
            if is_big($a) or as_find_var(nd_txt[$a]) > 0 { res = 1; }
        } elif $b == 8 {
            if is_big($a) { res = 1; }
        } elif $b == 9 {
            if cx_is_const_real($a) and cx_is_const_real($c) {
                local sg = cx_real_sign($a);
                if sg == 1 { res = 1; } elif sg == -1 { res = 2; }
            }
        }
        err = se;
    } elif $op == 15 {
        local se = err;
        err = "";
        if $a == 1 {
            limit_inf_expr $b, $c;
            local r = limit_inf_expr;
            if err != "" { err = ""; r = 0; }
            if r == 0 {
                vm_gruntz $b, $c;
                r = vm_gruntz;
                err = "";
            }
            if r == 0 or nd_kind[r] == K.Inf {
                local sr = series_inf_limit($b, $c);
                if err == "" and sinf_ok and sr != 0 { r = sr; }
                err = "";
            }
            res = r;
        } elif $a == 2 {
            local tr = $b;
            expand_expr tr;
            if err == "" and expand_expr != 0 { tr = expand_expr; } else { err = ""; }
            tt_apply tr, 1;
            if err == "" and tt_apply != 0 { tr = tt_apply; } else { err = ""; }
            trig_simplify tr;
            if err == "" and trig_simplify != 0 { tr = trig_simplify; } else { err = ""; }
            expand_expr tr;
            if err == "" and expand_expr != 0 { tr = expand_expr; } else { err = ""; }
            combine_fractions tr;
            if err == "" and combine_fractions != 0 { tr = combine_fractions; } else { err = ""; }
            res = sp_rsimp(tr);
        } elif $a == 3 {
            if is_container($b) { res = 1; }
        } elif $a == 4 {
            if cx_is_const_real($b) and not cx_has_i($b) { res = 1; }
        } elif $a == 5 {
            mk_undef;
            res = mk_undef;
        } elif $a == 6 {
            if $b == 1 { res = as_add_bound("__dflim", 1, "1"); }
            else { as_forget_var "__dflim"; res = 1; }
        } elif $a == 7 {
            sx_alpha = $b;
            sx_beta = $c;
            res = 1;
        } elif $a == 8 {
            if $b == 0 {
                if $c > length(dc_visited) {
                    until length(dc_visited) >= $c { add 0 to dc_visited; }
                }
                if dc_visited[$c] != 0 { res = 1; }
                else { dc_visited[$c] = 1; res = 0; }
            } elif $b == 1 { df_has_dep_sing = true; add $c to df_dens; res = 1; }
            elif $b == 2 { df_has_dep_sing = true; add $c to df_logs; res = 1; }
            elif $b == 3 {
                df_has_dep_sing = true;
                add $c to df_tans;
                add $c to df_cos_dens;
                mk_func K.Cos, $c;
                add mk_func to df_dens;
                res = 1;
            } elif $b == 4 { add $c to df_cos_dens; res = 1; }
            elif $b == 5 { add $c to df_sin_dens; res = 1; }
            elif $b == 6 { add $c to df_trig_dens; res = 1; }
        } elif $a == 9 {
            if $b == 0 { delete sx_pvars; res = 0; }
            elif $b == 1 {
                local nm = nd_txt[$c];
                if nm != "i" and nm != "pi" and nm != "e" {
                    local dup = false;
                    local j = 1;
                    until j > length(sx_pvars) or dup {
                        if sx_pvars[j] == nm { dup = true; }
                        j++;
                    }
                    if not dup { add nm to sx_pvars; }
                }
                res = length(sx_pvars);
            } else {
                res = length(sx_pvars);
            }
        } elif $a == 10 {
            diff_expr $b, $c;
            if err == "" {
                rules_simplify diff_expr;
                if err == "" { res = rules_simplify; }
            }
            err = "";
        }
        err = se;
    }
    return res;
}
