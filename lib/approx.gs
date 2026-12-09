# Approximate function: evaluate its argument numerically and replace the
# Approx node with a Float node.

list ap_val;
list ap_stk_node;
list ap_stk_state;
var ap_sp = 0;

var ap_sci_m = 0;
var ap_sci_e = 0;

proc ap_str_sci s {
    local t = bi_norm($s);
    if t == "0" {
        ap_sci_m = 0;
        ap_sci_e = 0;
        return 0;
    }
    local neg = false;
    local p = 1;
    if length(t) > 0 and t[1] == "-" { neg = true; p = 2; }
    local nd = length(t) - p + 1;
    local take = nd;
    if take > 16 { take = 16; }
    local d = substr(t, p, p + take - 1);
    local mt = "";
    if length(d) == 1 {
        mt = d;
    } else {
        mt = substr(d, 1, 1) & "." & substr(d, 2, length(d));
    }
    local mv = mt + 0;
    if neg { mv = 0 - mv; }
    ap_sci_m = mv;
    ap_sci_e = nd - 1;
}

proc ap_bf_from_parts m, ex {
    local mm = $m;
    local ee = $ex;
    if not is_finite_num(mm) or not is_finite_num(ee) {
        set_err "数值不是有限数";
        ap_bf_from_parts = 0;
        return 0;
    }
    if mm == 0 {
        mk_bigfloat "0";
        ap_bf_from_parts = mk_bigfloat;
        return 0;
    }
    until abs(mm) < 10 { mm = mm / 10; ee++; }
    until abs(mm) >= 1 { mm = mm * 10; ee--; }
    mk_bigfloat (fmt_dec(mm) & "e" & big_exp_str(ee));
    ap_bf_from_parts = mk_bigfloat;
}

proc ap_bf_from_log10 lg {
    if not is_finite_num($lg) {
        set_err "指数过大";
        ap_bf_from_log10 = 0;
        return 0;
    }
    local ex = floor($lg);
    local frac = $lg - ex;
    local mm = antiln(frac * 2.302585092994046);
    if not is_finite_num(mm) or not is_finite_num(ex) {
        set_err "数值结果不是有限数";
        ap_bf_from_log10 = 0;
        return 0;
    }
    if mm >= 10 { mm = mm / 10; ex++; }
    if mm < 1 { mm = mm * 10; ex--; }
    mk_bigfloat (fmt_dec(mm) & "e" & big_exp_str(ex));
    ap_bf_from_log10 = mk_bigfloat;
}

proc ap_bf_from_scaled_log10 prod_s, neg_flag, scale {
    local p = bi_norm($prod_s);
    if p[1] == "-" { p = substr(p, 2, length(p)); }
    until length(p) > $scale {
        p = "0" & p;
    }
    local split = length(p) - $scale;
    local int_part = bi_norm(substr(p, 1, split));
    local frac_str = substr(p, split + 1, length(p));
    local take = length(frac_str);
    if take > 18 { take = 18; }
    local frac = ("0." & substr(frac_str, 1, take)) + 0;
    local all_zero = true;
    local zi = 1;
    until zi > length(frac_str) or not all_zero {
        if frac_str[zi] != "0" { all_zero = false; }
        zi++;
    }
    local ex_str = int_part;
    if $neg_flag {
        if all_zero {
            if int_part == "0" { ex_str = "0"; } else { ex_str = "-" & int_part; }
            frac = 0;
        } else {
            bi_add_str int_part, "1";
            ex_str = "-" & bi_add_str;
            frac = 1 - frac;
        }
    }
    local mm = antiln(frac * 2.302585092994046);
    if not is_finite_num(mm) {
        set_err "数值结果不是有限数";
        ap_bf_from_scaled_log10 = 0;
        return 0;
    }
    if mm >= 10 {
        mm = mm / 10;
        bi_add_str ex_str, "1";
        ex_str = bi_norm(bi_add_str);
    } elif mm < 1 {
        mm = mm * 10;
        bi_sub_str ex_str, "1";
        ex_str = bi_norm(bi_sub_str);
    }
    local ex_abs = ex_str;
    if length(ex_abs) > 0 and ex_abs[1] == "-" { ex_abs = substr(ex_abs, 2, length(ex_abs)); }
    if length(ex_abs) <= 15 {
        mk_bigfloat (fmt_dec(mm) & "e" & ex_str);
        ap_bf_from_scaled_log10 = mk_bigfloat;
    } else {
        local txt = fmt_dec(mm) & "e" & ex_str;
        local id = new_node(K.BigFloat, 0, 0, mm, ex_str + 0, txt);
        if id != 0 {
            nd_sig[id] = "BF" & txt;
            nd_deg[id] = 0;
        }
        ap_bf_from_scaled_log10 = id;
    }
}

proc ap_log10_65 n_str, d_str {
    local nn = bi_norm($n_str);
    local dd = bi_norm($d_str);
    if dd == "1" {
        if nn == "1" { ap_log10_65 = "0"; return 0; }
        if nn == "2" { ap_log10_65 = "30102999566398119521373889472449302676818988146210854131042746113"; return 0; }
        if nn == "10" { ap_log10_65 = "1" & fmt_zeros(65); return 0; }
    }
    local one65 = "1" & fmt_zeros(65);
    local two65 = "2" & fmt_zeros(65);
    local ten65 = "10" & fmt_zeros(65);
    local ln2_65 = "69314718055994530941723212145817656807550013436025525412068000949";
    local ln10_65 = "230258509299404568401799145468436420760110148862877297603332790097";
    local k10 = length(nn) - length(dd);
    local na = nn;
    local da = dd;
    if k10 > 0 { da = da & fmt_zeros(k10); }
    elif k10 < 0 { na = na & fmt_zeros(0 - k10); }
    local scaled_n = na & fmt_zeros(65);
    bi_div_str scaled_n, da;
    local x = bi_div_str;
    until bi_cmp_str(x, one65) >= 0 {
        x = x & "0";
        k10--;
    }
    until bi_cmp_str(x, ten65) < 0 {
        bi_div_str x, "10";
        x = bi_div_str;
        k10++;
    }
    local k2 = 0;
    until bi_cmp_str(x, two65) < 0 {
        bi_div_str x, "2";
        x = bi_div_str;
        k2++;
    }
    local r = 1;
    until r > 4 {
        local rad = x & fmt_zeros(65);
        local take = 15;
        local rem_len = length(rad) - 15;
        if rem_len % 2 == 1 { take = 16; rem_len--; }
        local top = substr(rad, 1, take) + 0;
        local sd = floor(sqrt(top)) & fmt_zeros(rem_len / 2);
        local it = 1;
        until it > 3 {
            bi_div_str rad, sd;
            bi_add_str sd, bi_div_str;
            bi_div_str bi_add_str, "2";
            sd = bi_div_str;
            it++;
        }
        x = sd;
        r++;
    }
    bi_sub_str x, one65;
    local num_u = bi_sub_str;
    bi_add_str x, one65;
    local den_u = bi_add_str;
    local num_u_s = num_u & fmt_zeros(65);
    bi_div_str num_u_s, den_u;
    local u = bi_div_str;
    bi_mul_str u, u;
    local u_sq = bi_mul_str;
    local u2 = "0";
    if length(u_sq) > 65 { u2 = substr(u_sq, 1, length(u_sq) - 65); }
    local sum = u;
    local term = u;
    local k = 3;
    until k > 39 {
        bi_mul_str term, u2;
        local tp = bi_mul_str;
        if length(tp) <= 65 { term = "0"; } else { term = substr(tp, 1, length(tp) - 65); }
        if term == "0" {
            k = 41;
        } else {
            bi_div_str term, int_str(k);
            local addt = bi_div_str;
            if addt == "0" { k = 41; }
            else {
                bi_add_str sum, addt;
                sum = bi_add_str;
                k += 2;
            }
        }
    }
    bi_mul_str sum, "32";
    local ln_val = bi_mul_str;
    if k2 != 0 {
        bi_mul_str ln2_65, int_str(k2);
        bi_add_str ln_val, bi_mul_str;
        ln_val = bi_add_str;
    }
    if k10 != 0 {
        bi_mul_str ln10_65, int_str(k10);
        bi_add_str ln_val, bi_mul_str;
        ln_val = bi_add_str;
    }
    local neg_ln = false;
    if length(ln_val) > 0 and ln_val[1] == "-" {
        neg_ln = true;
        ln_val = substr(ln_val, 2, length(ln_val));
    }
    local ln_s = ln_val & fmt_zeros(65);
    bi_div_str ln_s, ln10_65;
    local res = bi_div_str;
    if neg_ln and res != "0" { res = "-" & res; }
    ap_log10_65 = res;
}

proc ap_float_to_frac v {
    local s = fmt_dec($v);
    local ep = find_char(s, "e");
    local mant = s;
    local ex = 0;
    if ep > 0 {
        mant = substr(s, 1, ep - 1);
        ex = substr(s, ep + 1, length(s)) + 0;
    }
    local digits = "";
    local frac_cnt = 0;
    local dot = false;
    local i = 1;
    until i > length(mant) {
        if mant[i] == "." { dot = true; }
        else {
            digits &= mant[i];
            if dot { frac_cnt++; }
        }
        i++;
    }
    local shift = ex - frac_cnt;
    if shift >= 0 {
        ap_fn_str = bi_norm(digits & fmt_zeros(shift));
        ap_fd_str = "1";
    } else {
        ap_fn_str = bi_norm(digits);
        ap_fd_str = "1" & fmt_zeros(0 - shift);
    }
}

var ap_fn_str = "1";
var ap_fd_str = "1";

proc ap_big_pow_exact_base base_node, e_num_str, e_den_str {
    ap_big_pow_exact_base = 0;
    local en = bi_norm($e_num_str);
    local ed = bi_norm($e_den_str);
    local neg = false;
    if length(en) > 0 and en[1] == "-" { neg = true; en = substr(en, 2, length(en)); }
    if ed == "1" and length(en) > 45 {
        if not (nd_kind[$base_node] == K.Num and nd_num[$base_node] == 10 and nd_den[$base_node] == 1) {
            set_err "指数过大";
            return 0;
        }
    }
    local log10_s = "0";
    local bk = nd_kind[$base_node];
    if bk == K.E {
        log10_s = "43429448190325182765112891891660508229439700580366656611445378317";
    } elif bk == K.Pi {
        log10_s = "49714987269413385435126828829089887365167832438044244613405349992";
    } elif bk == K.Num {
        if nd_num[$base_node] == 10 and nd_den[$base_node] == 1 and ed == "1" {
            local ex_s = en;
            if neg and ex_s != "0" { ex_s = "-" & ex_s; }
            local txt = "1e" & ex_s;
            local ex_abs = en;
            if length(ex_abs) <= 15 {
                mk_bigfloat txt;
                ap_big_pow_exact_base = mk_bigfloat;
            } else {
                local id = new_node(K.BigFloat, 0, 0, 1, ex_s + 0, txt);
                if id != 0 { nd_sig[id] = "BF" & txt; nd_deg[id] = 0; }
                ap_big_pow_exact_base = id;
            }
            return 0;
        }
        ap_log10_65 int_str(nd_num[$base_node]), int_str(nd_den[$base_node]);
        log10_s = ap_log10_65;
    } elif bk == K.Float {
        ap_float_to_frac nd_num[$base_node];
        ap_log10_65 ap_fn_str, ap_fd_str;
        log10_s = ap_log10_65;
    } else {
        return 0;
    }
    local lneg = false;
    if length(log10_s) > 0 and log10_s[1] == "-" {
        lneg = true;
        log10_s = substr(log10_s, 2, length(log10_s));
    }
    if lneg { neg = not neg; }
    bi_mul_str log10_s, en;
    local prod = bi_mul_str;
    if ed != "1" {
        bi_div_str prod, ed;
        prod = bi_div_str;
    }
    ap_bf_from_scaled_log10 prod, neg, 65;
    ap_big_pow_exact_base = ap_bf_from_scaled_log10;
}

proc ap_big_pow node {
    ap_big_pow = 0;
    local k = nd_kind[$node];
    if k == K.PowE or k == K.Exp {
        local b = 0;
        local e = 0;
        if k == K.Exp {
            e = nd_a[$node];
        } else {
            b = nd_a[$node];
            e = nd_b[$node];
        }
        local base_ok = (k == K.Exp) or nd_kind[b] == K.Num or nd_kind[b] == K.Float or nd_kind[b] == K.E or nd_kind[b] == K.Pi;
        local exp_ok = nd_kind[e] == K.Num or nd_kind[e] == K.Float or is_big(e);
        if base_ok and exp_ok {
            local bv = 0;
            if k == K.Exp or nd_kind[b] == K.E { bv = 2.718281828459045; }
            elif nd_kind[b] == K.Pi { bv = 3.141592653589793; }
            elif nd_kind[b] == K.Num { bv = nd_num[b] / nd_den[b]; }
            else { bv = nd_num[b]; }
            if is_finite_num(bv) and bv > 0 {
                local ev = 0;
                if nd_kind[e] == K.Num { ev = nd_num[e] / nd_den[e]; }
                elif nd_kind[e] == K.Float { ev = nd_num[e]; }
                else { ev = nd_txt[e] + 0; }
                if not is_finite_num(ev) {
                    set_err "指数过大";
                    return 0;
                }
                if abs(ev) > 1000000000 {
                    local en_s = "";
                    local ed_s = "1";
                    if is_big(e) {
                        en_s = bi_norm(nd_txt[e]);
                    } elif nd_kind[e] == K.Num {
                        en_s = int_str(nd_num[e]);
                        ed_s = int_str(nd_den[e]);
                    } else {
                        ap_float_to_frac ev;
                        en_s = ap_fn_str;
                        ed_s = ap_fd_str;
                    }
                    if k == K.Exp {
                        local dummy_e = new_node(K.E, 0, 0, 0, 1, "");
                        ap_big_pow_exact_base dummy_e, en_s, ed_s;
                    } else {
                        ap_big_pow_exact_base b, en_s, ed_s;
                    }
                    ap_big_pow = ap_big_pow_exact_base;
                } else {
                    ap_big_log bv, ev;
                    ap_big_pow = ap_big_log;
                }
            }
        }
    } elif k == K.Pow {
        local b = nd_a[$node];
        local bv = 0;
        if nd_kind[b] == K.E {
            bv = 2.718281828459045;
        } elif nd_kind[b] == K.Pi {
            bv = 3.141592653589793;
        } elif nd_kind[b] == K.Num {
            bv = nd_num[b] / nd_den[b];
        } elif nd_kind[b] == K.Float {
            bv = nd_num[b];
        } else {
            bv = 0;
        }
        if is_finite_num(bv) and bv > 0 {
            local ev = nd_num[$node];
            if abs(ev) > 1000000000 {
                ap_big_pow_exact_base b, int_str(ev), "1";
                ap_big_pow = ap_big_pow_exact_base;
            } else {
                ap_big_log bv, ev;
                ap_big_pow = ap_big_log;
            }
        }
    }
}

proc ap_big_log bv, ev {
    ap_big_log = 0;
    if not is_finite_num($bv) or not is_finite_num($ev) or $bv <= 0 {
        set_err "指数过大";
        return 0;
    }
    local lg = log($bv) * $ev;
    if not is_finite_num(lg) {
        set_err "指数过大";
        return 0;
    }
    if abs(lg) > 300 {
        ap_bf_from_log10 lg;
        ap_big_log = ap_bf_from_log10;
    }
}

proc ap_big id {
    ap_str_sci nd_txt[$id];
    local neg = false;
    local p = 1;
    local t = nd_txt[$id];
    if length(t) > 0 and t[1] == "-" { neg = true; p = 2; }
    local nd = length(t) - p + 1;
    local take = nd;
    if take > 16 { take = 16; }
    local d = substr(t, p, p + take - 1);
    local mt = "";
    if length(d) == 1 {
        mt = d;
    } else {
        mt = substr(d, 1, 1) & "." & substr(d, 2, length(d));
    }
    if neg { mt = "-" & mt; }
    local ex = nd - 1;
    mk_bigfloat mt & "e" & int_str(ex);
    ap_big = mk_bigfloat;
}

proc ap_scalar x {
    ap_scalar = 0;
    if nd_kind[$x] == K.BigFloat {
        ap_scalar = $x;
    } elif is_big($x) {
        ap_big $x;
        ap_scalar = ap_big;
    } else {
        ap_big_pow $x;
        if err != "" {
            ap_scalar = 0;
        } elif ap_big_pow != 0 {
            ap_scalar = ap_big_pow;
        } else {
            eval_expr $x;
            if err == "" {
                local fl = new_float(eval_expr);
                ap_scalar = fl;
            } elif err == "数值结果不是有限数" {
                err = "";
                ap_bf_eval $x;
                if err == "" and ap_bf_eval != 0 {
                    ap_scalar = ap_bf_eval;
                } else {
                    set_err "数值不是有限数";
                    ap_scalar = 0;
                }
            }
        }
    }
}

proc ap_map_container c {
    ctb_begin nd_kind[$c];
    until ctb_idx[ctb_depth] > nd_den[$c] or err != "" {
        local x = ct_elems[nd_num[$c] + ctb_idx[ctb_depth] - 1];
        if is_container(x) {
            ap_map_container x;
            ctb_add ap_map_container;
        } else {
            ap_scalar x;
            ctb_add ap_scalar;
        }
        ctb_idx[ctb_depth]++;
    }
    if err != "" { ctb_depth--; ap_map_container = 0; }
    else { ctb_end; ap_map_container = ctb_out; }
}

list bfe_val;
list bfe_sn;
list bfe_ss;
var bfe_sp = 0;

proc bfe_push n, st {
    bfe_sp++;
    if bfe_sp > length(bfe_sn) {
        add $n to bfe_sn;
        add $st to bfe_ss;
    } else {
        bfe_sn[bfe_sp] = $n;
        bfe_ss[bfe_sp] = $st;
    }
}

proc ap_bf_inv x {
    ap_bf_inv = 0;
    bf_parts $x, 1;
    if not is_finite_num(bf_m1) or not is_finite_num(bf_e1) {
        set_err "数值不是有限数";
        return 0;
    }
    if bf_m1 == 0 {
        set_err "除数为零";
        return 0;
    }
    local m = 1 / bf_m1;
    local e = 0 - bf_e1;
    ap_bf_from_parts m, e;
    ap_bf_inv = ap_bf_from_parts;
}

proc ap_bf_add a, b {
    bf_parts $a, 1;
    bf_parts $b, 2;
    if not is_finite_num(bf_m1) or not is_finite_num(bf_m2) or not is_finite_num(bf_e1) or not is_finite_num(bf_e2) {
        set_err "数值不是有限数";
        ap_bf_add = 0;
        return 0;
    }
    if bf_m1 == 0 { ap_bf_add = $b; return 0; }
    if bf_m2 == 0 { ap_bf_add = $a; return 0; }
    local nm1 = bf_m1;
    local ne1 = bf_e1;
    until abs(nm1) < 10 { nm1 = nm1 / 10; ne1++; }
    until abs(nm1) >= 1 { nm1 = nm1 * 10; ne1--; }
    local nm2 = bf_m2;
    local ne2 = bf_e2;
    until abs(nm2) < 10 { nm2 = nm2 / 10; ne2++; }
    until abs(nm2) >= 1 { nm2 = nm2 * 10; ne2--; }
    if ne1 - ne2 > 22 { ap_bf_add = $a; return 0; }
    if ne2 - ne1 > 22 { ap_bf_add = $b; return 0; }
    mk_bf_add $a, $b;
    ap_bf_add = mk_bf_add;
}

proc ap_bf_mul a, b {
    bf_parts $a, 1;
    bf_parts $b, 2;
    if not is_finite_num(bf_m1) or not is_finite_num(bf_m2) or not is_finite_num(bf_e1) or not is_finite_num(bf_e2) {
        set_err "数值不是有限数";
        ap_bf_mul = 0;
        return 0;
    }
    if bf_m1 == 0 or bf_m2 == 0 {
        mk_bigfloat "0";
        ap_bf_mul = mk_bigfloat;
        return 0;
    }
    local nm1 = bf_m1;
    local ne1 = bf_e1;
    until abs(nm1) < 10 { nm1 = nm1 / 10; ne1++; }
    until abs(nm1) >= 1 { nm1 = nm1 * 10; ne1--; }
    local nm2 = bf_m2;
    local ne2 = bf_e2;
    until abs(nm2) < 10 { nm2 = nm2 / 10; ne2++; }
    until abs(nm2) >= 1 { nm2 = nm2 * 10; ne2--; }
    local pm = nm1 * nm2;
    local pe = ne1 + ne2;
    ap_bf_from_parts pm, pe;
    ap_bf_mul = ap_bf_from_parts;
}

proc ap_bf_pow a, e {
    ap_bf_pow = 0;
    local exp = $e;
    if exp == 0 {
        mk_bigfloat "1e0";
        ap_bf_pow = mk_bigfloat;
        return 0;
    }
    bf_parts $a, 1;
    if not is_finite_num(bf_m1) or not is_finite_num(bf_e1) {
        set_err "数值不是有限数";
        return 0;
    }
    if bf_m1 == 0 {
        if exp < 0 {
            set_err "零的负次幂无定义";
        } else {
            mk_bigfloat "0";
            ap_bf_pow = mk_bigfloat;
        }
        return 0;
    }
    local abse = abs(exp);
    if abse > 100000 {
        local nm = bf_m1;
        local ne = bf_e1;
        until abs(nm) < 10 { nm = nm / 10; ne++; }
        until abs(nm) >= 1 { nm = nm * 10; ne--; }
        local neg_res = (nm < 0) and (abse % 2 == 1);
        local lg = (log(abs(nm)) + ne) * exp;
        ap_bf_from_log10 lg;
        local r = ap_bf_from_log10;
        if r != 0 and neg_res {
            bf_parts r, 1;
            ap_bf_from_parts (0 - bf_m1), bf_e1;
            r = ap_bf_from_parts;
        }
        ap_bf_pow = r;
        return 0;
    }
    mk_bigfloat "1e0";
    local res = mk_bigfloat;
    local base = $a;
    until abse <= 0 or err != "" {
        if abse % 2 == 1 {
            ap_bf_mul res, base;
            res = ap_bf_mul;
        }
        abse = floor(abse / 2);
        if abse > 0 and err == "" {
            ap_bf_mul base, base;
            base = ap_bf_mul;
        }
    }
    if err != "" or res == 0 {
        ap_bf_pow = 0;
        return 0;
    }
    if exp < 0 {
        ap_bf_inv res;
        ap_bf_pow = ap_bf_inv;
    } else {
        ap_bf_pow = res;
    }
}

proc ap_bf_to_double x {
    bf_parts $x, 1;
    if not is_finite_num(bf_m1) or not is_finite_num(bf_e1) {
        set_err "数值不是有限数";
        ap_bf_to_double = 0;
        return 0;
    }
    if bf_m1 == 0 {
        ap_bf_to_double = 0;
        return 0;
    }
    local m = bf_m1;
    local e = bf_e1;
    until abs(m) < 10 { m = m / 10; e++; }
    until abs(m) >= 1 { m = m * 10; e--; }
    if e > 308 {
        set_err "数值结果不是有限数";
        ap_bf_to_double = 0;
        return 0;
    }
    if e < -324 {
        ap_bf_to_double = 0;
        return 0;
    }
    if e == 0 {
        ap_bf_to_double = m;
        return 0;
    }
    local v = (m & "e" & int_str(e)) + 0;
    if not is_finite_num(v) {
        set_err "数值结果不是有限数";
        ap_bf_to_double = 0;
    } else {
        ap_bf_to_double = v;
    }
}

proc ap_bf_eval root {
    ap_bf_eval = 0;
    if $root == 0 or err != "" { return 0; }
    delete bfe_val;
    local i = 1;
    until i > node_count {
        add 0 to bfe_val;
        i++;
    }
    delete bfe_sn;
    delete bfe_ss;
    bfe_sp = 0;
    bfe_push $root, 0;
    until bfe_sp == 0 or err != "" {
        local n = bfe_sn[bfe_sp];
        local st = bfe_ss[bfe_sp];
        bfe_sp--;
        if st == 0 {
            bfe_push n, 1;
            local k = nd_kind[n];
            if k == K.Add or k == K.Mul or k == K.PowE {
                bfe_push nd_b[n], 0;
                bfe_push nd_a[n], 0;
            } elif k == K.Pow or k == K.Sgn or (k >= K.Sin and k <= K.Atan) {
                bfe_push nd_a[n], 0;
            }
        } else {
            local k = nd_kind[n];
            local d = 0;
            if k == K.BigFloat or k == K.Float or k == K.Num {
                d = n;
            } elif k == K.Big {
                ap_big n;
                d = ap_big;
            } elif k == K.Var and is_big(n) {
                ap_big n;
                d = ap_big;
            } elif k == K.E {
                mk_bigfloat "2.718281828459045e0";
                d = mk_bigfloat;
            } elif k == K.Pi {
                mk_bigfloat "3.141592653589793e0";
                d = mk_bigfloat;
            } elif k == K.Add {
                local a = bfe_val[nd_a[n]];
                local b = bfe_val[nd_b[n]];
                if a != 0 and b != 0 {
                    ap_bf_add a, b;
                    d = ap_bf_add;
                }
            } elif k == K.Mul {
                local a = bfe_val[nd_a[n]];
                local b = bfe_val[nd_b[n]];
                if a != 0 and b != 0 {
                    ap_bf_mul a, b;
                    d = ap_bf_mul;
                }
            } elif k == K.Sqrt {
                local a = bfe_val[nd_a[n]];
                if a != 0 {
                    bf_parts a, 1;
                    if not is_finite_num(bf_m1) or not is_finite_num(bf_e1) {
                        set_err "数值不是有限数";
                    } elif bf_m1 < 0 {
                        set_err "sqrt 的定义域错误";
                    } elif bf_m1 == 0 {
                        mk_bigfloat "0";
                        d = mk_bigfloat;
                    } else {
                        local m = bf_m1;
                        local ex = bf_e1;
                        until m < 10 { m = m / 10; ex++; }
                        until m >= 1 { m = m * 10; ex--; }
                        if abs(ex % 2) == 1 {
                            m = m * 10;
                            ex = ex - 1;
                        }
                        local qm = sqrt(m);
                        local qe = ex / 2;
                        ap_bf_from_parts qm, qe;
                        d = ap_bf_from_parts;
                    }
                }
            } elif k == K.Abs {
                local a = bfe_val[nd_a[n]];
                if a != 0 {
                    bf_parts a, 1;
                    ap_bf_from_parts abs(bf_m1), bf_e1;
                    d = ap_bf_from_parts;
                }
            } elif k == K.Sgn {
                local a = bfe_val[nd_a[n]];
                if a != 0 {
                    bf_parts a, 1;
                    if bf_m1 > 0 { mk_bigfloat "1e0"; d = mk_bigfloat; }
                    elif bf_m1 < 0 { mk_bigfloat "-1e0"; d = mk_bigfloat; }
                    else { mk_bigfloat "0"; d = mk_bigfloat; }
                }
            } elif k == K.Ln or k == K.Log {
                local a = bfe_val[nd_a[n]];
                if a != 0 {
                    bf_parts a, 1;
                    if not is_finite_num(bf_m1) or not is_finite_num(bf_e1) {
                        set_err "数值不是有限数";
                    } elif bf_m1 <= 0 {
                        if k == K.Ln { set_err "ln 的定义域错误"; }
                        else { set_err "log 的定义域错误"; }
                    } else {
                        local m = bf_m1;
                        local ex = bf_e1;
                        until m < 10 { m = m / 10; ex++; }
                        until m >= 1 { m = m * 10; ex--; }
                        local lv = 0;
                        if k == K.Ln { lv = ln(m) + ex * 2.302585092994046; }
                        else { lv = log(m) + ex; }
                        ap_bf_from_parts lv, 0;
                        d = ap_bf_from_parts;
                    }
                }
            } elif k == K.Exp {
                local a = bfe_val[nd_a[n]];
                if a != 0 {
                    bf_parts a, 1;
                    local m = bf_m1;
                    local ex = bf_e1;
                    if m != 0 {
                        until abs(m) < 10 { m = m / 10; ex++; }
                        until abs(m) >= 1 { m = m * 10; ex--; }
                    }
                    if ex > 300 {
                        if m > 0 { set_err "指数过大"; }
                        else { mk_bigfloat "0"; d = mk_bigfloat; }
                    } elif ex < -300 or m == 0 {
                        mk_bigfloat "1e0";
                        d = mk_bigfloat;
                    } else {
                        ap_bf_to_double a;
                        if err == "" {
                            local u = ap_bf_to_double;
                            local lg = u * 0.43429448190325182765;
                            ap_bf_from_log10 lg;
                            d = ap_bf_from_log10;
                        }
                    }
                }
            } elif k == K.Pow {
                local a = bfe_val[nd_a[n]];
                if a != 0 {
                    if nd_den[n] == 1 {
                        ap_bf_pow a, nd_num[n];
                        d = ap_bf_pow;
                    } else {
                        bf_parts a, 1;
                        local ev = nd_num[n] / nd_den[n];
                        if bf_m1 > 0 {
                            local m = bf_m1;
                            local ex = bf_e1;
                            until m < 10 { m = m / 10; ex++; }
                            until m >= 1 { m = m * 10; ex--; }
                            ap_bf_from_log10 ((log(m) + ex) * ev);
                            d = ap_bf_from_log10;
                        } elif bf_m1 == 0 {
                            if ev > 0 { mk_bigfloat "0"; d = mk_bigfloat; }
                            else { set_err "零的负次幂无定义"; }
                        } else {
                            set_err "负数的非整数次幂需要复数";
                        }
                    }
                }
            } elif k == K.PowE {
                local tried = false;
                if is_big(nd_b[n]) or (nd_kind[nd_a[n]] == K.E and (nd_kind[nd_b[n]] == K.Num or nd_kind[nd_b[n]] == K.Float)) {
                    ap_big_pow n;
                    if err != "" { d = 0; }
                    elif ap_big_pow != 0 { d = ap_big_pow; tried = true; }
                }
                if not tried and err == "" {
                    local a = bfe_val[nd_a[n]];
                    local b = bfe_val[nd_b[n]];
                    if a != 0 and b != 0 {
                        if nd_kind[nd_b[n]] == K.Num and nd_den[nd_b[n]] == 1 {
                            ap_bf_pow a, nd_num[nd_b[n]];
                            d = ap_bf_pow;
                        } else {
                            ap_bf_to_double b;
                            if err == "" {
                                local ev = ap_bf_to_double;
                                if ev == round(ev) and abs(ev) <= 100000 {
                                    ap_bf_pow a, ev;
                                    d = ap_bf_pow;
                                } else {
                                    bf_parts a, 1;
                                    if bf_m1 == 0 {
                                        if ev > 0 { mk_bigfloat "0"; d = mk_bigfloat; }
                                        elif ev == 0 { mk_bigfloat "1e0"; d = mk_bigfloat; }
                                        else { set_err "零的负次幂无定义"; }
                                    } elif bf_m1 < 0 {
                                        if ev == round(ev) {
                                            local m = abs(bf_m1);
                                            local ex = bf_e1;
                                            until m < 10 { m = m / 10; ex++; }
                                            until m >= 1 { m = m * 10; ex--; }
                                            ap_bf_from_log10 ((log(m) + ex) * ev);
                                            d = ap_bf_from_log10;
                                            if d != 0 and abs(ev) % 2 == 1 {
                                                bf_parts d, 1;
                                                ap_bf_from_parts (0 - bf_m1), bf_e1;
                                                d = ap_bf_from_parts;
                                            }
                                        } else {
                                            set_err "负数的非整数次幂需要复数";
                                        }
                                    } else {
                                        local m = bf_m1;
                                        local ex = bf_e1;
                                        until m < 10 { m = m / 10; ex++; }
                                        until m >= 1 { m = m * 10; ex--; }
                                        ap_bf_from_log10 ((log(m) + ex) * ev);
                                        d = ap_bf_from_log10;
                                    }
                                }
                            }
                        }
                    }
                }
            } elif (k >= K.Sin and k <= K.Tan) or (k >= K.Asin and k <= K.Atan) {
                local a = bfe_val[nd_a[n]];
                if a != 0 {
                    bf_parts a, 1;
                    local m = bf_m1;
                    local ex = bf_e1;
                    if m != 0 {
                        until abs(m) < 10 { m = m / 10; ex++; }
                        until abs(m) >= 1 { m = m * 10; ex--; }
                    }
                    if ex < -20 and m != 0 {
                        if k == K.Cos { mk_bigfloat "1e0"; d = mk_bigfloat; }
                        elif k == K.Acos { ap_bf_from_parts 1.5707963267948966, 0; d = ap_bf_from_parts; }
                        else { d = a; }
                    } elif ex > 15 and m != 0 {
                        if k == K.Asin { set_err "asin 的定义域错误"; }
                        elif k == K.Acos { set_err "acos 的定义域错误"; }
                        elif k == K.Atan {
                            if m > 0 { ap_bf_from_parts 1.5707963267948966, 0; d = ap_bf_from_parts; }
                            else { ap_bf_from_parts -1.5707963267948966, 0; d = ap_bf_from_parts; }
                        } else {
                            set_err "数值不是有限数";
                        }
                    } else {
                        ap_bf_to_double a;
                        if err == "" {
                            eval_func k, ap_bf_to_double;
                            if err == "" {
                                ap_bf_from_parts eval_func, 0;
                                d = ap_bf_from_parts;
                            }
                        }
                    }
                }
            } else {
                set_err "数值不是有限数";
            }
            if d != 0 { bfe_val[n] = d; }
        }
    }
    if err != "" { ap_bf_eval = 0; }
    else { ap_bf_eval = bfe_val[$root]; }
}

proc ap_sqrt_sci_pair mn, en, md, ed {
    ap_sqrt_sci_pair = 0;
    if $md == 0 {
        set_err "除数为零";
        return 0;
    }
    local mm = $mn / $md;
    local ee = $en - $ed;
    if not is_finite_num(mm) or not is_finite_num(ee) {
        set_err "数值不是有限数";
        return 0;
    }
    if mm < 0 {
        set_err "sqrt 的定义域错误";
        return 0;
    }
    if mm == 0 {
        ap_sqrt_sci_pair = new_float(0);
        return 0;
    }
    until mm < 10 { mm = mm / 10; ee++; }
    until mm >= 1 { mm = mm * 10; ee--; }
    if abs(ee % 2) == 1 {
        mm = mm * 10;
        ee = ee - 1;
    }
    local qm = sqrt(mm);
    local qe = ee / 2;
    until qm < 10 { qm = qm / 10; qe++; }
    until qm >= 1 { qm = qm * 10; qe--; }
    if abs(qe) <= 300 {
        local qv = (fmt_dec(qm) & "e" & int_str(qe)) + 0;
        if is_finite_num(qv) {
            ap_sqrt_sci_pair = new_float(qv);
            return 0;
        }
    }
    ap_bf_from_parts qm, qe;
    ap_sqrt_sci_pair = ap_bf_from_parts;
}

list ap_bf_stk;

proc ap_eval_sqrt_bigfrac root {
    local mn = 1;
    local en = 0;
    local md = 1;
    local ed = 0;
    delete ap_bf_stk;
    local sp = 0;
    sp++; add $root to ap_bf_stk;
    until sp == 0 or err != "" {
        local x = ap_bf_stk[sp];
        sp--;
        local k = nd_kind[x];
        if k == K.Mul {
            sp++;
            if sp > length(ap_bf_stk) { add nd_b[x] to ap_bf_stk; } else { ap_bf_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(ap_bf_stk) { add nd_a[x] to ap_bf_stk; } else { ap_bf_stk[sp] = nd_a[x]; }
        } elif k == K.Big {
            ap_str_sci nd_txt[x];
            if ap_sci_m == 0 { mn = 0; en = 0; }
            else {
                mn = mn * ap_sci_m;
                en = en + ap_sci_e;
                until abs(mn) < 10 { mn = mn / 10; en++; }
                until abs(mn) >= 1 { mn = mn * 10; en--; }
            }
        } elif k == K.Num {
            local fv = nd_num[x] / nd_den[x];
            if fv == 0 { mn = 0; en = 0; }
            else {
                mn = mn * fv;
                until abs(mn) < 10 { mn = mn / 10; en++; }
                until abs(mn) >= 1 { mn = mn * 10; en--; }
            }
        } elif k == K.Pow and nd_kind[nd_a[x]] == K.Big and nd_num[x] < 0 {
            local e = 0 - nd_num[x];
            ap_str_sci nd_txt[nd_a[x]];
            if ap_sci_m == 0 { md = 0; }
            else {
                local k = 0;
                until k >= e {
                    md = md * ap_sci_m;
                    ed = ed + ap_sci_e;
                    until abs(md) < 10 { md = md / 10; ed++; }
                    until abs(md) >= 1 { md = md * 10; ed--; }
                    k++;
                }
            }
        }
    }
    ap_sqrt_sci_pair mn, en, md, ed;
    ap_eval_sqrt_bigfrac = ap_sqrt_sci_pair;
}

proc approx_rebuild n {
    local k = nd_kind[$n];
    if k == K.Add {
        mk_add ap_val[nd_a[$n]], ap_val[nd_b[$n]];
        approx_rebuild = mk_add;
    } elif k == K.Mul {
        mk_mul ap_val[nd_a[$n]], ap_val[nd_b[$n]];
        approx_rebuild = mk_mul;
    } elif k == K.Pow {
        mk_pow ap_val[nd_a[$n]], nd_num[$n];
        approx_rebuild = mk_pow;
    } elif k == K.PowE {
        mk_pow_expr ap_val[nd_a[$n]], ap_val[nd_b[$n]];
        approx_rebuild = mk_pow_expr;
    } elif k == K.Cmp {
        if ap_val[nd_a[$n]] == nd_a[$n] and ap_val[nd_b[$n]] == nd_b[$n] {
            approx_rebuild = $n;
        } else {
            mk_cmp ap_val[nd_a[$n]], ap_val[nd_b[$n]], nd_num[$n];
            approx_rebuild = mk_cmp;
        }
    } elif k == K.Approx {
        local ch = ap_val[nd_a[$n]];
        if nd_kind[ch] == K.Var and substr(nd_txt[ch], 1, 5) == "sqrt(" and find_char(nd_txt[ch], "/") > 0 {
            local st = nd_txt[ch];
            local sp1 = find_char(st, "(");
            local sp2 = find_char(st, ")");
            local sn = substr(st, sp1 + 1, sp2 - 1);
            local sd = substr(st, sp2 + 2, length(st));
            ap_str_sci sn;
            local mn = ap_sci_m;
            local en = ap_sci_e;
            ap_str_sci sd;
            local md = ap_sci_m;
            local ed = ap_sci_e;
            ap_sqrt_sci_pair mn, en, md, ed;
            approx_rebuild = ap_sqrt_sci_pair;
        } elif nd_kind[ch] == K.Sqrt and is_bigfrac(nd_a[ch]) {
            ap_eval_sqrt_bigfrac nd_a[ch];
            approx_rebuild = ap_eval_sqrt_bigfrac;
        } elif is_container(ch) {
            ap_map_container ch;
            approx_rebuild = ap_map_container;
        } elif nd_kind[ch] == K.BigFloat {
            approx_rebuild = ch;
        } elif is_big(ch) {
            ap_big ch;
            approx_rebuild = ap_big;
        } else {
            ap_big_pow ch;
            if err != "" {
                approx_rebuild = 0;
            } elif ap_big_pow != 0 {
                approx_rebuild = ap_big_pow;
            } else {
                eval_expr ch;
                if err == "" {
                    local fv = eval_expr;
                    if is_finite_num(fv) {
                        approx_rebuild = new_float(fv);
                    } else {
                        ap_bf_eval ch;
                        local bf = ap_bf_eval;
                        if err == "" and bf != 0 and (nd_kind[bf] == K.BigFloat or nd_kind[bf] == K.Float or nd_kind[bf] == K.Num) {
                            approx_rebuild = bf;
                        } else {
                            set_err "数值不是有限数";
                            approx_rebuild = 0;
                        }
                    }
                } elif err == "数值结果不是有限数" {
                    err = "";
                    ap_bf_eval ch;
                    local bf = ap_bf_eval;
                    if err == "" and bf != 0 and (nd_kind[bf] == K.BigFloat or nd_kind[bf] == K.Float or nd_kind[bf] == K.Num) {
                        approx_rebuild = bf;
                    } else {
                        set_err "数值不是有限数";
                        approx_rebuild = 0;
                    }
                } else {
                    approx_rebuild = 0;
                }
            }
        }
    } elif k >= K.Sin and k <= K.Atan {
        mk_func k, ap_val[nd_a[$n]];
        approx_rebuild = mk_func;
    } elif k == K.Unknown {
        mk_genfunc nd_txt[$n], ap_val[nd_a[$n]];
        approx_rebuild = mk_genfunc;
    } else {
        approx_rebuild = $n;
    }
}

proc approx_pass root {
    approx_pass = $root;
    if $root == 0 or err != "" {
        approx_pass = 0;
    } else {
        delete ap_val;
        local i = 1;
        until i > node_count {
            add 0 to ap_val;
            i++;
        }
        delete ap_stk_node;
        delete ap_stk_state;
        ap_sp = 0;
        ap_sp++; add $root to ap_stk_node; add 0 to ap_stk_state;
        until ap_sp == 0 or err != "" {
            local n = ap_stk_node[ap_sp];
            local st = ap_stk_state[ap_sp];
            ap_sp--;
            if st == 0 {
                ap_sp++;
                if ap_sp > length(ap_stk_node) { add n to ap_stk_node; add 1 to ap_stk_state; }
                else { ap_stk_node[ap_sp] = n; ap_stk_state[ap_sp] = 1; }
                local k = nd_kind[n];
                if k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp {
                    ap_sp++;
                    if ap_sp > length(ap_stk_node) { add nd_b[n] to ap_stk_node; add 0 to ap_stk_state; }
                    else { ap_stk_node[ap_sp] = nd_b[n]; ap_stk_state[ap_sp] = 0; }
                    ap_sp++;
                    if ap_sp > length(ap_stk_node) { add nd_a[n] to ap_stk_node; add 0 to ap_stk_state; }
                    else { ap_stk_node[ap_sp] = nd_a[n]; ap_stk_state[ap_sp] = 0; }
                } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Unknown or k == K.Approx {
                    ap_sp++;
                    if ap_sp > length(ap_stk_node) { add nd_a[n] to ap_stk_node; add 0 to ap_stk_state; }
                    else { ap_stk_node[ap_sp] = nd_a[n]; ap_stk_state[ap_sp] = 0; }
                }
            } else {
                approx_rebuild n;
                if err == "" { ap_val[n] = approx_rebuild; }
            }
        }
        if err != "" { approx_pass = 0; } else { approx_pass = ap_val[$root]; }
    }
}

# ---------------------------------------------------------------- Gauss-Kronrod
# 15-point Kronrod rule with the embedded 7-point Gauss rule.  The interval is
# bisected adaptively until the |K-G| estimate is below tolerance or the panel
# budget is exhausted.  Only finite bounds are handled here; the exact engine
# deals with infinite bounds.

list ig_x = [0.9914553711208126, 0.9491079123427585, 0.8648644233597691, 0.7415311855993945, 0.5860872354676911, 0.4058451513773972, 0.2077849550078985];
list ig_wk = [0.02293532201052922, 0.06309209262997855, 0.1047900103222502, 0.1406532597155259, 0.1690047266392679, 0.1903505780647854, 0.2044329400752989];
list ig_wg = [0, 0.1294849661688697, 0, 0.2797053914892766, 0, 0.3818300505051189, 0, 0.4179591836734694];
var ig_wk0 = 0.2094821410847278;

list ig_lo;
list ig_hi;
list ig_dep;
var ig_sp = 0;
var ig_ok = true;
var ig_vname = "0";
var ig_mode = 0;
var ig_converged = true;
var ig_ta = 0;
var ig_tb = 0;
var ig_total = 0;
var ig_c = 0;
var ig_eval_ok = true;
var ig_sv = 0;
var ig_panel_ok = true;
var ig_panel_k = 0;
var ig_panel_err = 0;

proc ig_push l, h, d {
    ig_sp++;
    if ig_sp > length(ig_lo) {
        add $l to ig_lo;
        add $h to ig_hi;
        add $d to ig_dep;
    } else {
        ig_lo[ig_sp] = $l;
        ig_hi[ig_sp] = $h;
        ig_dep[ig_sp] = $d;
    }
}

proc ig_sample f, t {
    local xx = $t;
    local fac = 1;
    if ig_mode == 1 {
        local u = 1 - $t;
        xx = ig_ta + $t / u;
        fac = 1 / (u * u);
    } elif ig_mode == 2 {
        local u = 1 - $t;
        xx = ig_tb - $t / u;
        fac = 1 / (u * u);
    } elif ig_mode == 3 {
        local u = 1 - $t * $t;
        xx = $t / u;
        fac = (1 + $t * $t) / (u * u);
    } elif ig_mode == 4 {
        local t2 = $t * $t;
        local t4 = t2 * t2;
        local t8 = t4 * t4;
        xx = ig_ta + (ig_tb - ig_ta) * t8;
        fac = (ig_tb - ig_ta) * 8 * t4 * t2 * $t;
    } elif ig_mode == 5 {
        local u = 1 - $t;
        local u2 = u * u;
        local u4 = u2 * u2;
        local u8 = u4 * u4;
        xx = ig_ta + (ig_tb - ig_ta) * (1 - u8);
        fac = (ig_tb - ig_ta) * 8 * u4 * u2 * u;
    } elif ig_mode == 6 {
        local ang = 3.141592653589793 * $t;
        local sd = sin(ang * 57.29577951308232);
        local cd = cos(ang * 57.29577951308232);
        xx = ig_ta + (ig_tb - ig_ta) * (1 - cd) / 2;
        fac = (ig_tb - ig_ta) * 1.5707963267948966 * sd;
    }
    env_set ig_vname, xx;
    err = "";
    eval_expr $f;
    if err != "" {
        err = "";
        ig_eval_ok = false;
        ig_sv = 0;
    } else {
        ig_sv = eval_expr * fac;
        if not is_finite_num(ig_sv) {
            ig_eval_ok = false;
            ig_sv = 0;
        } else {
            ig_eval_ok = true;
        }
    }
}

proc ig_panel f, lo, hi {
    ig_panel_ok = true;
    ig_panel_k = 0;
    ig_panel_err = 0;
    local mid = ($lo + $hi) / 2;
    local half = ($hi - $lo) / 2;
    local ks = 0;
    local gs = 0;
    local i = 1;
    until i > 7 or ig_panel_ok == false {
        local x = ig_x[i];
        ig_sample $f, mid + half * x;
        local vp = ig_sv;
        if ig_eval_ok == false {
            ig_panel_ok = false;
        } else {
            ig_sample $f, mid - half * x;
            local vm = ig_sv;
            if ig_eval_ok == false {
                ig_panel_ok = false;
            } else {
                local s = vp + vm;
                ks += ig_wk[i] * s;
                gs += ig_wg[i] * s;
            }
        }
        i++;
    }
    if ig_panel_ok {
        ig_sample $f, mid;
        if ig_eval_ok == false {
            ig_panel_ok = false;
        } else {
            ks += ig_wk0 * ig_sv;
            gs += ig_wg[8] * ig_sv;
        }
    }
    if ig_panel_ok {
        ig_panel_k = half * ks;
        ig_panel_err = abs(ig_panel_k - half * gs);
    }
}

func ig_run(f, vname, lo, hi) {
    ig_ok = true;
    ig_converged = true;
    ig_vname = norm_ident($vname);
    env_clear;
    delete ig_lo;
    delete ig_hi;
    delete ig_dep;
    ig_sp = 0;
    ig_total = 0;
    ig_c = 0;
    ig_push $lo, $hi, 0;
    local steps = 0;
    until ig_sp == 0 or ig_ok == false or steps >= 1200 {
        local l = ig_lo[ig_sp];
        local h = ig_hi[ig_sp];
        local d = ig_dep[ig_sp];
        ig_sp--;
        if not is_finite_num(l) or not is_finite_num(h) or h <= l or not is_finite_num(h - l) {
            ig_ok = false;
        } else {
            ig_panel $f, l, h;
            if ig_panel_ok == false {
                ig_ok = false;
            } else {
                local tol = 1e-13 * (1 + abs(ig_panel_k));
                if d >= 14 or ig_panel_err <= tol or steps >= 260 {
                    if (d >= 14 and ig_panel_err > tol) or steps >= 260 {
                        ig_converged = false;
                    }
                    local yv = ig_panel_k - ig_c;
                    local tv = ig_total + yv;
                    ig_c = (tv - ig_total) - yv;
                    ig_total = tv;
                } else {
                    local m = (l + h) / 2;
                    if m <= l or m >= h {
                        if ig_panel_err > tol {
                            ig_converged = false;
                        }
                        local yv = ig_panel_k - ig_c;
                        local tv = ig_total + yv;
                        ig_c = (tv - ig_total) - yv;
                        ig_total = tv;
                    } else {
                        ig_push l, m, d + 1;
                        ig_push m, h, d + 1;
                    }
                }
            }
        }
        steps++;
    }
    if ig_sp > 0 or not is_finite_num(ig_total) {
        ig_converged = false;
        if not is_finite_num(ig_total) { ig_ok = false; }
    }
    env_clear;
    if ig_ok == false { return 0; }
    return ig_total;
}

func ig_gk(f, vname, lo, hi) {
    ig_mode = 0;
    ig_ta = 0;
    ig_tb = 0;
    return ig_run($f, $vname, $lo, $hi);
}

# Infinite-range transforms:
#   mode 1: [a, oo)      x = a + t/(1-t),      t in [0,1)
#   mode 2: (-oo, b]     x = b - t/(1-t),      t in [0,1)
#   mode 3: (-oo, oo)    x = t/(1-t*t),        t in (-1,1)
func ig_gk_inf(f, vname, mode, a, b) {
    ig_mode = $mode;
    ig_ta = $a;
    ig_tb = $b;
    if $mode == 3 {
        return ig_run($f, $vname, -1, 1);
    }
    return ig_run($f, $vname, 0, 1);
}

# Scratch's sin/cos operator rounds to 10 decimal places.  Round the final
# numerical integral to 10 significant digits so that a value such as
# 1.9999999999819 prints as 2 rather than exposing that operator-level noise.
func ig_round_sig(x) {
    if not is_finite_num($x) { return 0; }
    local ax = abs($x);
    if ax == 0 or ax < 1e-300 { return 0; }
    local e = floor(log(ax));
    if e > 300 or e < -300 { return $x; }
    if 9 - e > 300 { return $x; }
    if e <= 9 {
        local sc = pow10_dec(9 - e);
        return round($x * sc) / sc;
    }
    local sc = pow10_dec(e - 9);
    return round($x / sc) * sc;
}

# Endpoint-singularity transforms.  side=1 clusters at a, side=2 at b;
# x = a + (b-a)*t^4 (or the mirror) turns 1/sqrt(t) and ln(t) into smooth
# integrands on [0,1].
func ig_gk_endpoint(f, vname, a, b, side) {
    ig_mode = 3 + $side;
    ig_ta = $a;
    ig_tb = $b;
    return ig_run($f, $vname, 0, 1);
}

# Both endpoints singular: x = a + (b-a)*(1-cos(pi*t))/2 clusters at both
# ends; the Jacobian cancels inverse-square-root endpoint behaviour.
func ig_gk_both(f, vname, a, b) {
    ig_mode = 6;
    ig_ta = $a;
    ig_tb = $b;
    return ig_run($f, $vname, 0, 1);
}
