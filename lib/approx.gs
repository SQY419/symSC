# Approximate function: evaluate its argument numerically and replace the
# Approx node with a Float node.

var ap_sci_m = 0;
var ap_sci_e = 0;
var ap_sci_mt = "0";
var ap_tmp_mn = 0;
var ap_tmp_en = 0;
var ap_tmp_cn = 0;

proc ap_str_sci s {
    local t = bi_norm($s);
    if t == "0" {
        ap_sci_m = 0;
        ap_sci_e = 0;
        ap_sci_mt = "0";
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
    if neg { mv = 0 - mv; mt = "-" & mt; }
    ap_sci_m = mv;
    ap_sci_e = nd - 1;
    ap_sci_mt = mt;
}

proc ap_bf_from_parts_str m, ex_str {
    local mm = $m;
    local es = bi_norm($ex_str);
    if not is_finite_num(mm) {
        set_err "数值不是有限数";
        ap_bf_from_parts_str = 0;
        return 0;
    }
    if mm == 0 {
        mk_bigfloat "0";
        ap_bf_from_parts_str = mk_bigfloat;
        return 0;
    }
    local de = 0;
    until abs(mm) < 10 { mm = mm / 10; de++; }
    until abs(mm) >= 1 { mm = mm * 10; de--; }
    if de != 0 {
        bi_add_str es, int_str(de);
        es = bi_norm(bi_add_str);
    }
    local ex_abs = es;
    if length(ex_abs) > 0 and ex_abs[1] == "-" { ex_abs = substr(ex_abs, 2, length(ex_abs)); }
    if length(ex_abs) <= 15 {
        mk_bigfloat (fmt_dec(mm) & "e" & big_exp_str(es));
        ap_bf_from_parts_str = mk_bigfloat;
    } else {
        local txt = fmt_dec(mm) & "e" & es;
        local id = new_node(K.BigFloat, 0, 0, mm, es + 0, txt);
        if id != 0 {
            nd_sig[id] = "BF" & txt;
            nd_deg[id] = 0;
        }
        ap_bf_from_parts_str = id;
    }
}

proc ap_bf_from_parts m, ex {
    if not is_finite_num($ex) {
        set_err "数值不是有限数";
        ap_bf_from_parts = 0;
        return 0;
    }
    ap_bf_from_parts_str $m, int_str($ex);
    ap_bf_from_parts = ap_bf_from_parts_str;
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

proc ap_big id {
    ap_str_sci nd_txt[$id];
    if ap_sci_m == 0 {
        mk_bigfloat "0";
    } else {
        mk_bigfloat (ap_sci_mt & "e" & int_str(ap_sci_e));
    }
    ap_big = mk_bigfloat;
}

proc ap_scalar x {
    if $x == 0 or err != "" { ap_scalar = 0; return 0; }
    ap_scalar = vm_alg_run(13, $x, 0, 0);
}

proc ap_bf_eval root {
    if $root == 0 or err != "" { ap_bf_eval = 0; return 0; }
    ap_bf_eval = vm_alg_run(11, $root, 0, 0);
}

proc ap_sqrt_sci_pair mn, en, md, ed {
    ap_tmp_mn = $mn; ap_tmp_en = $en; ap_sci_m = $md; ap_sci_e = $ed;
    ap_sqrt_sci_pair = vm_alg_run(12, 0, 0, 0);
}

proc approx_pass root {
    if $root == 0 or err != "" { approx_pass = 0; return 0; }
    if not (K.Approx in nd_kind) { approx_pass = $root; return 0; }
    approx_pass = vm_alg_run(9, $root, 0, 0);
}

# ---------------------------------------------------------------- Gauss-Kronrod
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
var ig_eval_ok = true;
var ig_lo0 = 0;
var ig_hi0 = 0;
var ig_tmp_d = 0;
var ig_cur_l = 0;
var ig_cur_h = 0;
var ig_cur_d = 0;
var ig_panel_k = 0;
var ig_panel_err = 0;

func ig_run(f, vname, lo, hi) {
    ig_lo0 = $lo;
    ig_hi0 = $hi;
    return vm_alg_run(10, $f, $vname, 0);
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
