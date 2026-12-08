# Approximate function: evaluate its argument numerically and replace the
# Approx node with a Float node.

list ap_val;
list ap_stk_node;
list ap_stk_state;
var ap_sp = 0;

proc ap_big_pow node {
    ap_big_pow = 0;
    local k = nd_kind[$node];
    if k == K.PowE {
        local b = nd_a[$node];
        local e = nd_b[$node];
        if (nd_kind[b] == K.Num or nd_kind[b] == K.Float) and (nd_kind[e] == K.Num or nd_kind[e] == K.Float or is_big(e)) {
            local bv = 0;
            local ev = 0;
            if nd_kind[b] == K.Num { bv = nd_num[b] / nd_den[b]; } else { bv = nd_num[b]; }
            if nd_kind[e] == K.Num { ev = nd_num[e] / nd_den[e]; } elif nd_kind[e] == K.Float { ev = nd_num[e]; } else { ev = nd_txt[e] + 0; }
            if bv > 0 {
                ap_big_log bv, ev;
                ap_big_pow = ap_big_log;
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
        if bv > 0 {
            ap_big_log bv, nd_num[$node];
            ap_big_pow = ap_big_log;
        }
    }
}

proc ap_big_log bv, ev {
    ap_big_log = 0;
    local lg = log($bv) * $ev;
    if abs(lg) > 300 {
        local ex = floor(lg);
        local frac = lg - ex;
        local mm = antiln(frac * 2.302585092994046);
        if mm >= 10 { mm = mm / 10; ex++; }
        if mm < 1 { mm = mm * 10; ex--; }
        mk_bigfloat (fmt_dec(mm) & "e" & big_exp_str(ex));
        ap_big_log = mk_bigfloat;
    }
}

proc ap_big id {
    local t = nd_txt[$id];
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
        if err == "" and ap_big_pow != 0 {
            ap_scalar = ap_big_pow;
        } else {
            eval_expr $x;
            if err == "" {
                local fl = new_float(eval_expr);
                ap_scalar = fl;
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
            if k == K.Add or k == K.Mul {
                bfe_push nd_b[n], 0;
                bfe_push nd_a[n], 0;
            } elif k == K.Pow or k == K.Sqrt {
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
            } elif k == K.Add {
                local a = bfe_val[nd_a[n]];
                local b = bfe_val[nd_b[n]];
                if a != 0 and b != 0 {
                    mk_bf_add a, b;
                    d = mk_bf_add;
                }
            } elif k == K.Mul {
                local a = bfe_val[nd_a[n]];
                local b = bfe_val[nd_b[n]];
                if a != 0 and b != 0 {
                    mk_bf_mul a, b;
                    d = mk_bf_mul;
                }
            } elif k == K.Sqrt {
                local a = bfe_val[nd_a[n]];
                if a != 0 {
                    eval_expr a;
                    if err == "" and eval_expr >= 0 {
                        local qv = sqrt(eval_expr);
                        d = new_float(qv);
                    }
                }
            } elif (k >= K.Sin and k <= K.Tan) or (k >= K.Asin and k <= K.Atan) {
                eval_expr n;
                if err == "" {
                    d = new_float(eval_expr);
                }
            } elif k == K.Pow and nd_num[n] >= 0 and nd_num[n] <= 64 {
                local a = bfe_val[nd_a[n]];
                if a != 0 {
                    d = a;
                    local j = 1;
                    until j > nd_num[n] {
                        mk_bf_mul d, a;
                        d = mk_bf_mul;
                        j++;
                    }
                }
            }
            if d != 0 { bfe_val[n] = d; }
        }
    }
    if err != "" { ap_bf_eval = 0; }
    else { ap_bf_eval = bfe_val[$root]; }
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
    } elif k == K.Approx {
        local ch = ap_val[nd_a[$n]];
        if nd_kind[ch] == K.Var and substr(nd_txt[ch], 1, 5) == "sqrt(" and find_char(nd_txt[ch], "/") > 0 {
            local st = nd_txt[ch];
            local sp1 = find_char(st, "(");
            local sp2 = find_char(st, ")");
            local sn = substr(st, sp1 + 1, sp2 - 1);
            local sd = substr(st, sp2 + 2, length(st));
            local qv = 0;
            if sd + 0 != 0 { qv = sqrt(sn + 0) / (sd + 0); }
            local qf = new_float(qv);
            approx_rebuild = qf;
        } elif nd_kind[ch] == K.Sqrt and is_bigfrac(nd_a[ch]) {
            bigfrac_double nd_a[ch];
            local fv = bigfrac_double;
            if fv >= 0 { local qv = new_float(sqrt(fv)); approx_rebuild = qv; }
            else { approx_rebuild = 0; set_err "sqrt 的定义域错误"; }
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
            if err == "" and ap_big_pow != 0 {
                approx_rebuild = ap_big_pow;
            } else {
                eval_expr ch;
                if err != "" {
                    approx_rebuild = 0;
                } else {
                    local fv = eval_expr;
                    local finite = true;
                    if fv != fv { finite = false; }
                    if fv != 0 and abs(fv) / 10 == abs(fv) { finite = false; }
                    if finite {
                        approx_rebuild = new_float(fv);
                    } else {
                        ap_bf_eval ch;
                        local bf = ap_bf_eval;
                        if bf != 0 and nd_kind[bf] == K.BigFloat {
                            approx_rebuild = bf;
                        } else {
                            approx_rebuild = 0;
                        }
                    }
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
                if k == K.Add or k == K.Mul or k == K.PowE {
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
        ig_eval_ok = true;
        ig_sv = eval_expr * fac;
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
        if h <= l or h - l != h - l {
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
    if $x != $x { return 0; }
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
