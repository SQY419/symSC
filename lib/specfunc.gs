# Special functions (hyperbolic, inverse hyperbolic, factorial, gamma, Psi,
# floor, ceil), linear algebra matrix buffer primitives (la_op), and Laplace
# helpers (sp_op).

func is_known_specfunc(nm) {
    local k = "#" & $nm;
    return k == "#sinh" or k == "#cosh" or k == "#tanh" or k == "#asinh" or k == "#acosh" or k == "#atanh" or k == "#factorial" or k == "#gamma" or k == "#psi" or k == "#zeta" or k == "#floor" or k == "#ceil";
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

# Arbitrary-depth stack-safe container mapper for special functions.
proc specfunc_map_cont nm, c {
    ctb_begin nd_kind[$c];
    until ctb_idx[ctb_depth] > nd_den[$c] or err != "" {
        specfunc_make $nm, ct_elems[nd_num[$c] + ctb_idx[ctb_depth] - 1];
        if err == "" and specfunc_make != 0 {
            ctb_add specfunc_make;
        }
        ctb_idx[ctb_depth]++;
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
                    else {
                        mk_num -1, 1; mk_add u, mk_num; sign_of mk_add;
                        if sign_of == -1 { dom_ok = false; }
                        elif cx_is_const_real(u) { mk_num 1, 1; if as_cmp_nodes(u, mk_num) == -1 { dom_ok = false; } }
                        elif as_cnt > 0 and as_cmp_one_sign(u) == -1 { dom_ok = false; }
                    }
                } elif dom_ok and k == "#tanh" {
                    if sg_is_out_of_unit(u) { dom_ok = false; }
                    else {
                        mk_num -1, 1; mk_add u, mk_num; sign_of mk_add;
                        if sign_of == 1 or sign_of == 2 or sign_of == 0 { dom_ok = false; }
                        else {
                            mk_num 1, 1; mk_add u, mk_num; sign_of mk_add;
                            if sign_of == -1 or sign_of == 3 or sign_of == 0 { dom_ok = false; }
                            elif cx_is_const_real(u) {
                                mk_func K.Abs, u; local au = mk_func; mk_num 1, 1;
                                local cu1 = as_cmp_nodes(au, mk_num);
                                if cu1 == 1 or cu1 == 0 { dom_ok = false; }
                            }
                        }
                    }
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
                    if ("#" & bt) == "#0" or (length(bt) > 0 and bt[1] == "-") { mk_undef; specfunc_make = mk_undef; }
                    else { set_err "阶乘参数过大"; specfunc_make = 0; }
                } elif nd_num[$ch] <= 0 { mk_undef; specfunc_make = mk_undef; }
                else { specfunc_make = specfunc_fact_int(nd_num[$ch] - 1); }
            } elif ck == K.Num and nd_den[$ch] == 2 and abs(nd_num[$ch]) <= 2001 {
                specfunc_make = specfunc_gamma_half(nd_num[$ch]);
            } else { specfunc_raw "gamma", $ch; specfunc_make = specfunc_raw; }
        } elif k == "#psi" {
            mk_num 0, 1;
            psi_make $ch, mk_num;
            specfunc_make = psi_make;
        } elif k == "#zeta" {
            local se = err;
            local zarg = $ch;
            err = "";
            local ez = vm_alg_run(14, zarg, 0, 0);
            if err == "" and ez != 0 {
                err = se;
                specfunc_make = ez;
            } else {
                err = se;
                specfunc_raw "zeta", $ch;
                specfunc_make = specfunc_raw;
            }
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
    local hasfact = 0;
    add $node to rms_stk;
    until sp == 0 or ucnt >= 2 {
        local x = rms_stk[sp];
        sp--;
        if nd_kind[x] == K.Mul {
            sp++; if sp > length(rms_stk) { add nd_b[x] to rms_stk; } else { rms_stk[sp] = nd_b[x]; }
            sp++; if sp > length(rms_stk) { add nd_a[x] to rms_stk; } else { rms_stk[sp] = nd_a[x]; }
        } elif nd_kind[x] == K.Unknown or (nd_kind[x] == K.Pow and nd_den[x] == 1 and nd_kind[nd_a[x]] == K.Unknown) {
            ucnt++;
            local bx = x;
            if nd_kind[x] == K.Pow { bx = nd_a[x]; }
            if nd_kind[bx] == K.Unknown and nd_txt[bx] == "factorial" { hasfact = 1; }
        }
    }
    if ucnt >= 2 or hasfact == 1 {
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

# ---- Psi(x, n): polygamma ------------------------------------------------
# Psi(x, 0) = digamma(x), Psi(x, n) = d^n/dx^n digamma(x) for n >= 0.
# `n` is kept as an AST child so symbolic orders survive simplification and
# differentiation; numeric evaluation requires a non-negative integer value.
func psi_node(x, n) {
    local id = new_node(K.Psi, $x, $n, 0, 1, "psi");
    if id != 0 {
        nd_sig[id] = "Gpsi(" & nd_sig[$x] & "," & nd_sig[$n] & ")";
        nd_deg[id] = 1;
    }
    return id;
}

proc psi_make x, n {
    psi_make = 0;
    if $x == 0 or $n == 0 or err != "" { return 0; }
    local nx = num_coerce($x);
    local nn = num_coerce($n);
    local xk = nd_kind[nx];
    local nk = nd_kind[nn];
    if xk == K.UN {
        mk_undef;
        psi_make = mk_undef;
        return 0;
    }
    # Validate a numeric order early.  Symbolic orders (variables and
    # expressions such as n + 1) are allowed and checked again at approx time.
    if nk == K.Num {
        if nd_den[nn] != 1 or nd_num[nn] < 0 {
            set_err "Psi 的阶数必须是非负整数";
            return 0;
        }
    } elif is_big(nn) {
        if length(nd_txt[nn]) > 0 and nd_txt[nn][1] == "-" {
            set_err "Psi 的阶数必须是非负整数";
            return 0;
        }
    } elif nk == K.UN or nk == K.Float or nk == K.BigFloat or nk == K.Inf or nk == K.Pi or nk == K.E or nk == K.EulerGamma or nk == K.I {
        set_err "Psi 的阶数必须是非负整数";
        return 0;
    }
    # Psi has poles at the non-positive integers, matching gamma's convention
    # of returning undef for those constant arguments.
    if is_int_node(nx) {
        if is_big(nx) {
            local bt = bi_norm(nd_txt[nx]);
            if ("#" & bt) == "#0" or (length(bt) > 0 and bt[1] == "-") {
                mk_undef;
                psi_make = mk_undef;
                return 0;
            }
        } elif nd_num[nx] <= 0 {
            mk_undef;
            psi_make = mk_undef;
            return 0;
        }
    }
    if xk == K.Float and is_finite_num(nd_num[nx]) {
        local fv = nd_num[nx];
        if fv <= 0 and fv == floor(fv) {
            mk_undef;
            psi_make = mk_undef;
            return 0;
        }
    }
    if xk == K.Inf {
        if nd_num[nx] > 0 {
            if nk == K.Num and nd_num[nn] == 0 {
                mk_inf 1;
                psi_make = mk_inf;
                return 0;
            } elif nk == K.Num and nd_num[nn] > 0 {
                mk_num 0, 1;
                psi_make = mk_num;
                return 0;
            }
        } else {
            mk_undef;
            psi_make = mk_undef;
            return 0;
        }
    }
    if xk == K.Num and nk == K.Num {
        local se = err;
        err = "";
        local ex = vm_alg_run(16, nx, nn, 0);
        if err == "" and ex != 0 {
            err = se;
            psi_make = ex;
            return 0;
        }
        err = se;
    }
    psi_make = psi_node(nx, nn);
}

# Bernoulli numbers B_2 .. B_16 used by the polygamma asymptotic series.
list psi_b2k = [0.16666666666666666, -0.03333333333333333, 0.023809523809523808, -0.03333333333333333, 0.07575757575757576, -0.2531135531135531, 1.1666666666666667, -7.092156862745098];

func psi_asymp_float(z, n) {
    local inv = 1 / $z;
    if $n == 0 {
        local inv2 = inv * inv;
        local p = 1;
        local s = 0;
        local k = 1;
        until k > 8 {
            p = p * inv2;
            s += psi_b2k[k] / (2 * k) * p;
            k++;
        }
        return ln($z) - 0.5 * inv - s;
    }
    local fact_nm1 = 1;
    local i = 2;
    until i >= $n {
        fact_nm1 = fact_nm1 * i;
        i++;
    }
    local fact_n = fact_nm1 * $n;
    local pn = 1;
    local q = 1;
    until q > $n {
        pn = pn * inv;
        q++;
    }
    local bracket = fact_nm1 * pn + 0.5 * fact_n * pn * inv;
    local inv2 = inv * inv;
    local pk = pn;
    local k = 1;
    until k > 8 {
        pk = pk * inv2;
        local ratio = 1;
        local j = 1;
        until j >= $n {
            ratio = ratio * (2 * k + j);
            j++;
        }
        bracket += psi_b2k[k] * ratio * pk;
        k++;
    }
    local sg = -1;
    if $n % 2 == 1 { sg = 1; }
    return sg * bracket;
}

# Polygamma for x not a non-positive integer, using the asymptotic series at
# z = x + m and the recurrence
#   Psi(x, n) = Psi(x + m, n) - (-1)^n n! * sum_{j=0}^{m-1} (x+j)^(-n-1).
func psi_pos_float(x, n) {
    local target = $n + 24;
    if target < 24 { target = 24; }
    local m = 0;
    if $x < target { m = ceil(target - $x); }
    if m > 10000 {
        set_err "数值结果不是有限数";
        return 0;
    }
    local z = $x + m;
    local res = psi_asymp_float(z, $n);
    if m > 0 {
        local fact = 1;
        local i = 2;
        until i > $n {
            fact = fact * i;
            i++;
        }
        local sum = 0;
        local j = 0;
        until j >= m {
            local v = $x + j;
            local p = 1 / v;
            local pn = 1;
            local q = 1;
            until q > $n {
                pn = pn * p;
                q++;
            }
            sum += fact * pn * p;
            j++;
        }
        local sign_rec = 1;
        if $n % 2 == 1 { sign_rec = -1; }
        res = res - sign_rec * sum;
    }
    return res;
}

# Real polygamma.  For n = 0 and x < 1/2 we use the reflection formula
#   Psi(x, 0) = Psi(1 - x, 0) - pi * cot(pi*x)
# so that negative arguments never require a huge recurrence shift.
# Poles are reported through psi_domain_undef so `approx` can return undef
# (matching gamma's convention) instead of raising a domain error.
var psi_domain_undef = false;

func specfunc_psi_float(x, nv) {
    if not is_finite_num($x) or not is_finite_num($nv) {
        set_err "数值结果不是有限数";
        return 0;
    }
    if $nv < 0 or $nv != floor($nv) {
        set_err "Psi 的阶数必须是非负整数";
        return 0;
    }
    if $nv > 170 {
        set_err "Psi 的阶数过大";
        return 0;
    }
    local n = $nv;
    if $x <= 0 and $x == floor($x) {
        psi_domain_undef = true;
        return 0;
    }
    local res = 0;
    if n == 0 and $x < 0.5 {
        local sn = sin(180 * $x);
        local cs = cos(180 * $x);
        if abs(sn) <= 1e-15 {
            psi_domain_undef = true;
            return 0;
        }
        local base = psi_pos_float(1 - $x, 0);
        res = base - 3.1415926535897932 * cs / sn;
    } else {
        res = psi_pos_float($x, n);
    }
    if not is_finite_num(res) {
        set_err "数值结果不是有限数";
        return 0;
    }
    return res;
}

# Evaluate a K.Psi node for `approx`.  Returns a Float/UN node so pole cases
# become undef; returns 0 on a genuine error (e.g. undefined variable).
func specfunc_psi_approx_node(n) {
    specfunc_psi_approx_node = 0;
    if $n == 0 or nd_kind[$n] != K.Psi { return 0; }
    local xa = nd_a[$n];
    local oa = nd_b[$n];
    if nd_kind[xa] == K.UN or nd_kind[oa] == K.UN {
        mk_undef;
        return mk_undef;
    }
    local saved_err = err;
    err = "";
    eval_expr xa;
    local xv = eval_expr;
    local xerr = err;
    if xerr != "" {
        return 0;
    }
    err = "";
    eval_expr oa;
    local ov = eval_expr;
    xerr = err;
    if xerr != "" {
        return 0;
    }
    if not is_finite_num(xv) or not is_finite_num(ov) {
        err = saved_err;
        return 0;
    }
    psi_domain_undef = false;
    local rv = specfunc_psi_float(xv, ov);
    if psi_domain_undef {
        err = saved_err;
        mk_undef;
        return mk_undef;
    }
    if err != "" {
        return 0;
    }
    err = saved_err;
    return new_float(rv);
}


# ---- complex gamma (numeric, using the same Lanczos coefficients) --------
# The real evaluator above is complemented by a direct double-precision
# complex implementation for `approx(gamma(z))` with non-real z.  The
# reflection region is handled by shifting with
#   Gamma(z) = Gamma(z+N) / (z*(z+1)*...*(z+N-1)),
# so the Lanczos series is only ever evaluated with Re(z+N) >= 0.5.

var spc_r = 0;
var spc_i = 0;
var spc_ok = true;
var spc_gok = false;
var spc_pole = false;
var spc_gr = 0;
var spc_gi = 0;

list spc_lanczos = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059, 12.507343278686905, -0.13857109526572012, 0.0000099843695780195716, 0.00000015056327351493116];

func spc_atan2(y, x) {
    local pi = 3.141592653589793;
    if $x > 0 {
        return atan($y / $x) * pi / 180;
    }
    if $x < 0 {
        if $y >= 0 {
            return atan($y / $x) * pi / 180 + pi;
        }
        return atan($y / $x) * pi / 180 - pi;
    }
    if $y > 0 { return pi / 2; }
    if $y < 0 { return 0 - pi / 2; }
    return 0;
}

proc spc_mul ar, ai, br, bi {
    spc_r = $ar * $br - $ai * $bi;
    spc_i = $ar * $bi + $ai * $br;
}

proc spc_div ar, ai, br, bi {
    local den = $br * $br + $bi * $bi;
    if den == 0 {
        spc_ok = false;
        spc_r = 0;
        spc_i = 0;
    } else {
        spc_r = ($ar * $br + $ai * $bi) / den;
        spc_i = ($ai * $br - $ar * $bi) / den;
    }
}

proc spc_ln ar, ai {
    local d = $ar * $ar + $ai * $ai;
    if d <= 0 or not is_finite_num(d) {
        spc_ok = false;
        spc_r = 0;
        spc_i = 0;
    } else {
        spc_r = 0.5 * ln(d);
        spc_i = spc_atan2($ai, $ar);
    }
}

proc spc_exp ar, ai {
    local m = antiln($ar);
    local deg = $ai * 57.29577951308232;
    spc_r = m * cos(deg);
    spc_i = m * sin(deg);
    if not is_finite_num(spc_r) or not is_finite_num(spc_i) {
        spc_ok = false;
    }
}

proc specfunc_gamma_complex zr, zi {
    spc_gok = false;
    spc_pole = false;
    spc_ok = true;
    spc_gr = 0;
    spc_gi = 0;
    if not is_finite_num($zr) or not is_finite_num($zi) {
        return 0;
    }
    if $zi == 0 and $zr <= 0 and $zr == floor($zr) {
        spc_pole = true;
        return 0;
    }
    local nshift = 0;
    if $zr < 0.5 {
        nshift = floor(0.5 - $zr) + 1;
    }
    if nshift > 10000 {
        return 0;
    }
    local xr = $zr + nshift;
    local xi = $zi;
    # A(z) = c0 + sum_{k=1..8} c_k / (z + k - 1)
    local ar = spc_lanczos[1];
    local ai = 0;
    local j = 1;
    until j > 8 or spc_ok == false {
        spc_div spc_lanczos[j + 1], 0, xr + j - 1, xi;
        if spc_ok {
            ar += spc_r;
            ai += spc_i;
        }
        j++;
    }
    if spc_ok == false { return 0; }
    local tr = xr + 6.5;
    local ti = xi;
    spc_ln tr, ti;
    if spc_ok == false { return 0; }
    local lr = spc_r;
    local li = spc_i;
    spc_mul xr - 0.5, xi, lr, li;
    local pr = spc_r - tr;
    local pi = spc_i - ti;
    spc_ln ar, ai;
    if spc_ok == false { return 0; }
    pr += spc_r + 0.91893853320467274;
    pi += spc_i;
    spc_exp pr, pi;
    if spc_ok == false { return 0; }
    local gr = spc_r;
    local gi = spc_i;
    if nshift > 0 {
        local prd_r = 1;
        local prd_i = 0;
        j = 0;
        until j >= nshift or spc_ok == false {
            spc_mul prd_r, prd_i, $zr + j, $zi;
            prd_r = spc_r;
            prd_i = spc_i;
            j++;
        }
        if spc_ok == false { return 0; }
        spc_div gr, gi, prd_r, prd_i;
        if spc_ok == false {
            if prd_r == 0 and prd_i == 0 { spc_pole = true; }
            return 0;
        }
        gr = spc_r;
        gi = spc_i;
    }
    if not is_finite_num(gr) or not is_finite_num(gi) { return 0; }
    spc_gok = true;
    spc_gr = gr;
    spc_gi = gi;
    return 1;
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
    if k == "#psi" {
        return specfunc_psi_float($x, 0);
    }
    if k == "#zeta" {
        local se = err;
        local zarg = $x;
        err = "";
        local zf = vm_alg_run(15, zarg, 0, 0);
        if err == "" and zf != 0 {
            err = se;
            return zf;
        }
        err = se;
        set_err "zeta 目前只支持实数 s > 1";
        return 0;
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

# BigFloat base-range fallback evaluator for K.Unknown special functions.
func specfunc_bf_eval(nm, bf_a) {
    bf_parts $bf_a, 1;
    local m = bf_m1;
    local ex = bf_e1;
    if m != 0 {
        until abs(m) < 10 { m = m / 10; ex++; }
        until abs(m) >= 1 { m = m * 10; ex--; }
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

var la_cx_ok = false;
var la_cx_r = 0;
var la_cx_i = 0;

proc la_eval_cx n {
    la_cx_ok = false;
    if $n != 0 {
        local se = err; err = "";
        cx_pair $n;
        if err == "" and cx_pok {
            local pr = cx_pr; local pi = cx_pi;
            err = ""; env_clear; eval_expr pr; local rv = eval_expr; local e1 = err;
            err = ""; env_clear; eval_expr pi; local iv = eval_expr; local e2 = err;
            if e1 == "" and e2 == "" and is_finite_num(rv) and is_finite_num(iv) {
                la_cx_ok = true; la_cx_r = rv; la_cx_i = iv;
            }
        }
        err = se;
    }
}

# Replace constant complex gamma nodes by their numeric value before a
# complex approximation.  This is deliberately limited to `approx`: ordinary
# `gamma(i)` keeps its symbolic form.
func specfunc_fold_gamma_leaf(ch) {
    if $ch == 0 { return 0; }
    if cx_needs($ch) == false { return 0; }
    la_eval_cx $ch;
    if la_cx_ok == false { return 0; }
    local zr = la_cx_r;
    local zi = la_cx_i;
    specfunc_gamma_complex zr, zi;
    if spc_pole {
        mk_undef;
        return mk_undef;
    }
    if spc_gok == false { return 0; }
    local rr = spc_gr;
    local ii = spc_gi;
    local rn = 0;
    if rr == 0 {
        mk_num 0, 1;
        rn = mk_num;
    } else {
        rn = new_float(rr);
    }
    if err != "" { err = ""; return 0; }
    if ii == 0 { return rn; }
    local inode = new_float(ii);
    if err != "" { err = ""; return 0; }
    return cx_build(rn, inode);
}

list sfg_val;
list sfg_node;
list sfg_state;
var sfg_sp = 0;

proc specfunc_fold_gamma_nodes root {
    specfunc_fold_gamma_nodes = 0;
    if $root == 0 or err != "" { return 0; }
    delete sfg_val;
    local i = 1;
    local base_count = node_count;
    until i > base_count { add 0 to sfg_val; i++; }
    delete sfg_node;
    delete sfg_state;
    sfg_sp = 0;
    sfg_sp++;
    add $root to sfg_node;
    add 0 to sfg_state;
    until sfg_sp == 0 or err != "" {
        local n = sfg_node[sfg_sp];
        local st = sfg_state[sfg_sp];
        sfg_sp--;
        if st == 0 {
            sfg_sp++;
            if sfg_sp > length(sfg_node) {
                add n to sfg_node;
                add 1 to sfg_state;
            } else {
                sfg_node[sfg_sp] = n;
                sfg_state[sfg_sp] = 1;
            }
            local k0 = nd_kind[n];
            if k0 == K.Add or k0 == K.Mul or k0 == K.PowE or k0 == K.Cmp {
                sfg_sp++;
                if sfg_sp > length(sfg_node) { add nd_b[n] to sfg_node; add 0 to sfg_state; }
                else { sfg_node[sfg_sp] = nd_b[n]; sfg_state[sfg_sp] = 0; }
                sfg_sp++;
                if sfg_sp > length(sfg_node) { add nd_a[n] to sfg_node; add 0 to sfg_state; }
                else { sfg_node[sfg_sp] = nd_a[n]; sfg_state[sfg_sp] = 0; }
            } elif k0 == K.Pow {
                sfg_sp++;
                if sfg_sp > length(sfg_node) { add nd_a[n] to sfg_node; add 0 to sfg_state; }
                else { sfg_node[sfg_sp] = nd_a[n]; sfg_state[sfg_sp] = 0; }
            } elif (k0 >= K.Sin and k0 <= K.Atan) or k0 == K.Sgn or k0 == K.Approx or k0 == K.Unknown {
                sfg_sp++;
                if sfg_sp > length(sfg_node) { add nd_a[n] to sfg_node; add 0 to sfg_state; }
                else { sfg_node[sfg_sp] = nd_a[n]; sfg_state[sfg_sp] = 0; }
            } elif k0 == K.Psi {
                sfg_sp++;
                if sfg_sp > length(sfg_node) { add nd_b[n] to sfg_node; add 0 to sfg_state; }
                else { sfg_node[sfg_sp] = nd_b[n]; sfg_state[sfg_sp] = 0; }
                sfg_sp++;
                if sfg_sp > length(sfg_node) { add nd_a[n] to sfg_node; add 0 to sfg_state; }
                else { sfg_node[sfg_sp] = nd_a[n]; sfg_state[sfg_sp] = 0; }
            }
        } else {
            local k = nd_kind[n];
            local r = n;
            if k == K.Add {
                mk_add sfg_val[nd_a[n]], sfg_val[nd_b[n]];
                r = mk_add;
            } elif k == K.Mul {
                mk_mul sfg_val[nd_a[n]], sfg_val[nd_b[n]];
                r = mk_mul;
            } elif k == K.Pow {
                mk_pow sfg_val[nd_a[n]], nd_num[n];
                r = mk_pow;
            } elif k == K.PowE {
                mk_pow_expr sfg_val[nd_a[n]], sfg_val[nd_b[n]];
                r = mk_pow_expr;
            } elif k == K.Cmp {
                mk_cmp sfg_val[nd_a[n]], sfg_val[nd_b[n]], nd_num[n];
                r = mk_cmp;
            } elif k == K.Unknown {
                local ch = sfg_val[nd_a[n]];
                if nd_txt[n] == "gamma" {
                    local g = specfunc_fold_gamma_leaf(ch);
                    if err == "" and g != 0 {
                        r = g;
                    } else {
                        mk_genfunc nd_txt[n], ch;
                        r = mk_genfunc;
                    }
                } else {
                    mk_genfunc nd_txt[n], ch;
                    r = mk_genfunc;
                }
            } elif k == K.Psi {
                psi_make sfg_val[nd_a[n]], sfg_val[nd_b[n]];
                r = psi_make;
            } elif (k >= K.Sin and k <= K.Atan) or k == K.Sgn or k == K.Approx {
                mk_func k, sfg_val[nd_a[n]];
                r = mk_func;
            }
            if err != "" { specfunc_fold_gamma_nodes = 0; return 0; }
            sfg_val[n] = r;
        }
    }
    if err != "" {
        specfunc_fold_gamma_nodes = 0;
    } else {
        specfunc_fold_gamma_nodes = sfg_val[$root];
    }
}

func la_cabs(n) {
    la_eval_cx $n;
    if la_cx_ok { return sqrt(la_cx_r * la_cx_r + la_cx_i * la_cx_i); }
    return -1;
}

func la_num_node(n) {
    if $n == 0 { return 0; }
    la_eval_cx $n;
    if not la_cx_ok { return $n; }
    local rv = la_cx_r; local iv = la_cx_i;
    if abs(rv) <= 1e-13 { rv = 0; }
    if abs(iv) <= 1e-13 { iv = 0; }
    local rn = 0;
    if rv == 0 { mk_num 0, 1; rn = mk_num; } else { rn = new_float(rv); }
    if iv == 0 { return rn; }
    return cx_build(rn, new_float(iv));
}

func la_eig_lt(a, b) {
    if $a == $b or nd_sig[$a] == nd_sig[$b] { return 0; }
    la_eval_cx $a; local aok = la_cx_ok; local arv = la_cx_r; local aiv = la_cx_i;
    la_eval_cx $b;
    if aok and la_cx_ok {
        if abs(arv - la_cx_r) > 1e-11 { if arv < la_cx_r { return 1; } return 0; }
        if abs(aiv - la_cx_i) > 1e-11 { if aiv < la_cx_i { return 1; } return 0; }
    }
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
            elif arena_has_float($a) or arena_has_float($b) {
                local dm = la_cabs(mk_add);
                if dm >= 0 and dm <= 1e-7 { res = 1; }
            }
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
                elif arena_has_float($c) or arena_has_float($a) {
                    local vm = la_cabs(sv);
                    if vm >= 0 and vm <= 1e-6 { res = 1; }
                }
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
    } elif $op == 23 {
        if $a == 0 {
            if (arena_has_float($b) or arena_has_float($c)) and la_cabs($b) >= 0 {
                local ok_m = 1;
                local base = la_f_base[la_depth];
                local tot = la_f_rows[la_depth] * la_f_cols[la_depth];
                local mi = 0;
                until mi >= tot or ok_m == 0 {
                    if la_cabs(la_buf[base + mi]) < 0 { ok_m = 0; }
                    mi++;
                }
                res = ok_m;
            }
        } elif $a == 1 {
            if la_cabs($b) > la_cabs($c) { res = 1; }
        } elif $a == 2 {
            local vb = la_cabs($b);
            local vc = la_cabs($c);
            if vc < 0 { vc = 0; }
            if vb >= 0 and vb <= 1e-7 * (1 + vc) { res = 1; }
        } elif $a == 3 {
            res = la_num_node($b);
        }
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
        elif nd_kind[$a] == K.Psi { psi_make $b, nd_b[$a]; res = psi_make; }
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
        } elif $a == 11 or $a == 12 {
            local vtmp = "__lps";
            if $a == 12 { vtmp = "__lpt"; }
            pr_expr $b;
            local rtxt = pr_out;
            subst_clear;
            mk_var $c;
            subst_add vtmp, mk_var;
            if subst_den_zero(rtxt) == 1 {
                mk_undef;
                res = mk_undef;
            } else {
                subst_expr $b;
                if err != "" {
                    err = "";
                    mk_undef;
                    res = mk_undef;
                } else {
                    res = la_simp(subst_expr);
                }
            }
            err = "";
        } elif $a == 13 {
            subst_clear; subst_expr $c;
            if err == "" and subst_expr != 0 {
                sign_of subst_expr;
                if sign_of == -1 { add $b to sd_raw_dens; }
            }
            err = "";
        }
        err = se;
    }
    return res;
}
