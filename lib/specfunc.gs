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

func specfunc_floor_ceil_rat(ns, ds, is_ceil) {
    return vm_laplace(14, $ns, $ds, $is_ceil);
}

list sfc_stk;

# Verified floor/ceil on a variable-free real constant expression u.
func specfunc_floor_ceil_const(u, is_ceil) {
    local cur_u = $u;
    if cur_u == 0 { return 0; }
    if rs_active == 0 and (cx_has_i(cur_u) or cx_needs(cur_u)) {
        local se_cx = err;
        err = "";
        local un_cx = cx_normalize(cur_u);
        if err == "" and un_cx != 0 and not cx_has_i(un_cx) and not cx_needs(un_cx) {
            cur_u = un_cx;
        }
        err = se_cx;
    }
    if is_int_node(cur_u) { return cur_u; }
    if is_zero(cur_u) {
        mk_num 0, 1;
        return mk_num;
    }
    if nd_kind[cur_u] == K.Num {
        return specfunc_floor_ceil_rat(int_str(nd_num[cur_u]), int_str(nd_den[cur_u]), $is_ceil);
    }
    if is_bigfrac(cur_u) {
        bigfrac_text cur_u;
        local bf = bigfrac_text;
        local sl = find_char(bf, "/");
        if sl > 0 {
            return specfunc_floor_ceil_rat(substr(bf, 1, sl - 1), substr(bf, sl + 1, length(bf)), $is_ceil);
        }
        return int_str_node(bf);
    }
    if nd_kind[cur_u] == K.Float or nd_kind[cur_u] == K.BigFloat {
        cmp_float_to_rat cur_u;
        if cmp_rok {
            return specfunc_floor_ceil_rat(cmp_rn, cmp_rd, $is_ceil);
        }
    }
    if not cx_is_const_real(cur_u) or cx_has_i(cur_u) { return 0; }
    local se = err;
    err = "";
    env_clear;
    eval_expr cur_u;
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
        add cand to sfc_stk; add step to sfc_stk; add lo_n to sfc_stk; add hi_n to sfc_stk; add cur_u to sfc_stk;
        local c_lo = as_cmp_nodes(lo_n, cur_u);
        cur_u = sfc_stk[length(sfc_stk)];
        hi_n = sfc_stk[length(sfc_stk) - 1];
        add c_lo to sfc_stk;
        local c_hi = as_cmp_nodes(cur_u, hi_n);
        c_lo = sfc_stk[length(sfc_stk)]; delete sfc_stk[length(sfc_stk)];
        cur_u = sfc_stk[length(sfc_stk)]; delete sfc_stk[length(sfc_stk)];
        hi_n = sfc_stk[length(sfc_stk)]; delete sfc_stk[length(sfc_stk)];
        lo_n = sfc_stk[length(sfc_stk)]; delete sfc_stk[length(sfc_stk)];
        step = sfc_stk[length(sfc_stk)]; delete sfc_stk[length(sfc_stk)];
        cand = sfc_stk[length(sfc_stk)]; delete sfc_stk[length(sfc_stk)];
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

func specfunc_is_nonpos_int(id) {
    if $id == 0 { return false; }
    if is_int_node($id) {
        if is_big($id) {
            local bt = bi_norm(nd_txt[$id]);
            return bt == "0" or bt[1] == "-";
        }
        return nd_num[$id] <= 0;
    }
    local k = nd_kind[$id];
    if k == K.Float {
        local fv = nd_num[$id];
        return is_finite_num(fv) and fv <= 0 and fv == floor(fv);
    }
    if k == K.BigFloat {
        if nd_num[$id] > 0 { return false; }
        if nd_num[$id] == 0 { return true; }
        bf_parts $id, 1;
        if not is_finite_num(bf_m1) or bf_m1 > 0 { return false; }
        if bf_m1 == 0 { return true; }
        ap_float_to_frac bf_m1;
        return cmp_bi_signed(bf_es1, int_str(length(ap_fd_str) - 1)) >= 0;
    }
    return false;
}

func specfunc_is_one_const(id) {
    if $id == 0 { return false; }
    local k = nd_kind[$id];
    if k == K.Num { return nd_num[$id] == 1 and nd_den[$id] == 1; }
    if k == K.Float { return nd_num[$id] == 1; }
    if k == K.BigFloat {
        bf_parts $id, 1;
        return bf_m1 == 1 and bf_es1 == "0";
    }
    return false;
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
    } elif (($nm == "gamma" or $nm == "psi") and specfunc_is_nonpos_int($ch)) or ($nm == "zeta" and specfunc_is_one_const($ch)) {
        mk_undef;
        specfunc_make = mk_undef;
    } elif nd_kind[$ch] == K.Unknown and (($nm == "asinh" and nd_txt[$ch] == "sinh") or ($nm == "acosh" and nd_txt[$ch] == "cosh") or ($nm == "atanh" and nd_txt[$ch] == "tanh")) {
        local u_in = nd_a[$ch];
        if (cx_is_const_real(u_in) and not cx_has_i(u_in) and not cx_needs(u_in)) or as_expr_is_real(u_in) {
            local se_sm1 = err;
            specfunc_make = vm_ineq(26, $nm, $ch);
            if err == "" { err = se_sm1; }
        } else {
            specfunc_raw $nm, $ch;
            specfunc_make = specfunc_raw;
        }
    } else {
        local se_sm = err;
        specfunc_make = vm_ineq(26, $nm, $ch);
        if err == "" { err = se_sm; }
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
    local se_pm = err;
    local nx_pm = num_coerce($x);
    local nn_pm = num_coerce($n);
    if nd_kind[nx_pm] == K.BigFloat and specfunc_is_nonpos_int(nx_pm) {
        mk_num 1, 1;
        local chk_pm = vm_ineq(23, mk_num, nn_pm);
        if err != "" { return 0; }
        mk_undef;
        psi_make = mk_undef;
        err = se_pm;
        return 0;
    }
    psi_make = vm_ineq(23, nx_pm, nn_pm);
    if err == "" { err = se_pm; }
}

# Bernoulli numbers B_2 .. B_16 used by the polygamma asymptotic series.
list psi_b2k = [0.16666666666666666, -0.03333333333333333, 0.023809523809523808, -0.03333333333333333, 0.07575757575757576, -0.2531135531135531, 1.1666666666666667, -7.092156862745098];
var psi_domain_undef = false;

func specfunc_psi_float(x, nv) {
    local se = err;
    psi_domain_undef = false;
    local rv = vm_alg_run(18, $x, $nv, 0);
    if err != "" { return 0; }
    err = se;
    return rv;
}

func specfunc_psi_approx_node(n) {
    if $n == 0 or nd_kind[$n] != K.Psi { return 0; }
    local se = err;
    local r = vm_ineq(24, $n, 0);
    if r > 0 { err = se; return r; }
    if ("#" & err) == "#Psi 的阶数必须是非负整数" or ("#" & err) == "#Psi 的阶数过大" {
        return 0;
    }
    err = se;
    return $n;
}


# ---- complex gamma (numeric, using the same Lanczos coefficients) --------
# The real evaluator above is complemented by a direct double-precision
# complex implementation for `approx(gamma(z))` with non-real z.  The
# reflection region is handled by shifting with
#   Gamma(z) = Gamma(z+N) / (z*(z+1)*...*(z+N-1)),
# so the Lanczos series is only ever evaluated with Re(z+N) >= 0.5.

var spc_gok = false;
var spc_pole = false;
var spc_gr = 0;
var spc_gi = 0;

list spc_lanczos = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059, 12.507343278686905, -0.13857109526572012, 0.0000099843695780195716, 0.00000015056327351493116];

proc specfunc_gamma_complex zr, zi {
    spc_gok = false;
    spc_pole = false;
    spc_gr = 0;
    spc_gi = 0;
    local se = err;
    local dummy = vm_alg_run(19, $zr, $zi, 0);
    if ("#" & err) != "#表达式过大" { err = se; }
}

func specfunc_eval_float(nm, x) {
    local se = err;
    local rv = vm_alg_run(21, $nm, $x, 0);
    if err != "" { return 0; }
    err = se;
    return rv;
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
    vm_hasexplog $root;
    if vm_hasexplog == 0 { return 0; }
    return vm_laplace(5, $root, 0, 0);
}

func specfunc_try_hyp_exp_any(root) {
    if $root == 0 or nd_kind[$root] != K.Add { return 0; }
    vm_hasexplog $root;
    if vm_hasexplog == 0 { return 0; }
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
    if simp_core_busy { return sp_rsimp($x); }
    local se = err;
    err = "";
    local s_ex = simp_exact;
    simp_core_busy = true;
    simplify_ast_core $x, false;
    simp_core_busy = false;
    simp_exact = s_ex;
    if ("#" & err) == "#表达式过大" { return 0; }
    err = se;
    if simplify_ast_core != 0 { return simplify_ast_core; }
    return $x;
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
    if $ch == 0 or cx_needs($ch) == false { return 0; }
    local se = err;
    local r = vm_ineq(25, $ch, 0);
    err = se;
    return r;
}

proc specfunc_fold_gamma_nodes root {
    if $root == 0 or err != "" {
        specfunc_fold_gamma_nodes = 0;
    } else {
        specfunc_fold_gamma_nodes = vm_alg_run(20, $root, 0, 0);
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
    if $op == 1 {
        return la_push_matrix($a, $b, $c);
    } elif $op == 2 {
        la_pop_matrix;
        return 1;
    } elif $op == 3 {
        if $a == 0 { return la_f_rows[la_depth]; }
        return la_f_cols[la_depth];
    } elif $op == 4 {
        local cols = la_f_cols[la_depth];
        return la_buf[la_f_base[la_depth] + ($a - 1) * cols + $b - 1];
    } elif $op == 5 {
        local cols = la_f_cols[la_depth];
        la_buf[la_f_base[la_depth] + ($a - 1) * cols + $b - 1] = $c;
        return $c;
    } elif $op == 8 {
        return la_simp($a);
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
        return ctb_out;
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
        return $a;
    } elif $op == 12 {
        delete la_vec_buf;
        mk_num 0, 1;
        local z = mk_num;
        local i = 1;
        until i > $a {
            add z to la_vec_buf;
            i++;
        }
        return 1;
    } elif $op == 13 {
        la_vec_buf[$a] = $b;
        return $b;
    } elif $op == 14 {
        ctb_begin K.Vec;
        local i = 1;
        until i > $a {
            ctb_add la_vec_buf[i];
            i++;
        }
        ctb_end;
        return ctb_out;
    } elif $op == 15 {
        if $a == 1 { ctb_begin K.List; return 1; }
        elif $a == 2 { ctb_add $b; return 1; }
        elif $a == 3 { ctb_end; return ctb_out; }
        elif $a == 4 { return container_count($b); }
        elif $a == 5 { return container_item($b, $c); }
        return 0;
    } elif $op == 16 {
        if $a == 1 { set_err "矩阵不可逆"; }
        return 0;
    } elif $op == 17 {
        local d2 = la_depth - 1;
        local cols = la_f_cols[d2];
        la_buf[la_f_base[d2] + ($a - 1) * cols + $b - 1] = $c;
        return $c;
    } elif $op == 18 {
        local off = 1;
        if $c >= 2 { off = $c; }
        local d2 = la_depth - off;
        local cols = la_f_cols[d2];
        return la_buf[la_f_base[d2] + ($a - 1) * cols + $b - 1];
    } elif $op == 19 {
        if $c == 0 {
            mk_neg $b;
            mk_add $a, mk_neg;
            local df19 = mk_add;
            if is_zero_strong(df19) { return 1; }
            if arena_has_float($a) or arena_has_float($b) {
                local dm = la_cabs(df19);
                local ma19 = la_cabs($a);
                local mb19 = la_cabs($b);
                local mx19 = ma19;
                if mb19 > mx19 { mx19 = mb19; }
                if dm >= 0 and (mx19 <= 1e-14 or dm <= 2e-6 * mx19) { return 1; }
            }
            return 0;
        }
        return la_eig_lt($a, $b);
    } elif $op == 20 {
        # Differentiate $a wrt var $b once ($c == 0) or test if $a($b = $c) is zero ($c != 0)
        if $c == 0 {
            diff_expr $a, $b;
            return la_simp(diff_expr);
        }
        local se20 = err;
        err = "";
        subst_clear;
        subst_add $b, $c;
        subst_expr $a;
        local sv = subst_expr;
        if err == "" and sv != 0 {
            local cv = cx_normalize(la_simp(sv));
            if err == "" and cv != 0 { sv = cv; } else { err = ""; }
            if is_zero_strong(sv) { err = se20; return 1; }
            if arena_has_float($c) or arena_has_float($a) {
                local vm = la_cabs(sv);
                local scale20 = ig_lo0;
                if scale20 <= 0 { scale20 = 1; }
                if vm >= 0 and vm <= 1e-5 * scale20 { err = se20; return 1; }
            }
        }
        err = se20;
        return 0;
    } elif $op == 21 {
        err = "";
        return 1;
    } elif $op == 22 {
        local cur = sp_expsimp($a);
        local cr = cx_normalize(cur);
        if err == "" and cr != 0 { cur = cr; } else { err = ""; }
        return cur;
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
                return ok_m;
            }
            return 0;
        } elif $a == 1 {
            if la_cabs($b) > la_cabs($c) { return 1; }
            return 0;
        } elif $a == 2 {
            local vb = la_cabs($b);
            local vc = la_cabs($c);
            if vc <= 0 {
                if vb == 0 { return 1; }
                return 0;
            }
            if vb >= 0 and vb <= 1e-9 * vc { return 1; }
            return 0;
        } elif $a == 3 {
            return la_num_node($b);
        } elif $a == 4 {
            local d23 = la_cabs($b);
            if d23 < 0 { d23 = 0; }
            return d23;
        } elif $a == 5 {
            ig_lo0 = $b;
            return 1;
        }
        return 0;
    }
    return 0;
}

# ---- Polynomial / Rational / Laplace Native Bridge (sp_op) ---------------

func sp_op(op, a, b, c) {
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
        return specfunc_make;
    } elif $op == 2 {
        local cur = $a;
        local k = 1;
        until k > $c or err != "" {
            diff_expr cur, $b;
            if err == "" { cur = la_simp(diff_expr); }
            k++;
        }
        return cur;
    } elif $op == 3 {
        subst_clear;
        subst_add $b, $c;
        subst_expr $a;
        if err == "" { return la_simp(subst_expr); }
        return 0;
    } elif $op == 4 {
        return vm_laplace(3, $a, $b, $c);
    } elif $op == 5 {
        return vm_laplace(4, $a, $b, $c);
    } elif $op == 6 {
        local se6 = err;
        err = "";
        poly_reset;
        local fr = factor_run($a, $b, 1);
        if err != "" or fr == 0 { fr = $a; }
        err = se6;
        return fr;
    } elif $op == 7 {
        mk_func K.Sqrt, la_simp($a);
        local sr = la_simp(mk_func);
        if sr != 0 and nd_kind[sr] == K.Abs { sr = nd_a[sr]; }
        elif sr != 0 and nd_kind[sr] == K.Mul {
            if nd_kind[nd_a[sr]] == K.Abs { mk_mul nd_a[nd_a[sr]], nd_b[sr]; sr = mk_mul; }
            elif nd_kind[nd_b[sr]] == K.Abs { mk_mul nd_a[sr], nd_a[nd_b[sr]]; sr = mk_mul; }
        }
        return sr;
    } elif $op == 8 {
        if $a == 1 { set_err "laplace 暂不支持该表达式"; }
        elif $a == 2 { set_err "ilaplace 需要真分式"; }
        elif $a == 3 { set_err "ilaplace 暂不支持该表达式"; }
        return 0;
    } elif $op == 9 {
        if is_const_node_in($a, $b) { return 1; }
        return 0;
    } elif $op == 10 {
        local se10 = err;
        err = "";
        local r10 = sp_expsimp($a);
        err = se10;
        return r10;
    } elif $op == 11 {
        return la_simp($a);
    } elif $op == 13 {
        if $c == 1 { specfunc_raw "floor", $b; return specfunc_raw; }
        elif $c == 2 { specfunc_raw "ceil", $b; return specfunc_raw; }
        elif nd_kind[$a] == K.Unknown { mk_genfunc nd_txt[$a], $b; return mk_genfunc; }
        elif nd_kind[$a] == K.Psi {
            local pb13 = nd_b[$a];
            if $c != 0 { pb13 = $c; }
            psi_make $b, pb13;
            return psi_make;
        }
        mk_func nd_kind[$a], $b;
        return mk_func;
    } elif $op == 14 {
        local se14 = err;
        err = "";
        if $b <= 1 {
            local cur = $a;
            combine_fractions cur;
            if err == "" and combine_fractions != 0 { cur = combine_fractions; } else { err = ""; }
            if $b == 0 {
                local r14a = sp_rsimp(cur);
                err = se14;
                return r14a;
            }
            cur = sp_expsimp(cur);
            combine_powers cur;
            if err == "" and combine_powers != 0 { cur = combine_powers; } else { err = ""; }
            local r14b = sp_rsimp(cur);
            err = se14;
            return r14b;
        } elif $b == 2 {
            err = se14;
            if nd_kind[$a] == K.Unknown {
                local nm = "#" & nd_txt[$a];
                if nm == "#sinh" { return 1; }
                elif nm == "#cosh" { return 2; }
                elif nm == "#tanh" { return 3; }
                elif nm == "#factorial" { return 7; }
            }
            return 0;
        } elif $b == 4 {
            local r14p = as_int_parity($a);
            err = se14;
            return r14p;
        } elif $b == 5 {
            local r14f = specfunc_floor_ceil_const($a, $c);
            err = se14;
            return r14f;
        } elif $b == 6 {
            err = se14;
            local ak = nd_kind[$a];
            if ak == K.Num {
                if nd_den[$a] == 1 {
                    if nd_num[$a] % 2 == 0 { return 2; }
                    return 3;
                }
                return 0;
            } elif is_big($a) {
                local bt = bi_norm(nd_txt[$a]);
                if length(bt) > 0 {
                    local lc = bt[length(bt)];
                    if lc == "0" or lc == "2" or lc == "4" or lc == "6" or lc == "8" { return 2; }
                    return 3;
                }
                return 0;
            } elif ak == K.Var {
                local idx = as_find_var(nd_txt[$a]);
                if idx > 0 and as_dom[idx] >= 1 { return as_dom[idx]; }
                return 0;
            } elif ak == K.Unknown {
                local fnm = "#" & nd_txt[$a];
                if fnm == "#floor" or fnm == "#ceil" or fnm == "#factorial" { return 1; }
            }
            return 0;
        } elif $b == 7 {
            err = se14;
            if is_big($a) { return 1; }
            local idx7 = as_find_var(nd_txt[$a]);
            if idx7 > 0 and as_dom[idx7] >= 0 { return 1; }
            return 0;
        } elif $b == 8 {
            err = se14;
            if is_big($a) { return 1; }
            return 0;
        } elif $b == 9 {
            if cx_is_const_real($a) and cx_is_const_real($c) {
                local sg = cx_real_sign($a);
                err = se14;
                if sg == 1 { return 1; }
                elif sg == -1 { return 2; }
                return 0;
            }
            err = se14;
            return 0;
        }
        err = se14;
        return 0;
    } elif $op == 15 {
        local se15 = err;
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
            err = se15;
            return r;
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
            local r15t = sp_rsimp(tr);
            err = se15;
            return r15t;
        } elif $a == 3 {
            err = se15;
            if is_container($b) { return 1; }
            return 0;
        } elif $a == 4 {
            local ok4 = (cx_is_const_real($b) and not cx_has_i($b));
            err = se15;
            if ok4 { return 1; }
            return 0;
        } elif $a == 5 {
            mk_undef;
            err = se15;
            return mk_undef;
        } elif $a == 6 {
            if $b == 1 {
                local r15b = as_add_bound("__dflim", 1, "1");
                err = se15;
                return r15b;
            }
            as_forget_var "__dflim";
            err = se15;
            return 1;
        } elif $a == 7 {
            sx_alpha = $b;
            sx_beta = $c;
            err = se15;
            return 1;
        } elif $a == 8 {
            err = se15;
            if $b == 0 {
                if $c > length(dc_visited) {
                    until length(dc_visited) >= $c { add 0 to dc_visited; }
                }
                if dc_visited[$c] != 0 { return 1; }
                dc_visited[$c] = 1;
                return 0;
            } elif $b == 1 { df_has_dep_sing = true; add $c to df_dens; return 1; }
            elif $b == 2 { df_has_dep_sing = true; add $c to df_logs; return 1; }
            elif $b == 3 {
                df_has_dep_sing = true;
                add $c to df_tans;
                add $c to df_cos_dens;
                mk_func K.Cos, $c;
                add mk_func to df_dens;
                err = se15;
                return 1;
            } elif $b == 4 { add $c to df_cos_dens; return 1; }
            elif $b == 5 { add $c to df_sin_dens; return 1; }
            elif $b == 6 { add $c to df_trig_dens; return 1; }
            return 0;
        } elif $a == 9 {
            err = se15;
            if $b == 0 { delete sx_pvars; return 0; }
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
                return length(sx_pvars);
            }
            return length(sx_pvars);
        } elif $a == 10 {
            diff_expr $b, $c;
            local r15d = 0;
            if err == "" {
                rules_simplify diff_expr;
                if err == "" { r15d = rules_simplify; }
            }
            err = se15;
            return r15d;
        } elif $a == 11 or $a == 12 {
            local vtmp = "__lps";
            if $a == 12 { vtmp = "__lpt"; }
            pr_expr $b;
            local rtxt = pr_out;
            subst_clear;
            mk_var $c;
            subst_add vtmp, mk_var;
            local r15s = 0;
            if subst_den_zero(rtxt) == 1 {
                mk_undef;
                r15s = mk_undef;
            } else {
                subst_expr $b;
                if err != "" {
                    err = "";
                    mk_undef;
                    r15s = mk_undef;
                } else {
                    r15s = la_simp(subst_expr);
                }
            }
            err = se15;
            return r15s;
        } elif $a == 13 {
            subst_clear; subst_expr $c;
            if err == "" and subst_expr != 0 {
                sign_of subst_expr;
                if sign_of == -1 { add $b to sd_raw_dens; }
            }
            err = se15;
            return 0;
        }
        err = se15;
        return 0;
    } elif $op == 16 {
        if $a == 0 {
            if err != "" { return 1; }
            return 0;
        } elif $a == 1 {
            local ha = nd_a[$b];
            if ha != 0 and nd_kind[ha] == K.Var and length(nd_txt[ha]) >= 3 and substr(nd_txt[ha], 1, 3) == "__h" and nd_num[ha] > 0 and nd_num[ha] <= length(hold_raw_txt) {
                local etxt = apply_defs_scoped(hold_raw_txt[nd_num[ha]], "");
                if err != "" { return 0; }
                expand_nested_text etxt;
                if err != "" { return 0; }
                return eval_expanded_to_node(expand_nested_text);
            }
            return ha;
        } elif $a == 2 {
            local ch2 = nd_a[$b];
            if ch2 != 0 and nd_kind[ch2] == K.Var and not is_big(ch2) {
                local apint0 = approx_integral_inner("approx(" & nd_txt[ch2] & ")");
                if apint0 != 0 {
                    local gk_n = approx_integral_eval_node(apint0);
                    if err == "" and gk_n != 0 { return gk_n; }
                    return $b;
                }
            }
            if length(hold_raw_txt) > 0 {
                local uw2 = eval_unwrap_hold(ch2);
                if err != "" { return 0; }
                if uw2 != 0 and uw2 != ch2 {
                    new_func_raw K.Approx, uw2;
                    return new_func_raw;
                }
            }
            return $b;
        } elif $a == 3 {
            local k3 = nd_kind[$b];
            if k3 == K.Pow { mk_pow $c, nd_num[$b]; return mk_pow; }
            if k3 == K.Unknown { mk_genfunc nd_txt[$b], $c; return mk_genfunc; }
            mk_func k3, $c;
            return mk_func;
        } elif $a == 4 {
            local k4 = nd_kind[$b];
            if k4 == K.Cmp { mk_cmp $c, iq_upd_val, nd_num[$b]; return mk_cmp; }
            if k4 == K.PowE { mk_pow_expr $c, iq_upd_val; return mk_pow_expr; }
            psi_make $c, iq_upd_val;
            return psi_make;
        } elif $a == 5 {
            ctb_begin nd_kind[$b];
            return 1;
        } elif $a == 6 {
            set_err "嵌套过深";
            return 0;
        } elif $a == 7 {
            if ctb_depth > 0 { ctb_depth--; }
            return 0;
        } elif $a == 8 {
            mk_cmp $b, iq_upd_val, $c;
            return mk_cmp;
        }
        return 0;
    } elif $op == 17 {
        if $a == 1 {
            if $b == 0 { return df_an; }
            if $b == 2 { return df_last_integrand; }
            if $b == 3 { return df_last_antideriv; }
            return df_bn;
        } elif $a == 2 {
            df_bnd_ok = false;
            env_clear;
            err = "";
            eval_expr $b;
            local ev2 = eval_expr;
            if err == "" and defint_finite(ev2) { df_bnd_ok = true; } else { ev2 = 0; }
            err = "";
            env_clear;
            return ev2;
        } elif $a == 3 {
            if $b == 0 { if df_bnd_ok { return 1; } return 0; }
            if $b == 1 { df_cur_vname = $c; integ_depth = 0; lim_vname = norm_ident($c); err = ""; return 1; }
            if $b == 2 {
                integ_depth = 0;
                if ("#" & err) == "#表达式过大" { return -1; }
                if err != "" { err = ""; return 0; }
                return 1;
            }
            if ("#" & nd_sig[df_an]) == ("#" & nd_sig[df_bn]) { return 1; }
            return 0;
        } elif $a == 4 {
            if defint_eval_value_at($b, df_cur_vname, $c) { return 1; }
            return 0;
        } elif $a == 5 {
            if $b == 0 { return length(df_dens) + length(df_logs); }
            if $b == -1 { if length(df_cos_dens) > 0 or length(df_sin_dens) > 0 or length(df_trig_dens) > 0 { return 1; } return 0; }
            if $b == -2 {
                if df_has_dep_sing {
                    if length(df_cos_dens) == 0 and length(df_sin_dens) == 0 and length(df_trig_dens) == 0 and df_an != 0 and df_bn != 0 and nd_kind[df_an] != K.Inf and nd_kind[df_bn] != K.Inf {
                        local ok_ep = 1;
                        local di5 = 1;
                        until di5 > length(df_dens) or ok_ep == 0 {
                            if vm_laplace(15, df_dens[di5], 2, df_cur_vname) == 0 { ok_ep = 0; }
                            di5++;
                        }
                        di5 = 1;
                        until di5 > length(df_logs) or ok_ep == 0 {
                            if vm_laplace(15, df_logs[di5], 2, df_cur_vname) == 0 { ok_ep = 0; }
                            di5++;
                        }
                        if ok_ep == 1 {
                            if vm_alg_run(74, 2, df_an, df_bn) == 1 { return 0; }
                        }
                    }
                    return 1;
                }
                return 0;
            }
            local tn5 = 0;
            if $b <= length(df_dens) { tn5 = df_dens[$b]; }
            else { tn5 = df_logs[$b - length(df_dens)]; }
            poly_reset;
            solve_reset;
            solve_all = $c;
            solve_add_eq tn5;
            solve_add_var df_cur_vname;
            err = "";
            local r5 = vm_solve();
            solve_all = 0;
            if ("#" & err) != "#表达式过大" { err = ""; }
            env_clear;
            return r5;
        } elif $a == 6 {
            if $b == 0 { solve_all = 0; if ("#" & err) != "#表达式过大" { err = ""; } env_clear; return 1; }
            if $b == 1 { df_anti_root = $c; defint_collect_singular iq_upd_val, df_cur_vname; if ("#" & err) != "#表达式过大" { err = ""; } return 1; }
            as_forget_var "__dflim";
            if ("#" & err) != "#表达式过大" { err = ""; }
            env_clear;
            return 1;
        } elif $a == 7 {
            if $c == 999999 { return ild_has_var($b, "_k"); }
            subst_clear;
            mk_num $c, 1;
            subst_add "_k", mk_num;
            subst_expr $b;
            local ks7 = subst_expr;
            err = "";
            if ks7 != 0 and iq_upd_val == 1 {
                rules_simplify ks7;
                if err == "" and rules_simplify != 0 { ks7 = rules_simplify; } else { err = ""; }
            }
            return ks7;
        } elif $a == 8 {
            if $b == 0 { ig_lo0 = $c; }
            elif $b == 1 { ig_hi0 = $c; }
            elif $b == 2 { ig_ta = $c; }
            else { ig_tb = $c; }
            return 1;
        } elif $a == 9 {
            if $b == 0 { delete df_sp_nodes; delete df_sp_vals; return 0; }
            if $b == -1 { return df_sp_nodes[$c]; }
            if $b == -2 { return df_sp_vals[$c]; }
            if $b == -3 { return length(df_sp_nodes); }
            defint_add_split $b, $c, ig_lo0, ig_hi0;
            return length(df_sp_nodes);
        } elif $a == 10 {
            pr_expr $b;
            local ptxt10 = "oo";
            if $c < 0 { ptxt10 = "-oo"; }
            local sv_v10 = df_cur_vname;
            local lr10 = limit_build_node(pr_out, sv_v10, ptxt10);
            df_cur_vname = sv_v10;
            if ("#" & err) != "#表达式过大" { err = ""; } else { return 0; }
            return lr10;
        } elif $a == 11 {
            subst_clear;
            subst_add df_cur_vname, $c;
            subst_expr $b;
            if err != "" { if ("#" & err) != "#表达式过大" { err = ""; } return 0; }
            local r11 = subst_expr;
            if r11 != 0 {
                rules_simplify r11;
                if err == "" and rules_simplify != 0 { r11 = rules_simplify; }
                elif ("#" & err) != "#表达式过大" { err = ""; }
            }
            return r11;
        } elif $a == 12 {
            if $c == 0 {
                local fth12 = trig_half_tidy($b);
                if ("#" & err) != "#表达式过大" { err = ""; }
                if fth12 != 0 { return fth12; }
                return $b;
            }
            rules_simplify $b;
            local rs12 = $b;
            if err == "" and rules_simplify != 0 { rs12 = rules_simplify; }
            if ("#" & err) != "#表达式过大" { err = ""; }
            return rs12;
        } elif $a == 13 {
            return floor($b);
        } elif $a == 14 {
            df_last_integrand = $b;
            local r14i = vm_integrate($b, $c);
            df_last_antideriv = r14i;
            if ("#" & err) == "#表达式过大" { return -1; }
            if err != "" { err = ""; return 0; }
            return r14i;
        } elif $a == 15 {
            local r15l = vm_laplace($b, iq_upd_val, df_cur_vname, $c);
            if ("#" & err) != "#表达式过大" { err = ""; }
            env_clear;
            return r15l;
        } elif $a == 16 {
            return udi_diff_node($b, $c);
        } elif $a == 17 {
            return udi_subst_leaf($b);
        }
        return 0;
    } elif $op == 18 {
        if $a == 1 { return defint_txt_inf_sgn(args[$b]); }
        elif $a == 2 { return defint_eval_bound(args[$b]); }
        elif $a == 3 { df_cur_vname = $c; df_bnd_ok = false; return vm_alg_run(27, $b, iq_upd_val, $c); }
        elif $a == 4 { local dr4 = defint_node($b, $c, args[3], args[4]); err = ""; if defint_ok { return dr4; } return 0; }
        elif $a == 5 {
            if $b == 1 { ap_int_node = $c; pr_expr $c; cas_result = pr_out; return 1; }
            if $b == 2 {
                local v5 = $c;
                if abs(v5) < 100000000000000 and abs(v5 - round(v5)) <= 0.0000000001 * abs(v5) + 0.000000000005 { v5 = round(v5); }
                local fl5 = new_float(v5);
                if err == "" and fl5 != 0 { ap_int_node = fl5; pr_expr fl5; cas_result = pr_out; return 1; }
                return 0;
            }
            err = "";
            cas_result = "approx(integrate(" & api_render_arg(args[1]) & ", " & $c & ", " & api_render_arg(args[3]) & ", " & api_render_arg(args[4]) & "))";
            return 1;
        } elif $a == 6 {
            if is_int_node($b) { return 1; }
            return 0;
        } elif $a == 7 {
            if $c == 0 {
                local t7 = int_text($b);
                if length(t7) > 0 and t7[1] == "-" { t7 = substr(t7, 2, length(t7)); }
                return int_str_node(t7);
            }
            if $c == 1 { bi_gcd_str int_text($b), int_text(iq_upd_val); return int_str_node(bi_gcd_str); }
            bi_lcm_str int_text($b), int_text(iq_upd_val);
            return int_str_node(bi_lcm_str);
        } elif $a == 8 {
            poly_reset; collect_vars_ast $b; poly_from_ast $b;
            if err == "" and poly_from_ast != 0 and poly_ok {
                poly_monic poly_from_ast;
                if err == "" and poly_ok and poly_monic != 0 {
                    poly_to_ast poly_monic;
                    if err == "" and poly_to_ast != 0 {
                        rules_simplify poly_to_ast;
                        if err == "" and rules_simplify != 0 { return rules_simplify; }
                    }
                }
            }
            err = "";
            return 0;
        } elif $a == 9 {
            ng_setup $b, $c;
            return ng_nv;
        } elif $a == 10 {
            if $c == 0 { local gx10 = ng_gcd_exact_ast($b, iq_upd_val); if ("#" & err) != "#表达式过大" { err = ""; } if $b == 0 { return 0; } return gx10; }
            if $c == 1 {
                ng_monomial_lcm $b, iq_upd_val;
                if ng_monomial_lcm != 0 { rules_simplify ng_monomial_lcm; if err != "" { return 0; } return rules_simplify; }
                if not ng_ok { return -1; }
                return 0;
            }
            if $c == 2 {
                ng_div_roots $b, iq_upd_val;
                if err == "" and ng_div_roots != 0 { rules_simplify ng_div_roots; if err == "" { return rules_simplify; } }
                err = "";
                return 0;
            }
            err = "";
            ng_setup $b, iq_upd_val;
            ng_run 2;
            if not ng_ok { return -1; }
            ng_build_ast;
            rules_simplify ng_build_ast;
            if err != "" { return 0; }
            return rules_simplify;
        } elif $a == 11 {
            bp_begin $b, iq_upd_val;
            if not bp_ok { return -1; }
            bp_dgy = bp_ay;
            if bp_by < bp_dgy { bp_dgy = bp_by; }
            bp_gcd_q;
            if not bp_ok { return -2; }
            if $c == 0 {
                bp_matrix_to_ast 2;
                rules_simplify bp_matrix_to_ast;
                if err != "" { return 0; }
                return rules_simplify;
            }
            bp_q_mul;
            bp_q_div 1;
            if not bp_ok { return -3; }
            bp_q_monic;
            bp_q_to_ast;
            rules_simplify bp_q_to_ast;
            if err != "" { return 0; }
            return rules_simplify;
        } elif $a == 12 {
            if $b == 1 { set_err "n 元 gcd 规模超限"; }
            elif $b == 2 { set_err "gcd 只支持多项式"; }
            elif $b == 3 { set_err "modular gcd 失败"; }
            elif $b == 4 { set_err "n 元 lcm 规模超限"; }
            elif $b == 5 { set_err "n 元 lcm 失败"; }
            elif $b == 6 { set_err "lcm 只支持多项式"; }
            else { set_err "lcm 除法失败"; }
            return 0;
        } elif $a == 13 {
            if $c == 1 { tt_apply $b, iq_upd_val; if err != "" or tt_apply == 0 { return 0; } if iq_upd_val == 7 and tt_fast_even { return 0 - tt_apply; } return tt_apply; }
            if $c == 2 { trig_simplify $b; if err == "" and trig_simplify != 0 { return trig_simplify; } return $b; }
            if $c == 3 { expand_expr $b; if err == "" and expand_expr != 0 { return expand_expr; } return $b; }
            if $c == 4 { if tt_has_sym_den($b) { return 1; } return 0; }
            if $c == 5 { combine_fractions $b; if err == "" and combine_fractions != 0 { return combine_fractions; } return $b; }
            rules_simplify $b;
            if err != "" { return 0; }
            if rules_simplify != 0 { return rules_simplify; }
            return $b;
        } elif $a == 14 {
            if $b == 1 {
                mk_var df_cur_vname; mk_neg mk_var;
                subst_clear; subst_add df_cur_vname, mk_neg; subst_expr $c;
                if err != "" { return 0; }
                return subst_expr;
            }
            if $b == 2 { limit_inf_expr $c, df_cur_vname; if err != "" { err = ""; return 0; } return limit_inf_expr; }
            if $b == 3 { vm_gruntz $c, df_cur_vname; return vm_gruntz; }
            if $b == 4 { local sr14 = series_inf_limit($c, df_cur_vname); if sinf_ok { return sr14; } return 0; }
            if $b == 5 { set_err "无穷极限暂不支持该形式"; return 0; }
            limit_expr $c, df_cur_vname, df_an;
            if err != "" or not limit_ok { if err == "" { set_err "极限无法求值"; } return 0; }
            return limit_expr;
        } elif $a == 15 {
            local nl15 = find_char($c, "\n");
            local ga2 = substr($c, 1, nl15 - 1);
            local ga3 = substr($c, nl15 + 1, length($c));
            local otxt = ""; local vtxt = "";
            if $b == 2 {
                local t2g = norm_ident(trim(ga2));
                if t2g == "lex" or t2g == "grevlex" or t2g == "grlex" { otxt = t2g; } else { vtxt = ga2; }
            } elif $b == 3 { vtxt = ga2; otxt = norm_ident(trim(ga3)); }
            local ordg = 1;
            if otxt != "" {
                if otxt == "lex" { ordg = 1; } elif otxt == "grevlex" { ordg = 2; } elif otxt == "grlex" { ordg = 3; }
                else { set_err "groebner 项序无效"; return 0; }
            }
            if trim(vtxt) != "" {
                solve_parse_var_list vtxt;
                if err != "" or solve_nvars < 1 { err = ""; set_err "groebner 变量列表无效"; return 0; }
                if solve_nvars > 16 { set_err "groebner 规模超限"; return 0; }
                gb_nvars = solve_nvars;
                return ordg;
            }
            return 0 - ordg;
        } elif $a == 16 {
            if $b == 1 { local vi16 = 1; until vi16 > gb_nvars { add solve_vars[vi16] to gb_vars; vi16++; } return 1; }
            if $b == 2 {
                poly_reset;
                local ei16 = 1; until ei16 > solve_neq { collect_vars_ast solve_eqs[ei16]; ei16++; }
                if pv_count > 16 { set_err "groebner 规模超限"; return 0; }
                if pv_count == 0 { add "x" to gb_vars; gb_nvars = 1; }
                else { ei16 = 1; until ei16 > pv_count { add pv_name[ei16] to gb_vars; ei16++; } gb_nvars = pv_count; }
                return 1;
            }
            ctb_begin K.List;
            local k16 = 1; until k16 > solve_neq { ctb_add solve_eqs[k16]; k16++; }
            ctb_end;
            return gb_compute_from_nodes(ctb_out, 1, $c);
        }
        return 0;
    } elif $op == 19 {
        if $a == 1 { mk_undef; return mk_undef; }
        elif $a == 2 { specfunc_raw $b, $c; return specfunc_raw; }
        elif $a == 3 {
            if $c == 1 {
                if cx_is_const_real($b) { mk_num 1, 1; if as_cmp_nodes($b, mk_num) == -1 { return 1; } return 0; }
                if as_cnt > 0 and as_cmp_one_sign($b) == -1 { return 1; }
                return 0;
            }
            if sg_is_out_of_unit($b) { return 1; }
            mk_num -1, 1; mk_add $b, mk_num; sign_of mk_add;
            if sign_of == 1 or sign_of == 2 or sign_of == 0 { return 1; }
            mk_num 1, 1; mk_add $b, mk_num; sign_of mk_add;
            if sign_of == -1 or sign_of == 3 or sign_of == 0 { return 1; }
            if cx_is_const_real($b) { mk_func K.Abs, $b; local au19 = mk_func; mk_num 1, 1; local cu19 = as_cmp_nodes(au19, mk_num); if cu19 == 1 or cu19 == 0 { return 1; } }
            return 0;
        } elif $a == 4 { tg_neg_arg $b; return tg_neg_arg; }
        elif $a == 5 { set_err "阶乘参数过大"; return 0; }
        elif $a == 6 { return specfunc_fact_int($b); }
        elif $a == 7 { if cx_has_i($b) or cx_is_const_real($b) { return 1; } return 0; }
        elif $a == 8 { local se19 = err; err = ""; local ez19 = vm_alg_run(14, $b, 0, 0); if err == "" and ez19 != 0 { err = se19; return ez19; } err = se19; return 0; }
        elif $a == 9 { return psi_node($b, $c); }
        elif $a == 10 { local se19p = err; err = ""; local ex19 = vm_alg_run(16, $b, $c, 0); if err == "" and ex19 != 0 { err = se19p; return ex19; } err = se19p; return 0; }
        elif $a == 11 {
            err = ""; eval_expr $b;
            if err != "" { return -2; }
            if not is_finite_num(eval_expr) { return -1; }
            df_bnd_ok = true;
            ig_lo0 = eval_expr;
            return 1;
        } elif $a == 12 {
            psi_domain_undef = false;
            local rv19 = specfunc_psi_float(ig_lo0, $b);
            if psi_domain_undef { mk_undef; return mk_undef; }
            if err != "" { return 0; }
            return new_float(rv19);
        } elif $a == 13 {
            la_eval_cx $b;
            if not la_cx_ok { return 0; }
            specfunc_gamma_complex la_cx_r, la_cx_i;
            if spc_pole { return -1; }
            if not spc_gok { return 0; }
            local rn19 = 0;
            if spc_gr == 0 { mk_num 0, 1; rn19 = mk_num; } else { rn19 = new_float(spc_gr); }
            if err != "" { err = ""; return 0; }
            if spc_gi == 0 { return rn19; }
            local in19 = new_float(spc_gi);
            if err != "" { err = ""; return 0; }
            return cx_build(rn19, in19);
        } elif $a == 14 {
            if $b == 0 or $c == 0 { return 0; }
            local nv19 = -1;
            if nd_kind[$c] == K.Num and nd_den[$c] == 1 and nd_num[$c] >= 0 { nv19 = nd_num[$c]; }
            elif nd_kind[$c] == K.Float and nd_num[$c] >= 0 and nd_num[$c] == floor(nd_num[$c]) { nv19 = nd_num[$c]; }
            if nv19 < 0 or nv19 > 170 { return 0; }
            la_eval_cx $b;
            if not la_cx_ok { return 0; }
            spc_gok = false; spc_pole = false; spc_gr = 0; spc_gi = 0;
            local sep19 = err;
            local okp19 = vm_alg_run(75, la_cx_r, la_cx_i, nv19);
            if ("#" & err) != "#表达式过大" { err = sep19; }
            if spc_pole { mk_undef; return mk_undef; }
            if okp19 == 0 or not spc_gok { return 0; }
            local prn19 = 0;
            if spc_gr == 0 { mk_num 0, 1; prn19 = mk_num; } else { prn19 = new_float(spc_gr); }
            if err != "" { err = ""; return 0; }
            if spc_gi == 0 { return prn19; }
            local pin19 = new_float(spc_gi);
            if err != "" { err = ""; return 0; }
            return cx_build(prn19, pin19);
        }
        return 0;
    } elif $op == 20 {
        if $a == 1 {
            if $c == -1 { mk_bool $b; return mk_bool; }
            mk_cmp_node $b, $c, iq_upd_val;
            return mk_cmp_node;
        } elif $a == 2 {
            if $c == 1 {
                cmp_rat_extract $b;
                if cmp_rok or nd_kind[$b] == K.BigFloat { return 1; }
                err = ""; eval_expr $b;
                if err == "" and is_finite_num(eval_expr) { return 1; }
                if err == "数值结果不是有限数" {
                    err = ""; ap_bf_eval $b;
                    if err == "" and ap_bf_eval != 0 { return 1; }
                }
                err = "";
                return 0;
            }
            if $c == 2 {
                cmp_rat_extract $b;
                local oka20 = cmp_rok; local an20 = cmp_rn; local ad20 = cmp_rd;
                cmp_rat_extract iq_upd_val;
                local okb20 = cmp_rok; local bn20 = cmp_rn; local bd20 = cmp_rd;
                if oka20 and not okb20 and (nd_kind[iq_upd_val] == K.Float or nd_kind[iq_upd_val] == K.BigFloat) {
                    cmp_float_to_rat iq_upd_val; okb20 = cmp_rok; bn20 = cmp_rn; bd20 = cmp_rd;
                } elif okb20 and not oka20 and (nd_kind[$b] == K.Float or nd_kind[$b] == K.BigFloat) {
                    cmp_float_to_rat $b; oka20 = cmp_rok; an20 = cmp_rn; ad20 = cmp_rd;
                }
                if oka20 and okb20 {
                    bi_mul_str an20, bd20; local p1_20 = bi_mul_str;
                    bi_mul_str bn20, ad20;
                    return cmp_bi_signed(p1_20, bi_mul_str);
                }
                return 9;
            }
            if $c == 3 {
                if rs_active == 0 {
                    err = ""; rules_simplify $b;
                    if err == "" and rules_simplify != 0 { return rules_simplify; }
                    err = "";
                }
                return $b;
            }
            if $c == 4 { return cmp_bi_signed(nd_txt[$b], "0"); }
            if $c == 5 { local cs20 = cx_real_sign($b); err = ""; return cs20; }
            if $c == 6 {
                ev_strict_underflow = true; eval_expr $b; ev_strict_underflow = false;
                if err == "数值结果不是有限数" { err = ""; return 1; }
                err = ""; return 0;
            }
            if $c == 7 { err = ""; ap_bf_eval $b; if err != "" { err = ""; return 0; } return ap_bf_eval; }
            if $c == 8 {
                if is_finite_num(nd_num[$b]) and is_finite_num(nd_num[iq_upd_val]) {
                    return cmp_bi_signed(bf_txt_exp_str(nd_txt[$b]), bf_txt_exp_str(nd_txt[iq_upd_val]));
                }
                return 999;
            }
            mk_neg iq_upd_val;
            local d20 = 0;
            if err == "" and mk_neg != 0 { mk_add $b, mk_neg; d20 = mk_add; }
            if err != "" { err = ""; return 0; }
            return d20;
        } elif $a == 3 {
            if $c == 1 { local cx20 = cx_normalize($b); if err != "" { return 0; } return cx20; }
            if $c == 2 {
                local pe20 = new_node(K.PowE, $b, iq_upd_val, 0, 1, "");
                if pe20 != 0 { nd_sig[pe20] = "Q(" & nd_sig[$b] & "," & nd_sig[iq_upd_val] & ")"; nd_deg[pe20] = 0; }
                return pe20;
            }
            if $c == 3 {
                local bm20 = nd_num[$b]; local be20 = nd_den[$b]; local bt20 = nd_txt[$b];
                if length(bt20) > 1 and bt20[1] == "-" {
                    local pt20 = substr(bt20, 2, length(bt20));
                    local bid20 = new_node(K.BigFloat, 0, 0, 0 - bm20, be20, pt20);
                    if bid20 != 0 { nd_sig[bid20] = "BF" & pt20; nd_deg[bid20] = 0; }
                    return bid20;
                }
                mk_bigfloat (fmt_dec(0 - bm20) & "e" & big_exp_str(be20));
                return mk_bigfloat;
            }
            if $c == 4 { bigfrac_text $b; return bigfrac_text; }
            if $c == 5 { bi_root_str $b, iq_upd_val; return bi_root_str; }
            if $c == 6 {
                if $b == 1 { set_err "零向量没有单位向量"; }
                elif $b == 2 { set_err "length 需要列表或向量"; }
                elif $b == 3 { set_err "transpose 需要矩阵"; }
                elif $b == 4 { set_err "det 需要方阵"; }
                else { set_err "unitv 需要向量"; }
                return 0;
            }
            if $c == 7 {
                if $b == 1 { return as_int_parity(iq_upd_val); }
                if as_expr_is_real(iq_upd_val) { return 1; }
                return 0;
            }
            if $c == 8 { bf_parts $b, 1; return cmp_bi_signed(bf_es1, "0"); }
            if $c == 9 { return find_char($b, "/"); }
            mk_genfunc "sgn", $b;
            return mk_genfunc;
        }
        return 0;
    }
    return 0;
}
