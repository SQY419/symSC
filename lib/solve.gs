# Solve support: native data preparation for the .sl solver.
#
# The solving algorithm itself lives in lang/solve.sl and runs on lib/vm.gs.
# This file only turns parsed ASTs into the plain data the DSL can handle:
# coefficients of a univariate polynomial, a linear-system matrix, and the
# final list node.  It deliberately contains no case analysis on equations.

# Equations and unknown names are filled by lib/api.gs before the VM runs.
list solve_eqs;
var solve_neq = 0;
list solve_vars;
var solve_nvars = 0;
var solve_mode = 1;          # 1 = single equation, 2 = system
var solve_all = 0;           # 1 = ask for general trig families

# State of the polynomial currently prepared for the single-equation solver.
var solve_pid = 0;
var solve_vi = 0;
var solve_deg = 0;

# Linear-system matrix (row-major, AST node ids) and the solution vector.
list solve_mat;
list solve_rhs;
list solve_x;
var solve_rows = 0;
var solve_cols = 0;

proc solve_reset {
    poly_reset;
    delete solve_eqs;
    solve_neq = 0;
    delete solve_vars;
    solve_nvars = 0;
    solve_mode = 1;
    solve_all = 0;
    solve_pid = 0;
    solve_vi = 0;
    solve_deg = 0;
    delete solve_mat;
    delete solve_rhs;
    delete solve_x;
    solve_rows = 0;
    solve_cols = 0;
}

proc solve_add_eq node {
    if solve_neq < 64 {
        solve_neq++;
        add $node to solve_eqs;
    } else {
        set_err "solve 方程过多";
    }
}

proc solve_add_var name {
    add norm_ident($name) to solve_vars;
    solve_nvars++;
}

func solve_is_unknown(name) {
    local i = 1;
    until i > solve_nvars {
        if solve_vars[i] == $name {
            return true;
        }
        i++;
    }
    return false;
}

# Collect every variable appearing in the equations and use them, in sorted
# order, as the unknowns of a system when the caller omitted the variable list.
proc solve_infer_vars {
    delete solve_vars;
    solve_nvars = 0;
    local i = 1;
    until i > solve_neq {
        collect_vars_ast solve_eqs[i];
        i++;
    }
    i = 1;
    until i > pv_count {
        add pv_name[i] to solve_vars;
        solve_nvars++;
        i++;
    }
}

# Single equation without an explicit variable: prefer x when it occurs,
# otherwise accept the only variable, otherwise require an explicit one.
proc solve_infer_one_var {
    delete solve_vars;
    solve_nvars = 0;
    collect_vars_ast solve_eqs[1];
    local hasx = 0;
    local only = "";
    local i = 1;
    until i > pv_count {
        if pv_name[i] == "x" {
            hasx = 1;
        }
        only = pv_name[i];
        i++;
    }
    if hasx == 1 {
        solve_add_var "x";
    } elif pv_count == 1 {
        solve_add_var only;
    } elif pv_count == 0 {
        solve_add_var "x";
    } else {
        set_err "solve 需要指定变量";
    }
}

# Build the monomial part of term `t` in one of two modes:
#   mode 0: every variable except index skipvi (single equation coefficients)
#   mode 1: every variable that is not one of the system unknowns
func solve_term_mono(t, mode, skipvi) {
    local mono = 0;
    local v = 1;
    until v > pv_count {
        local e = pt_exp[($t - 1) * pv_count + v];
        local keep = true;
        if $mode == 0 {
            if v == $skipvi { keep = false; }
        } else {
            if solve_is_unknown(pv_name[v]) { keep = false; }
        }
        if keep and e > 0 {
            mk_var pv_name[v];
            local vn = mk_var;
            mk_pow vn, e;
            local fac = mk_pow;
            if mono == 0 {
                mono = fac;
            } else {
                mk_mul mono, fac;
                mono = mk_mul;
            }
        }
        v++;
    }
    return mono;
}

func solve_term_ast(t, mode, skipvi) {
    local mono = solve_term_mono($t, $mode, $skipvi);
    local term = mono;
    if pt_n[$t] != 1 or pt_d[$t] != 1 {
        mk_num pt_n[$t], pt_d[$t];
        local c = mk_num;
        if mono == 0 {
            term = c;
        } else {
            mk_mul c, mono;
            term = mk_mul;
        }
    } elif mono == 0 {
        mk_num pt_n[$t], pt_d[$t];
        term = mk_num;
    }
    return term;
}

func solve_sum_term(sum, term) {
    if $term == 0 {
        return $sum;
    }
    if $sum == 0 {
        return $term;
    }
    mk_add $sum, $term;
    return mk_add;
}

# Reset the shared polynomial scratch state before a fresh solve_poly build.
func solve_poly_reset() {
    poly_reset;
    return 0;
}

# Coefficient of x^k in the prepared single-equation polynomial.
func solve_poly_coef(k) {
    local sum = 0;
    local t = 1;
    until t > pt_count {
        if pt_poly[t] == solve_pid and pt_n[t] != 0 and pt_exp[(t - 1) * pv_count + solve_vi] == $k {
            local term = solve_term_ast(t, 0, solve_vi);
            sum = solve_sum_term(sum, term);
        }
        t++;
    }
    if sum == 0 {
        mk_num 0, 1;
        sum = mk_num;
    }
    return sum;
}

func solve_unknown_exp_sum(t) {
    local s = 0;
    local j = 1;
    until j > solve_nvars {
        s = s + pt_exp[($t - 1) * pv_count + pv_index(solve_vars[j])];
        j++;
    }
    return s;
}

# Coefficient of unknown `uj` in a prepared system equation.
func solve_sys_coef(uj) {
    local vi = pv_index(solve_vars[$uj]);
    local sum = 0;
    local t = 1;
    until t > pt_count {
        if pt_poly[t] == solve_pid and pt_n[t] != 0 and pt_exp[(t - 1) * pv_count + vi] == 1 {
            local linear = true;
            local j = 1;
            until j > solve_nvars {
                if j != $uj {
                    local vj = pv_index(solve_vars[j]);
                    if pt_exp[(t - 1) * pv_count + vj] != 0 {
                        linear = false;
                    }
                }
                j++;
            }
            if linear {
                local term = solve_term_ast(t, 1, 0);
                sum = solve_sum_term(sum, term);
            }
        }
        t++;
    }
    if sum == 0 {
        mk_num 0, 1;
        sum = mk_num;
    }
    return sum;
}

# Constant term of a prepared system equation (unknown exponents all zero).
func solve_sys_const() {
    local sum = 0;
    local t = 1;
    until t > pt_count {
        if pt_poly[t] == solve_pid and pt_n[t] != 0 and solve_unknown_exp_sum(t) == 0 {
            local term = solve_term_ast(t, 1, 0);
            sum = solve_sum_term(sum, term);
        }
        t++;
    }
    if sum == 0 {
        mk_num 0, 1;
        sum = mk_num;
    }
    return sum;
}

# Prepare a univariate polynomial.  Returns 0 (and sets err) when the
# expression is not a polynomial in the requested variable.
func solve_prep_single(e, vname) {
    local vn = norm_ident($vname);
    collect_vars_ast $e;
    pv_add vn;
    poly_from_ast $e;
    if poly_ok == false or err != "" {
        set_err "solve 只支持多项式方程";
        return 0;
    }
    solve_pid = poly_from_ast;
    solve_vi = pv_index(vn);
    local d = 0;
    local t = 1;
    until t > pt_count {
        if pt_poly[t] == solve_pid and pt_n[t] != 0 {
            local e2 = pt_exp[(t - 1) * pv_count + solve_vi];
            if e2 > d { d = e2; }
        }
        t++;
    }
    solve_deg = d;
    return 1;
}

# Prepare a linear system: every equation must be polynomial and linear in
# the unknowns.  The coefficients may contain other (parameter) variables.
func solve_prep_system() {
    if solve_nvars < 1 {
        set_err "solve 方程组缺少变量";
        return 0;
    }
    if solve_neq < 1 {
        set_err "solve 方程格式错误";
        return 0;
    }
    # A 2x2 system that is not linear is not an error any more: the DSL gets
    # a chance to eliminate/substitute it, then to fall back to 2D numerics.
    local small = false;
    if solve_neq == 2 and solve_nvars == 2 {
        small = true;
    }
    local i = 1;
    until i > solve_neq {
        collect_vars_ast solve_eqs[i];
        i++;
    }
    i = 1;
    until i > solve_nvars {
        pv_add solve_vars[i];
        i++;
    }
    delete solve_mat;
    delete solve_rhs;
    delete solve_x;
    solve_rows = solve_neq;
    solve_cols = solve_nvars;
    local ok = true;
    i = 1;
    until i > solve_neq or ok == false {
        poly_from_ast solve_eqs[i];
        if poly_ok == false {
            if small == true {
                err = "";
                ok = false;
            } else {
                set_err "solve 只支持多项式方程";
                ok = false;
            }
        } else {
            solve_pid = poly_from_ast;
            local t = 1;
            until t > pt_count or ok == false {
                if pt_poly[t] == solve_pid and pt_n[t] != 0 {
                    if solve_unknown_exp_sum(t) > 1 {
                        if small == true {
                            err = "";
                            ok = false;
                        } else {
                            set_err "solve 方程组暂只支持一次方程组";
                            ok = false;
                        }
                    }
                }
                t++;
            }
            if ok {
                local j = 1;
                until j > solve_nvars {
                    local c = solve_sys_coef(j);
                    add c to solve_mat;
                    j++;
                }
                local con = solve_sys_const();
                mk_neg con;
                add mk_neg to solve_rhs;
            }
        }
        i++;
    }
    if ok == false {
        if small == true {
            return 2;
        }
        return 0;
    }
    i = 1;
    until i > solve_nvars {
        add 0 to solve_x;
        i++;
    }
    return 1;
}

# Stronger simplification for the expressions produced by the solver:
# distribute products over sums, combine powers/fractions, cancel polynomial
# fractions.  The solver falls back to the input node if a pass fails.
func solve_simp(e) {
    if $e == 0 or err != "" {
        return 0;
    }
    local cur = $e;
    expand_expr cur;
    if err == "" and expand_expr != 0 {
        cur = expand_expr;
    }
    if err == "" {
        rules_simplify cur;
        if err == "" { cur = rules_simplify; }
        combine_powers cur;
        if err == "" and combine_powers != 0 { cur = combine_powers; }
        combine_powers cur;
        if err == "" and combine_powers != 0 { cur = combine_powers; }
        combine_fractions cur;
        if err == "" and combine_fractions != 0 { cur = combine_fractions; }
        normalize_big_fraction cur;
        if err == "" and normalize_big_fraction != 0 { cur = normalize_big_fraction; }
        ng_try_cancel_fraction cur;
        if err == "" and ng_try_cancel_fraction != 0 {
            rules_simplify ng_try_cancel_fraction;
            if err == "" { cur = rules_simplify; }
        }
    }
    if err != "" {
        if node_count >= MAX_NODES {
            return 0;
        }
        err = "";
        return $e;
    }
    return cur;
}

proc solve_x_set i, v {
    solve_x[$i] = $v;
    solve_x_set = 0;
}

proc solve_x_get i {
    solve_x_get = solve_x[$i];
}

# ---- factored single-equation support -------------------------------------
# factor_run returns a product AST of irreducible factors.  Collect the
# non-constant leaves once for the DSL; the DSL solves each factor and merges
# the real roots.

list solve_factors;
list solve_fstack;

func solve_factor_prep(e, v) {
    delete solve_factors;
    pf_reset;
    fac_vname = norm_ident($v);
    local h = fac_from_ast($e, $v);
    if h == 0 {
        err = "";
        return 0;
    }
    if fac_is_zero(h) {
        return 0;
    }
    local c = fac_content(h);
    local hp = fac_primitive(h);
    local d = upoly_deg(hp);
    if d == 0 {
        return 1;
    }
    delete pf_coeffs;
    local i = d;
    until i < 0 {
        add up_n(hp, i) to pf_coeffs;
        i--;
    }
    local dummy = pf_factor_primitive();
    local nf = length(pf_fidx);
    if nf == 0 {
        err = "";
        return 0;
    }
    local fi = 1;
    until fi > nf {
        local start = pf_fidx[fi];
        local end = length(pf_fcoeffs);
        if fi < nf {
            end = pf_fidx[fi + 1] - 1;
        }
        local fnode = pf_factor_ast(start, end);
        if err != "" or fnode == 0 {
            err = "";
            return 0;
        }
        add fnode to solve_factors;
        fi++;
    }
    return 1;
}

func solve_factor_count() {
    return length(solve_factors);
}

func solve_factor(i) {
    return solve_factors[$i];
}

func solve_merge(a, b) {
    if $a == 0 { return $b; }
    if $b == 0 { return $a; }
    ctb_begin K.List;
    local i = 1;
    until i > nd_den[$a] {
        ctb_add ct_elems[nd_num[$a] + i - 1];
        i++;
    }
    i = 1;
    until i > nd_den[$b] {
        ctb_add ct_elems[nd_num[$b] + i - 1];
        i++;
    }
    ctb_end;
    return ctb_out;
}

list solve_sort_nodes;
list solve_sort_vals;

func solve_sort(c) {
    if $c == 0 or nd_kind[$c] != K.List or nd_den[$c] <= 1 {
        return $c;
    }
    local n = nd_den[$c];
    local off = nd_num[$c];
    delete solve_sort_nodes;
    delete solve_sort_vals;
    local i = 1;
    until i > n {
        local node = ct_elems[off + i - 1];
        eval_expr node;
        if err != "" or not is_finite_num(eval_expr) {
            err = "";
            return $c;
        }
        local v = eval_expr;
        local dup = 0;
        local qi = 1;
        until qi > length(solve_sort_nodes) {
            if nd_sig[solve_sort_nodes[qi]] == nd_sig[node] {
                dup = 1;
                qi = length(solve_sort_nodes) + 1;
            } else {
                qi++;
            }
        }
        if dup == 0 {
            local m = length(solve_sort_nodes);
            m++;
            add node to solve_sort_nodes;
            add v to solve_sort_vals;
            local pos = m;
            until pos <= 1 or solve_sort_vals[pos - 1] <= v {
                pos--;
            }
            local z = m;
            until z <= pos {
                solve_sort_nodes[z] = solve_sort_nodes[z - 1];
                solve_sort_vals[z] = solve_sort_vals[z - 1];
                z--;
            }
            solve_sort_nodes[pos] = node;
            solve_sort_vals[pos] = v;
        }
        i++;
    }
    ctb_begin K.List;
    i = 1;
    until i > length(solve_sort_nodes) {
        ctb_add solve_sort_nodes[i];
        i++;
    }
    ctb_end;
    return ctb_out;
}


func solve_root(base, n) {
    if $n == 2 {
        mk_func K.Sqrt, $base;
        return mk_func;
    }
    mk_num 1, $n;
    local e = mk_num;
    mk_pow_expr $base, e;
    return mk_pow_expr;
}

# ---- primitives for the 2x2 nonlinear system path -------------------------
# These are deliberately tiny: the substitution/elimination/Newton strategy
# lives in lang/solve.sl, so each helper only exposes one existing engine.

# Replace `name` by the AST `repl` everywhere in `e`.
func sys_subst(e, name, repl) {
    subst_clear;
    subst_add $name, $repl;
    subst_expr $e;
    local r = subst_expr;
    if err != "" {
        err = "";
        return 0;
    }
    return r;
}

# Evaluate `e` numerically with two variables bound.  `sys_ok` records
# whether the value is usable (no free symbol, domain error, NaN or
# overflow); the DSL reads it with sys_eval_ok() right after the call.
var sys_ok = 0;

func sys_eval(e, v1, x1, v2, x2) {
    env_clear;
    env_set $v1, $x1;
    env_set $v2, $x2;
    err = "";
    eval_expr $e;
    local f = eval_expr;
    local bad = 0;
    if err != "" {
        err = "";
        bad = 1;
    }
    env_clear;
    local cap = 1;
    local i = 1;
    until i > 30 {
        cap = cap * 10;
        i++;
    }
    if bad == 0 and (not is_finite_num(f) or abs(f) > cap) {
        bad = 1;
    }
    if bad == 1 {
        sys_ok = 0;
        return 0;
    }
    sys_ok = 1;
    return f;
}

func sys_eval_ok() {
    return sys_ok;
}

list sys_iso_stk;

func sys_has_unknown(node) {
    if $node == 0 { return false; }
    delete sys_iso_stk;
    local sp = 1;
    add $node to sys_iso_stk;
    local found = false;
    until sp == 0 or found {
        local x = sys_iso_stk[sp];
        sp--;
        local k = nd_kind[x];
        if k == K.Var {
            if solve_is_unknown(nd_txt[x]) { found = true; }
        } elif k == K.Add or k == K.Mul or k == K.PowE {
            sp++;
            if sp > length(sys_iso_stk) { add nd_b[x] to sys_iso_stk; } else { sys_iso_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(sys_iso_stk) { add nd_a[x] to sys_iso_stk; } else { sys_iso_stk[sp] = nd_a[x]; }
        } elif k == K.Pow or k == K.Sqrt or k == K.Abs or k == K.Exp or k == K.Ln or k == K.Log or k == K.Sgn or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
            sp++;
            if sp > length(sys_iso_stk) { add nd_a[x] to sys_iso_stk; } else { sys_iso_stk[sp] = nd_a[x]; }
        }
    }
    return found;
}

# Isolate v from e when e is linear in v.  Returns the AST of v's value
# (which may still contain the other system unknown) or 0.
func sys_iso(e, vname) {
    local vn = norm_ident($vname);
    local r = $e;
    expand_expr r;
    if err != "" {
        err = "";
    } elif expand_expr != 0 {
        r = expand_expr;
    }
    sx_linear_u r, vn;
    if sx_linear_u != 1 {
        err = "";
        return 0;
    }
    local a = sx_alpha;
    local b = sx_beta;
    if sys_has_unknown(a) {
        return 0;
    }
    if b == 0 {
        mk_num 0, 1;
        b = mk_num;
    }
    mk_neg b;
    local nb = mk_neg;
    mk_pow a, -1;
    local inv = mk_pow;
    mk_mul nb, inv;
    if err != "" {
        err = "";
        return 0;
    }
    local iso = solve_simp(mk_mul);
    if iso == 0 {
        return 0;
    }
    return iso;
}

# Element i of a K.List node, or 0 when out of range / not a list.
func sys_list_at(c, i) {
    if $c == 0 or nd_kind[$c] != K.List {
        return 0;
    }
    if $i < 1 or $i > nd_den[$c] {
        return 0;
    }
    return ct_elems[nd_num[$c] + $i - 1];
}

# Wrap a numeric value as a K.Float AST node (used by the numeric path).
func sys_mk_float(v) {
    return new_float($v);
}
