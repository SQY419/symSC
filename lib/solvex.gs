# M1 equation rewriting for solve.
#
# The DSL (lang/solve.sl) owns the control flow.  This file only exposes the
# rewrite steps as data: either a list of residual equations to recurse on, or
# a substitution u together with the value/equation that u must satisfy.
# Every tree walk is iterative: Scratch custom-block locals are not
# re-entrant, so recursive native helpers would clobber their own state.

list sx_branch;
var sx_branch_n = 0;
var sx_u = 0;
var sx_submode = 0;      # 1 = uval ready, 2 = ru in _su ready
var sx_uval = 0;
var sx_ru = 0;
var sx_poly = 0;
var sx_orig = 0;
list sx_dens;

list sx_cands;
list sx_keep;
list sx_slots;
list sx_atom_names;
list sx_atom_nodes;
var sx_atom_n = 0;
var sx_atom_used = 0;
list sx_num_roots;
var sx_num_n = 0;
list sx_direct;
list sx_direct_vals;
list sx_direct_num;
var sx_direct_n = 0;
var sx_fval = 0;
var sx_fok = 0;
var sx_ev_ok = 0;

var sx_alpha = 0;
var sx_beta = 0;

# ---------------------------------------------------------------- tree scans

func sx_count_var(root, vname) {
    if $root == 0 { return 0; }
    return vm_laplace(22, $root, $vname, 0);
}

func sx_find_kind(root, kind) {
    if $root == 0 { return 0; }
    return vm_laplace(23, $root, $kind, 0);
}

proc sx_linear_u ru, suname {
    sx_alpha = 0;
    sx_beta = 0;
    sx_linear_u = vm_laplace(24, $ru, $suname, 0);
}

# --------------------------------------------------------------- rewriting

proc sx_add_den d {
    if $d != 0 and is_one($d) == false {
        local i = 1;
        local found = 0;
        until i > length(sx_dens) {
            if nd_sig[sx_dens[i]] == nd_sig[$d] {
                found = 1;
            }
            i++;
        }
        if found == 0 {
            add $d to sx_dens;
        }
    }
}

proc sx_add_branch b {
    if $b != 0 {
        add $b to sx_branch;
        sx_branch_n = length(sx_branch);
    }
}

proc sx_set_branch depth {
    ctb_begin K.List;
    local i = 1;
    until i > length(sx_branch) {
        ctb_add sx_branch[i];
        i++;
    }
    ctb_end;
    local slot = $depth + 1;
    until length(sx_slots) >= slot {
        add 0 to sx_slots;
    }
    sx_slots[slot] = ctb_out;
}

proc sx_direct_add root {
    if $root != 0 {
        local dup = 0;
        local v = 0;
        local isnum = 0;
        env_clear;
        eval_expr $root;
        if err == "" {
            v = eval_expr;
            isnum = 1;
        } else {
            err = "";
        }
        env_clear;
        local i = 1;
        until i > sx_direct_n {
            if isnum == 1 and sx_direct_num[i] == 1 and abs(sx_direct_vals[i] - v) < 0.000000001 {
                dup = 1;
            }
            i++;
        }
        if dup == 0 {
            sx_direct_n++;
            add $root to sx_direct;
            add v to sx_direct_vals;
            add isnum to sx_direct_num;
        }
    }
}

func solve_direct_count() {
    return sx_direct_n;
}

func solve_direct_list() {
    ctb_begin K.List;
    local i = 1;
    until i > sx_direct_n {
        ctb_add sx_direct[i];
        i++;
    }
    ctb_end;
    return ctb_out;
}

func sx_deg_in(pid, vname) {
    local vi = pv_index($vname);
    local d = 0;
    if vi > 0 {
        local t = 1;
        until t > pt_count {
            if pt_poly[t] == $pid and pt_n[t] != 0 {
                local e = pt_exp[(t - 1) * pv_count + vi];
                if e > d {
                    d = e;
                }
            }
            t++;
        }
    }
    return d;
}

# ------------------------------------------------------------- entry points

proc solve_begin e {
    sx_orig = $e;
    delete sx_dens;
    delete sx_branch;
    delete sx_slots;
    delete sx_direct;
    delete sx_direct_vals;
    delete sx_direct_num;
    sx_direct_n = 0;
    sx_branch_n = 0;
    sx_u = 0;
    sx_submode = 0;
    sx_uval = 0;
    sx_ru = 0;
    sx_atom_used = 0;
}

func solve_branch_count(depth) {
    local slot = $depth + 1;
    if slot < 1 or slot > length(sx_slots) {
        return 0;
    }
    local c = sx_slots[slot];
    if c == 0 {
        return 0;
    }
    return nd_den[c];
}

func solve_branch(depth, i) {
    local slot = $depth + 1;
    local c = sx_slots[slot];
    return ct_elems[nd_num[c] + $i - 1];
}

func solve_u() { return sx_u; }
func solve_submode() { return sx_submode; }
func solve_uval() { return sx_uval; }
func solve_ru() { return sx_ru; }
func solve_poly_expr() { return sx_poly; }

var sx_vname = "";

func sx_op(op, a, b, c) {
    if $op == 1 {
        if $a == 1 { mk_func $b, $c; if err != "" { err = ""; return 0; } return mk_func; }
        elif $a == 2 { return norm_ident($b); }
        elif $a == 3 { return sx_count_var($b, $c); }
        elif $a == 4 { return sx_find_kind($b, $c); }
        elif $a == 5 { sx_linear_u $b, $c; return sx_linear_u; }
        elif $a == 6 { if $b == 1 { return sx_alpha; } return sx_beta; }
        elif $a == 7 { poly_reset; return 1; }
        elif $a == 8 {
            err = "";
            collect_vars_ast $b;
            pv_add $c;
            poly_from_ast $b;
            if poly_ok and err == "" { return 1; }
            err = ""; return 0;
        } elif $a == 9 {
            poly_reset;
            err = "";
            collect_vars_ast $b;
            pv_add "_su";
            poly_from_ast $b;
            if poly_ok and err == "" and pv_index($c) == 0 and pv_index("_su") > 0 {
                if sx_deg_in(poly_from_ast, "_su") >= 1 { return 1; }
            }
            err = ""; return 0;
        } elif $a == 10 {
            err = ""; combine_fractions $b;
            if err == "" and combine_fractions != 0 { return combine_fractions; }
            err = ""; return 0;
        } elif $a == 11 {
            local r = $b;
            local r_raw = r;
            tf_split r;
            if err == "" and tf_den != 0 and is_one(tf_den) == false {
                sx_add_den tf_den;
                r = tf_num;
            }
            if err != "" { err = ""; r = r_raw; }
            ng_try_cancel_fraction r_raw;
            if err == "" and ng_try_cancel_fraction != 0 and ng_try_cancel_fraction != r_raw {
                local rc = ng_try_cancel_fraction;
                tf_split rc;
                if err == "" and tf_num != 0 {
                    if tf_den != 0 and is_one(tf_den) == false { sx_add_den tf_den; }
                    r = tf_num;
                }
            }
            err = "";
            return r;
        } elif $a == 12 {
            err = ""; expand_expr $b;
            if err == "" and expand_expr != 0 { return expand_expr; }
            err = ""; return 0;
        } else {
            err = ""; rules_simplify $b;
            if err == "" and rules_simplify != 0 { return rules_simplify; }
            err = ""; return 0;
        }
    } elif $op == 2 {
        if $a == 1 { delete sx_branch; sx_branch_n = 0; return 1; }
        elif $a == 2 { sx_add_branch $b; return 1; }
        elif $a == 3 { sx_set_branch $b; return 1; }
        elif $a == 4 { delete sx_direct; delete sx_direct_vals; delete sx_direct_num; sx_direct_n = 0; return 1; }
        elif $a == 5 { sx_direct_add $b; return 1; }
        elif $a == 6 { sx_u = $b; sx_submode = $c; return 1; }
        elif $a == 7 { sx_uval = $b; sx_ru = $c; return 1; }
        elif $a == 8 { sx_poly = $b; return 1; }
        elif $a == 9 { sx_atom_used = $b; return 1; }
        elif $a == 10 { delete sx_atom_names; delete sx_atom_nodes; sx_atom_n = 0; return 1; }
        elif $a == 11 {
            local j = 1;
            until j > sx_atom_n {
                if sx_atom_nodes[j] == $b {
                    mk_var sx_atom_names[j];
                    return mk_var;
                }
                j++;
            }
            sx_atom_n++;
            add $b to sx_atom_nodes;
            local nm = "_p" & sx_atom_n;
            add nm to sx_atom_names;
            mk_var nm;
            return mk_var;
        } elif $a == 12 { return solve_all; }
        elif $a == 13 { delete sx_cands; return 1; }
        elif $a == 14 {
            local j = 1;
            until j > length(sx_cands) { if sx_cands[j] == $b { return 0; } j++; }
            add $b to sx_cands; return 1;
        } elif $a == 15 { return length(sx_cands); }
        else { return sx_cands[$b]; }
    } elif $op == 3 {
        if $a == 1 {
            err = ""; eval_expr $b;
            if err != "" { err = ""; sx_ev_ok = 0; return 0; }
            sx_ev_ok = 1; return eval_expr;
        } elif $a == 2 { return sx_ev_ok; }
        elif $a == 3 { return floor($b); }
        elif $a == 4 { return ceil($b); }
        elif $a == 5 { sx_eval_f $b, $c, sx_vname; sx_ev_ok = sx_fok; return sx_fval; }
        elif $a == 6 {
            local di3 = 1;
            until di3 > sx_num_n {
                if abs(sx_num_roots[di3] - $b) < 0.000001 { return 0; }
                di3++;
            }
            if sx_num_n < 32 { sx_num_n++; add $b to sx_num_roots; }
            return 1;
        } else { return sx_num_n; }
    } elif $op == 4 {
        if $a == 1 { sx_vname = $b; return 1; }
        elif $a == 2 { return sx_eval_at($b, $c, sx_vname); }
        elif $a == 3 { return length(sx_dens); }
        elif $a == 4 { return sx_dens[$b]; }
        elif $a == 5 { subst_clear; subst_add $b, $c; return 1; }
        elif $a == 6 { err = ""; subst_expr $b; if err != "" { err = ""; return 0; } return subst_expr; }
        elif $a == 7 {
            env_clear; err = ""; eval_expr $b;
            if err == "" {
                if is_finite_num(eval_expr) { sx_ev_ok = 1; return eval_expr; }
                sx_ev_ok = 0; return 0;
            }
            local em = err; err = "";
            if sx_is_unassigned(em) == true { sx_ev_ok = 2; return 0; }
            sx_ev_ok = 0; return 0;
        } elif $a == 8 { if is_zero_strong($b) { return 1; } return 0; }
        elif $a == 9 { return cx_real_sign($b); }
        elif $a == 10 { return sx_probe_param($b, $c); }
        elif $a == 11 { return sx_collect_pvars($b); }
        elif $a == 12 { return sys_has_float($b); }
        elif $a == 13 { return ln($b); }
        elif $a == 14 {
            subst_clear;
            local j = 1;
            until j > sx_atom_n { subst_add sx_atom_names[j], sx_atom_nodes[j]; j++; }
            err = ""; subst_expr $b;
            if err != "" { err = ""; return 0; }
            return subst_expr;
        } elif $a == 15 { delete sx_keep; return 1; }
        elif $a == 16 { add $b to sx_keep; return 1; }
        elif $a == 17 {
            ctb_begin K.List;
            local i = 1; until i > length(sx_keep) { ctb_add sx_keep[i]; i++; }
            ctb_end; return ctb_out;
        } else {
            err = ""; local s = solve_simp($b);
            if err != "" { err = ""; return -1; }
            return s;
        }
    } elif $op == 5 {
        if $a == 1 { sx_el_ok = 1; sx_el_sgn = 1; sx_el_log = 0; return 1; }
        elif $a == 2 { return sx_el_ok; }
        elif $a == 3 { sx_el_ok = 0; return 0; }
        elif $a == 4 { if $b == 0 { sx_el_sgn = 0; } else { sx_el_sgn = -sx_el_sgn; } return sx_el_sgn; }
        elif $a == 5 { sx_el_log += $b; return 1; }
        elif $a == 6 { return sx_el_sgn; }
        else { return sx_el_log; }
    }
    return 0;
}

func sx_is_unassigned(msg) {
    if length($msg) >= 5 {
        return substr($msg, 1, 5) == "未赋值变量";
    }
    return false;
}

# Evaluate the candidate numerically and substitute it into the original
# residual through eval_expr (not through mk_*), so Abs/sqrt/log domain
# decisions cannot be corrupted by sign analysis on an unsimplified AST.
#   1 = verified zero, 0 = verified finite nonzero, -1 = real domain/pole error,
#   2 = cannot evaluate (unassigned parameter)
func sx_eval_at(cand, expr, vname) {
    err = "";
    env_clear;
    eval_expr $cand;
    if err != "" {
        local em = err;
        err = "";
        if sx_is_unassigned(em) == true {
            return 2;
        }
        return -1;
    }
    local cv = eval_expr;
    if not is_finite_num(cv) {
        return -1;
    }
    env_clear;
    env_set $vname, cv;
    err = "";
    eval_expr $expr;
    if err != "" {
        local em2 = err;
        err = "";
        env_clear;
        if sx_is_unassigned(em2) == true {
            return 2;
        }
        return -1;
    }
    local rv = eval_expr;
    local sc = abs(cv);
    if sc < 1 { sc = 1; }
    if nd_kind[$expr] == K.Add {
        err = ""; eval_expr nd_a[$expr];
        if err == "" and is_finite_num(eval_expr) and abs(eval_expr) > sc { sc = abs(eval_expr); }
        err = "";
    }
    env_clear;
    if not is_finite_num(rv) {
        return -1;
    }
    if abs(rv) <= 1e-8 * sc {
        return 1;
    }
    return 0;
}

list sx_pvars;

func sx_collect_pvars(ast) {
    delete sx_pvars;
    if $ast == 0 { return 0; }
    return vm_laplace(26, $ast, 0, 0);
}

func sx_probe_param(ast, is_den) {
    if $ast == 0 { return -1; }
    local esav = err;
    err = "";
    local cur = solve_simp($ast);
    if err != "" or cur == 0 {
        err = "";
        cur = $ast;
    }
    if not is_zero(cur) {
        expand_expr cur;
        if err == "" and expand_expr != 0 {
            local cur2 = solve_simp(expand_expr);
            if err == "" and cur2 != 0 { cur = cur2; } else { err = ""; }
        } else {
            err = "";
        }
    }
    err = esav;
    if is_zero(cur) {
        if $is_den == 0 { return 1; }
        return -1;
    }
    sign_of cur;
    local sg = sign_of;
    if $is_den == 0 {
        if sg == 1 or sg == -1 { return -1; }
    } else {
        if sg == 0 { return -1; }
        if sg == 1 or sg == -1 { return 1; }
    }
    local np = sx_collect_pvars(cur);
    if np == 0 {
        return -1;
    }
    local valid_cnt = 0;
    local zero_cnt = 0;
    local nz_cnt = 0;
    # 8 sample points covering both small bounded real domains (e.g. |a| <= 1 for
    # x^2 + y^2 = 1/2) and medium/large domains, skipping out-of-domain points.
    local s = 1;
    until s > 8 {
        env_clear;
        local base = 0.23;
        if s == 2 { base = -0.31; }
        elif s == 3 { base = 0.41; }
        elif s == 4 { base = -0.19; }
        elif s == 5 { base = 0.67; }
        elif s == 6 { base = -0.53; }
        elif s == 7 { base = 1.37; }
        elif s == 8 { base = -1.73; }
        local j = 1;
        until j > np {
            local off = (j - 1) * 0.13;
            if (s + j) % 2 == 1 { off = 0 - off; }
            local sv = base + off;
            if as_cnt > 0 {
                local pidx = as_find_var(sx_pvars[j]);
                if pidx > 0 {
                    local ls = 2 * pidx - 1;
                    local hs = ls + 1;
                    local h_lo = (as_bh[ls] == 1 and as_bfok[ls] == 1);
                    local h_hi = (as_bh[hs] == 1 and as_bfok[hs] == 1);
                    if as_dom[pidx] >= 1 {
                        local iv = s + j;
                        if as_dom[pidx] == 2 { iv = 2 * iv; }
                        elif as_dom[pidx] == 3 { iv = 2 * iv + 1; }
                        if h_lo and iv <= as_bfv[ls] {
                            iv = floor(as_bfv[ls]) + 2 * s;
                            if as_dom[pidx] == 2 and (iv % 2) != 0 { iv++; }
                            elif as_dom[pidx] == 3 and (iv % 2) == 0 { iv++; }
                        }
                        if h_hi and iv >= as_bfv[hs] {
                            iv = ceil(as_bfv[hs]) - 2 * s;
                            if as_dom[pidx] == 2 and (iv % 2) != 0 { iv--; }
                            elif as_dom[pidx] == 3 and (iv % 2) == 0 { iv--; }
                        }
                        sv = iv;
                    } elif h_lo and h_hi {
                        if as_bfv[ls] == as_bfv[hs] {
                            sv = as_bfv[ls];
                        } else {
                            local frac = (s * 0.107 + j * 0.031);
                            frac = frac - floor(frac);
                            if frac < 0.05 { frac = 0.13; }
                            elif frac > 0.95 { frac = 0.87; }
                            sv = as_bfv[ls] + (as_bfv[hs] - as_bfv[ls]) * frac;
                        }
                    } elif h_lo {
                        sv = as_bfv[ls] + abs(sv) + 0.37;
                    } elif h_hi {
                        sv = as_bfv[hs] - abs(sv) - 0.37;
                    }
                }
            }
            env_set sx_pvars[j], sv;
            j++;
        }
        err = "";
        eval_expr cur;
        if err == "" and is_finite_num(eval_expr) {
            valid_cnt++;
            local av = abs(eval_expr);
            if av <= 1e-7 { zero_cnt++; }
            elif av > 1e-6 { nz_cnt++; }
        } else {
            err = "";
        }
        env_clear;
        if $is_den == 0 and zero_cnt >= 2 {
            s = 9;
        } elif $is_den == 1 and valid_cnt >= 2 and nz_cnt >= 1 and zero_cnt == 0 {
            s = 9;
        } else {
            s++;
        }
    }
    env_clear;
    err = esav;
    if $is_den == 0 {
        if zero_cnt >= 2 or (zero_cnt == 1 and valid_cnt == 1) { return 1; }
        if valid_cnt == 0 or nz_cnt > 0 { return -1; }
        return 0;
    }
    if valid_cnt == 0 or nz_cnt == 0 or zero_cnt >= 2 { return -1; }
    return 1;
}

var sx_el_ok = 0;
var sx_el_sgn = 0;
var sx_el_log = 0;

func solve_atom_count() {
    if sx_atom_used == 1 {
        return sx_atom_n;
    }
    return 0;
}

# ------------------------------------------------------------ numeric fallback

proc sx_eval_f x, expr, vname {
    sx_fok = 0;
    sx_fval = 0;
    env_clear;
    env_set $vname, $x;
    err = "";
    eval_expr $expr;
    if err == "" {
        local f = eval_expr;
        if is_finite_num(f) and abs(f) < 1000000000000000000 {
            sx_fval = f;
            sx_fok = 1;
        }
    } else {
        err = "";
    }
    env_clear;
}

# Numeric fallback for a single equation with only the target variable as a
# free symbol.  Returns 0 = not applicable, 1 = applicable but no real root
# found, 2 = roots are in sx_num_roots.
func solve_unsupported() {
    return 0;
}

func solve_numeric(e, vname) {
    poly_reset;
    delete sx_num_roots;
    sx_num_n = 0;
    err = "";
    local vn = norm_ident($vname);
    collect_vars_ast $e;
    local ok = 1;
    local i = 1;
    until i > pv_count {
        if pv_name[i] != vn {
            ok = 0;
        }
        i++;
    }
    if ok == 0 {
        err = "";
        return 0;
    }
    if sx_count_var($e, vn) == 0 {
        err = "";
        return 0;
    }
    if sx_find_kind($e, K.Sin) != 0 or sx_find_kind($e, K.Cos) != 0 or sx_find_kind($e, K.Tan) != 0 or vm_laplace(15, $e, 6, 0) != 0 {
        err = "";
        return 0;
    }
    sx_vname = vn;
    local rnum = vm_ineq(49, $e, 0);
    err = "";
    return rnum;
}

func solve_numeric_list() {
    ctb_begin K.List;
    local i = 1;
    until i > sx_num_n {
        local f = new_float(sx_num_roots[i]);
        ctb_add f;
        i++;
    }
    ctb_end;
    return ctb_out;
}

func sys_has_float(e) {
    if $e == 0 { return 0; }
    return vm_laplace(15, $e, 7, 0);
}
