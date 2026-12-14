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

list sx_walk;
list sx_term_stk;
list sx_terms;
list sx_fstk;
list sx_facs;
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

var sxt_coef = 0;
var sxt_const = 0;
var sx_alpha = 0;
var sx_beta = 0;

# ---------------------------------------------------------------- tree scans

func sx_count_var(root, vname) {
    local cnt = 0;
    if $root != 0 {
        delete sx_walk;
        local sp = 0;
        sp++;
        add $root to sx_walk;
        until sp == 0 {
            local n = sx_walk[sp];
            sp--;
            local k = nd_kind[n];
            if k == K.Var {
                if nd_txt[n] == $vname {
                    cnt++;
                }
            } elif k == K.Add or k == K.Mul {
                sp++;
                if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
                sp++;
                if sp > length(sx_walk) { add nd_b[n] to sx_walk; } else { sx_walk[sp] = nd_b[n]; }
            } elif k == K.Pow {
                sp++;
                if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
            } elif k == K.PowE {
                sp++;
                if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
                sp++;
                if sp > length(sx_walk) { add nd_b[n] to sx_walk; } else { sx_walk[sp] = nd_b[n]; }
            } elif k >= K.Sin and k <= K.Atan {
                sp++;
                if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
            } elif k == K.Exp or k == K.Ln or k == K.Log or k == K.Sqrt or k == K.Abs {
                sp++;
                if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
            } elif k == K.Sgn or k == K.Approx {
                sp++;
                if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
            }
        }
    }
    return cnt;
}

func sx_find_kind(root, kind) {
    local found = 0;
    if $root != 0 {
        delete sx_walk;
        local sp = 0;
        sp++;
        add $root to sx_walk;
        until sp == 0 or found != 0 {
            local n = sx_walk[sp];
            sp--;
            if nd_kind[n] == $kind {
                found = n;
            } else {
                local k = nd_kind[n];
                if k == K.Add or k == K.Mul {
                    sp++;
                    if sp > length(sx_walk) { add nd_b[n] to sx_walk; } else { sx_walk[sp] = nd_b[n]; }
                    sp++;
                    if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
                } elif k == K.Pow {
                    sp++;
                    if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
                } elif k == K.PowE {
                    sp++;
                    if sp > length(sx_walk) { add nd_b[n] to sx_walk; } else { sx_walk[sp] = nd_b[n]; }
                    sp++;
                    if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
                } elif k >= K.Sin and k <= K.Atan {
                    sp++;
                    if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
                } elif k == K.Exp or k == K.Ln or k == K.Log or k == K.Sqrt or k == K.Abs {
                    sp++;
                    if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
                } elif k == K.Sgn or k == K.Approx {
                    sp++;
                    if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
                }
            }
        }
    }
    return found;
}

proc sx_collect_terms root {
    delete sx_terms;
    if $root != 0 {
        delete sx_term_stk;
        local sp = 0;
        sp++;
        add $root to sx_term_stk;
        until sp == 0 {
            local n = sx_term_stk[sp];
            sp--;
            if nd_kind[n] == K.Add {
                sp++;
                if sp > length(sx_term_stk) { add nd_b[n] to sx_term_stk; } else { sx_term_stk[sp] = nd_b[n]; }
                sp++;
                if sp > length(sx_term_stk) { add nd_a[n] to sx_term_stk; } else { sx_term_stk[sp] = nd_a[n]; }
            } else {
                add n to sx_terms;
            }
        }
    }
}

proc sx_flatten_mul t {
    delete sx_facs;
    delete sx_fstk;
    local sp = 0;
    sp++;
    add $t to sx_fstk;
    until sp == 0 {
        local n = sx_fstk[sp];
        sp--;
        if nd_kind[n] == K.Mul {
            sp++;
            if sp > length(sx_fstk) { add nd_b[n] to sx_fstk; } else { sx_fstk[sp] = nd_b[n]; }
            sp++;
            if sp > length(sx_fstk) { add nd_a[n] to sx_fstk; } else { sx_fstk[sp] = nd_a[n]; }
        } else {
            add n to sx_facs;
        }
    }
}

# ---------------------------------------------------------- linear extraction

func sx_su_degree(f, suname) {
    local k = nd_kind[$f];
    if k == K.Var {
        if nd_txt[$f] == $suname {
            return 1;
        }
        return 0;
    }
    if k == K.Pow {
        local b = nd_a[$f];
        if nd_kind[b] == K.Var and nd_txt[b] == $suname and nd_den[$f] == 1 {
            return nd_num[$f];
        }
    }
    if k == K.PowE {
        local b2 = nd_a[$f];
        local e2 = nd_b[$f];
        if nd_kind[b2] == K.Var and nd_txt[b2] == $suname and nd_kind[e2] == K.Num and nd_den[e2] == 1 {
            return nd_num[e2];
        }
    }
    if sx_count_var($f, $suname) > 0 {
        return -1;
    }
    return 0;
}

proc sx_term_linear t, suname {
    sx_term_linear = 0;
    sxt_coef = 0;
    sxt_const = 0;
    sx_flatten_mul $t;
    local sudeg = 0;
    local coef = 0;
    mk_num 1, 1;
    coef = mk_num;
    local ok = 1;
    local i = 1;
    until i > length(sx_facs) or ok == 0 {
        local f = sx_facs[i];
        local d = sx_su_degree(f, $suname);
        if d < 0 {
            ok = 0;
        } elif d == 0 {
            mk_mul coef, f;
            coef = mk_mul;
        } else {
            sudeg = sudeg + d;
            if sudeg > 1 {
                ok = 0;
            }
        }
        i++;
    }
    if ok == 0 {
        sx_term_linear = 0;
    } elif sudeg == 0 {
        sxt_const = $t;
        sx_term_linear = 2;
    } else {
        sxt_coef = coef;
        sx_term_linear = 1;
    }
}

proc sx_linear_u ru, suname {
    sx_linear_u = 0;
    sx_alpha = 0;
    sx_beta = 0;
    sx_collect_terms $ru;
    local ok = 1;
    local i = 1;
    until i > length(sx_terms) or ok == 0 {
        local t = sx_terms[i];
        sx_term_linear t, $suname;
        local r = sx_term_linear;
        if r == 1 {
            if sx_alpha == 0 {
                sx_alpha = sxt_coef;
            } else {
                mk_add sx_alpha, sxt_coef;
                sx_alpha = mk_add;
            }
        } elif r == 2 {
            if sx_beta == 0 {
                sx_beta = sxt_const;
            } else {
                mk_add sx_beta, sxt_const;
                sx_beta = mk_add;
            }
        } else {
            ok = 0;
        }
        i++;
    }
    if ok == 1 and sx_alpha != 0 and is_zero(sx_alpha) == false {
        sx_linear_u = 1;
    } else {
        sx_alpha = 0;
        sx_beta = 0;
        sx_linear_u = 0;
    }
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
        else { return ceil($b); }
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
    env_clear;
    if not is_finite_num(rv) {
        return -1;
    }
    if abs(rv) <= 1e-8 {
        return 1;
    }
    return 0;
}

list sx_pvars;

func sx_collect_pvars(ast) {
    delete sx_pvars;
    if $ast == 0 { return 0; }
    delete sx_walk;
    local sp = 1;
    add $ast to sx_walk;
    until sp == 0 {
        local n = sx_walk[sp];
        sp--;
        local k = nd_kind[n];
        if k == K.Var {
            local nm = nd_txt[n];
            if nm != "i" and nm != "pi" and nm != "e" {
                local dup = false;
                local j = 1;
                until j > length(sx_pvars) or dup {
                    if sx_pvars[j] == nm { dup = true; }
                    j++;
                }
                if not dup { add nm to sx_pvars; }
            }
        } elif k == K.Add or k == K.Mul or k == K.PowE {
            sp++;
            if sp > length(sx_walk) { add nd_b[n] to sx_walk; } else { sx_walk[sp] = nd_b[n]; }
            sp++;
            if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
        } elif k == K.Pow or k == K.Sqrt or k == K.Abs or k == K.Exp or k == K.Ln or k == K.Log or k == K.Sgn or k == K.Approx or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
            sp++;
            if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
        }
    }
    return length(sx_pvars);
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
            env_set sx_pvars[j], base + off;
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

proc sx_num_add x {
    local dup = 0;
    local i = 1;
    until i > sx_num_n {
        if abs(sx_num_roots[i] - $x) < 0.000001 {
            dup = 1;
        }
        i++;
    }
    if dup == 0 and sx_num_n < 32 {
        sx_num_n++;
        add $x to sx_num_roots;
    }
}

func sx_bisect(a, b, fa, expr, vname) {
    local lo = $a;
    local hi = $b;
    local flo = $fa;
    local root = 0;
    local i = 0;
    until i >= 50 or root != 0 {
        local m = (lo + hi) / 2;
        sx_eval_f m, $expr, $vname;
        if sx_fok == 0 {
            i = 60;
        } else {
            local fm = sx_fval;
            if abs(fm) <= 1e-12 or (hi - lo) <= 1e-12 {
                root = m;
            } elif (flo < 0 and fm > 0) or (flo > 0 and fm < 0) {
                hi = m;
            } else {
                lo = m;
                flo = fm;
            }
        }
        i++;
    }
    if root == 0 {
        root = (lo + hi) / 2;
    }
    return root;
}

proc sx_numeric_scan a, b, step, expr, vname {
    local prev_ok = 0;
    local px = 0;
    local pf = 0;
    local x = $a;
    until x > $b {
        sx_eval_f x, $expr, $vname;
        if sx_fok == 1 {
            local f = sx_fval;
            if abs(f) <= 1e-9 {
                sx_num_add x;
            }
            if prev_ok == 1 {
                if (pf < 0 and f > 0) or (pf > 0 and f < 0) {
                    local r = sx_bisect(px, x, pf, $expr, $vname);
                    sx_num_add r;
                }
            }
            prev_ok = 1;
            px = x;
            pf = f;
        } else {
            prev_ok = 0;
        }
        x = x + $step;
    }
}

# Numeric fallback for a single equation with only the target variable as a
# free symbol.  Returns 0 = not applicable, 1 = applicable but no real root
# found, 2 = roots are in sx_num_roots.  Periodic equations are left to the
# symbolic trig work (M2) instead of returning an arbitrary finite window.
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
    if sx_find_kind($e, K.Sin) != 0 or sx_find_kind($e, K.Cos) != 0 or sx_find_kind($e, K.Tan) != 0 {
        err = "";
        return 0;
    }
    sx_numeric_scan -20, 20, 0.25, $e, vn;
    sx_numeric_scan -100, -20, 1, $e, vn;
    sx_numeric_scan 20, 100, 1, $e, vn;
    if sx_num_n > 0 {
        err = "";
        return 2;
    }
    err = "";
        return 1;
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

# True when the expression contains sin/cos/tan.  The 2x2 numeric fallback
# declines periodic systems, matching the single-equation numeric policy.
func sys_has_trig(e) {
    if sx_find_kind($e, K.Sin) != 0 {
        return 1;
    }
    if sx_find_kind($e, K.Cos) != 0 {
        return 1;
    }
    if sx_find_kind($e, K.Tan) != 0 {
        return 1;
    }
    return 0;
}

# True when the expression contains a Float literal.  The 2x2 back
# substitution uses this to turn 2-exp(0.44) into a Float while leaving
# exact values such as 1/2 untouched.
func sys_has_float(e) {
    if $e == 0 {
        return 0;
    }
    delete sx_walk;
    local sp = 0;
    sp++;
    add $e to sx_walk;
    local found = 0;
    until sp == 0 or found == 1 {
        local n = sx_walk[sp];
        sp--;
        local k = nd_kind[n];
        if k == K.Float {
            found = 1;
        } elif k == K.Add or k == K.Mul or k == K.PowE {
            sp++;
            if sp > length(sx_walk) { add nd_b[n] to sx_walk; } else { sx_walk[sp] = nd_b[n]; }
            sp++;
            if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
        } elif k == K.Pow or k == K.Sqrt or k == K.Abs or k == K.Exp or k == K.Ln or k == K.Log or k == K.Sgn or (k >= K.Sin and k <= K.Atan) {
            sp++;
            if sp > length(sx_walk) { add nd_a[n] to sx_walk; } else { sx_walk[sp] = nd_a[n]; }
        }
    }
    return found;
}
