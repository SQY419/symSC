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
list sx_cstk;
list sx_term_stk;
list sx_terms;
list sx_fstk;
list sx_facs;
list sx_cands;
list sx_keep;
list sx_slots;
list sx_atom_names;
list sx_atom_nodes;
list sx_atom_stk;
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

list sxr_done;
list sxr_val;
list sxr_stk_node;
list sxr_stk_state;
var sxr_sp = 0;

var sxt_coef = 0;
var sxt_const = 0;
var sx_rad = 0;
var sx_coef = 0;
var sx_alpha = 0;
var sx_beta = 0;
var sx_log_k = 0;
var sx_log_ok = 0;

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

# ------------------------------------------------------- node replacement

proc sxr_push id, state {
    sxr_sp++;
    if sxr_sp > length(sxr_stk_node) {
        add $id to sxr_stk_node;
        add $state to sxr_stk_state;
    } else {
        sxr_stk_node[sxr_sp] = $id;
        sxr_stk_state[sxr_sp] = $state;
    }
}

proc sx_replace root, target, repl {
    if $root == 0 {
        sx_replace = 0;
    } elif $root == $target {
        sx_replace = $repl;
    } else {
        delete sxr_done;
        delete sxr_val;
        local i = 1;
        until i > node_count {
            add 0 to sxr_done;
            add 0 to sxr_val;
            i++;
        }
        delete sxr_stk_node;
        delete sxr_stk_state;
        sxr_sp = 0;
        sxr_push $root, 0;
        until sxr_sp == 0 or err != "" {
            local n = sxr_stk_node[sxr_sp];
            local st = sxr_stk_state[sxr_sp];
            sxr_sp--;
            if st == 0 {
                if sxr_done[n] == 0 {
                    if n == $target {
                        sxr_val[n] = $repl;
                        sxr_done[n] = 1;
                    } else {
                        local k = nd_kind[n];
                        if k == K.Add or k == K.Mul {
                            sxr_push n, 1;
                            sxr_push nd_b[n], 0;
                            sxr_push nd_a[n], 0;
                        } elif k == K.Pow {
                            sxr_push n, 1;
                            sxr_push nd_a[n], 0;
                        } elif k == K.PowE {
                            sxr_push n, 1;
                            sxr_push nd_b[n], 0;
                            sxr_push nd_a[n], 0;
                        } elif (k >= K.Sin and k <= K.Atan) or k == K.Sgn or k == K.Approx {
                            sxr_push n, 1;
                            sxr_push nd_a[n], 0;
                        } else {
                            sxr_val[n] = n;
                            sxr_done[n] = 1;
                        }
                    }
                }
            } else {
                if sxr_done[n] == 0 {
                    local k = nd_kind[n];
                    local d = n;
                    if k == K.Add {
                        mk_add sxr_val[nd_a[n]], sxr_val[nd_b[n]];
                        d = mk_add;
                    } elif k == K.Mul {
                        mk_mul sxr_val[nd_a[n]], sxr_val[nd_b[n]];
                        d = mk_mul;
                    } elif k == K.Pow {
                        mk_pow sxr_val[nd_a[n]], nd_num[n];
                        d = mk_pow;
                    } elif k == K.PowE {
                        mk_pow_expr sxr_val[nd_a[n]], sxr_val[nd_b[n]];
                        d = mk_pow_expr;
                    } elif (k >= K.Sin and k <= K.Atan) or k == K.Sgn or k == K.Approx {
                        mk_func k, sxr_val[nd_a[n]];
                        d = mk_func;
                    }
                    if d != 0 {
                        sxr_val[n] = d;
                    }
                    sxr_done[n] = 1;
                }
            }
        }
        if err != "" {
            sx_replace = 0;
        } else {
            sx_replace = sxr_val[$root];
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

proc sx_make_uval {
    local b = sx_beta;
    if b == 0 {
        mk_num 0, 1;
        b = mk_num;
    }
    mk_neg b;
    local nb = mk_neg;
    mk_pow sx_alpha, -1;
    local inv = mk_pow;
    if nb == 0 or inv == 0 {
        sx_uval = 0;
    } else {
        mk_mul nb, inv;
        local raw = mk_mul;
        if raw == 0 {
            sx_uval = 0;
        } else {
            local simp_res = solve_simp(raw);
            if err == "" and simp_res != 0 {
                sx_uval = simp_res;
            } else {
                err = "";
                sx_uval = raw;
            }
        }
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

# Branch lists are kept per recursion depth.  A child solve overwrites
# sx_branch, but the parent's slot must stay intact while it iterates.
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

proc sx_split_abs r {
    local a = sx_find_kind($r, K.Abs);
    if a == 0 {
        sx_split_abs = 0;
    } else {
        local arg = nd_a[a];
        sx_replace $r, a, arg;
        local b1 = sx_replace;
        mk_neg arg;
        local na = mk_neg;
        sx_replace $r, a, na;
        local b2 = sx_replace;
        if b1 == 0 or b2 == 0 or err != "" {
            err = "";
            sx_split_abs = 0;
        } else {
            delete sx_branch;
            sx_branch_n = 0;
            sx_add_branch b1;
            sx_add_branch b2;
            sx_split_abs = 1;
        }
    }
}

proc sx_term_sqrt t, vname {
    sx_term_sqrt = 0;
    sx_rad = 0;
    sx_coef = 0;
    if nd_kind[$t] == K.Sqrt {
        sx_rad = nd_a[$t];
        mk_num 1, 1;
        sx_coef = mk_num;
        sx_term_sqrt = 1;
    } elif nd_kind[$t] == K.Mul {
        sx_flatten_mul $t;
        local rad = 0;
        local coef = 0;
        mk_num 1, 1;
        coef = mk_num;
        local found = 0;
        local ok = 1;
        local i = 1;
        until i > length(sx_facs) or ok == 0 {
            local f = sx_facs[i];
            if nd_kind[f] == K.Sqrt {
                found++;
                rad = nd_a[f];
            } else {
                if sx_count_var(f, $vname) > 0 {
                    ok = 0;
                } else {
                    mk_mul coef, f;
                    coef = mk_mul;
                }
            }
            i++;
        }
        if ok == 1 and found == 1 {
            sx_rad = rad;
            sx_coef = coef;
            sx_term_sqrt = 1;
        }
    }
}

proc sx_split_sqrt r, vname {
    sx_collect_terms $r;
    local idx = 0;
    local i = 1;
    until i > length(sx_terms) or idx > 0 {
        sx_term_sqrt sx_terms[i], $vname;
        if sx_term_sqrt == 1 {
            idx = i;
        }
        i++;
    }
    if idx == 0 {
        sx_split_sqrt = 0;
    } else {
        local g = sx_rad;
        local coef = sx_coef;
        local rest = 0;
        i = 1;
        until i > length(sx_terms) {
            if i != idx {
                if rest == 0 {
                    rest = sx_terms[i];
                } else {
                    mk_add rest, sx_terms[i];
                    rest = mk_add;
                }
            }
            i++;
        }
        if rest == 0 {
            mk_num 0, 1;
            rest = mk_num;
        }
        mk_neg rest;
        local negrest = mk_neg;
        local rhs = negrest;
        if is_one(coef) == false {
            mk_pow coef, -1;
            local inv = mk_pow;
            mk_mul negrest, inv;
            rhs = mk_mul;
        }
        if rhs == 0 {
            sx_split_sqrt = 0;
        } else {
            mk_mul rhs, rhs;
            local sq = mk_mul;
            mk_neg sq;
            local nsq = mk_neg;
            mk_add g, nsq;
            local res = mk_add;
            if res == 0 or err != "" {
                err = "";
                sx_split_sqrt = 0;
            } else {
                delete sx_branch;
                sx_branch_n = 0;
                sx_add_branch res;
                sx_split_sqrt = 1;
            }
        }
    }
}

# --------------------------------------------------------- exp/log inversion

proc sx_int_log base, val {
    sx_log_ok = 0;
    sx_log_k = 0;
    if nd_kind[$base] == K.Num and nd_kind[$val] == K.Num and nd_den[$base] == 1 {
        local b = nd_num[$base];
        if b > 1 {
            local n = nd_num[$val];
            local d = nd_den[$val];
            local cur = 0;
            local sign = 1;
            local ok = 1;
            if n == 1 and d == 1 {
                cur = 1;
            } elif d == 1 and n > 1 {
                cur = n;
            } elif n == 1 and d > 1 {
                cur = d;
                sign = -1;
            } else {
                ok = 0;
            }
            local k = 0;
            until cur <= 1 or ok == 0 or k > 64 {
                if cur % b != 0 {
                    ok = 0;
                } else {
                    cur = cur / b;
                    k++;
                }
            }
            if ok == 1 and cur == 1 {
                sx_log_ok = 1;
                if sign == -1 {
                    sx_log_k = 0 - k;
                } else {
                    sx_log_k = k;
                }
            }
        }
    }
}

func sx_log_value(base, val) {
    if nd_kind[$base] == K.E {
        mk_func K.Ln, $val;
        return mk_func;
    }
    sx_int_log $base, $val;
    if sx_log_ok == 1 {
        mk_num sx_log_k, 1;
        return mk_num;
    }
    mk_func K.Ln, $val;
    local lnv = mk_func;
    mk_func K.Ln, $base;
    local lnb = mk_func;
    if lnv == 0 or lnb == 0 {
        return 0;
    }
    mk_pow lnb, -1;
    local inv = mk_pow;
    if inv == 0 {
        return 0;
    }
    mk_mul lnv, inv;
    return mk_mul;
}

func sx_sub(a, b) {
    if $b == 0 {
        return $a;
    }
    mk_neg $b;
    local nb = mk_neg;
    if nb == 0 {
        return $a;
    }
    mk_add $a, nb;
    return mk_add;
}

func sx_nth_root(val, n) {
    if $n == 2 {
        mk_func K.Sqrt, $val;
        return mk_func;
    }
    if $n > 1 and $n % 2 == 1 {
        sign_of $val;
        local s = sign_of;
        if s == -1 {
            mk_neg $val;
            local pos = mk_neg;
            mk_num 1, $n;
            local e = mk_num;
            mk_pow_expr pos, e;
            local r = mk_pow_expr;
            if r == 0 {
                return 0;
            }
            mk_neg r;
            return mk_neg;
        }
    }
    mk_num 1, $n;
    local e2 = mk_num;
    mk_pow_expr $val, e2;
    return mk_pow_expr;
}

proc sx_invert_pow base, n, val {
    sx_invert_pow = 0;
    if $n == 0 {
        sx_invert_pow = 2;
    } elif $n == 1 {
        local r1 = sx_sub($base, $val);
        if r1 == 0 {
            sx_invert_pow = 2;
        } else {
            sx_add_branch r1;
            sx_invert_pow = 1;
        }
    } elif $n < 0 {
        sx_invert_pow = 2;
    } elif $n % 2 == 0 {
        sign_of $val;
        local s = sign_of;
        if s == -1 {
            sx_invert_pow = 0;
        } elif s == 0 {
            sx_add_branch $base;
            sx_invert_pow = 1;
        } else {
            local root = sx_nth_root($val, $n);
            if root == 0 {
                sx_invert_pow = 2;
            } else {
                local b1 = sx_sub($base, root);
                mk_neg root;
                local nr = mk_neg;
                local b2 = sx_sub($base, nr);
                if b1 == 0 or b2 == 0 {
                    sx_invert_pow = 2;
                } else {
                    sx_add_branch b1;
                    sx_add_branch b2;
                    sx_invert_pow = 1;
                }
            }
        }
    } else {
        local root2 = sx_nth_root($val, $n);
        if root2 == 0 {
            sx_invert_pow = 2;
        } else {
            local b3 = sx_sub($base, root2);
            if b3 == 0 {
                sx_invert_pow = 2;
            } else {
                sx_add_branch b3;
                sx_invert_pow = 1;
            }
        }
    }
}

# --------------------------------------------------------- trig inversion

func sx_near(a, b) {
    return abs($a - $b) < 1e-12;
}

proc sx_pi_mul n, d {
    mk_num $n, $d;
    local c = mk_num;
    mk_var "pi";
    local p = mk_var;
    mk_mul c, p;
    sx_pi_mul = mk_mul;
}

func sx_sin_base(val, c) {
    if sx_near($c, 0) {
        mk_num 0, 1;
        return mk_num;
    }
    if sx_near($c, 1) {
        sx_pi_mul 1, 2;
        return sx_pi_mul;
    }
    if sx_near($c, -1) {
        sx_pi_mul -1, 2;
        return sx_pi_mul;
    }
    if sx_near($c, 0.5) {
        sx_pi_mul 1, 6;
        return sx_pi_mul;
    }
    if sx_near($c, -0.5) {
        sx_pi_mul -1, 6;
        return sx_pi_mul;
    }
    if sx_near($c, 0.7071067811865476) {
        sx_pi_mul 1, 4;
        return sx_pi_mul;
    }
    if sx_near($c, -0.7071067811865476) {
        sx_pi_mul -1, 4;
        return sx_pi_mul;
    }
    if sx_near($c, 0.8660254037844386) {
        sx_pi_mul 1, 3;
        return sx_pi_mul;
    }
    if sx_near($c, -0.8660254037844386) {
        sx_pi_mul -1, 3;
        return sx_pi_mul;
    }
    mk_func K.Asin, $val;
    return mk_func;
}

func sx_cos_base(val, c) {
    if sx_near($c, 1) {
        mk_num 0, 1;
        return mk_num;
    }
    if sx_near($c, 0) {
        sx_pi_mul 1, 2;
        return sx_pi_mul;
    }
    if sx_near($c, -1) {
        sx_pi_mul 1, 1;
        return sx_pi_mul;
    }
    if sx_near($c, 0.5) {
        sx_pi_mul 1, 3;
        return sx_pi_mul;
    }
    if sx_near($c, -0.5) {
        sx_pi_mul 2, 3;
        return sx_pi_mul;
    }
    if sx_near($c, 0.7071067811865476) {
        sx_pi_mul 1, 4;
        return sx_pi_mul;
    }
    if sx_near($c, -0.7071067811865476) {
        sx_pi_mul 3, 4;
        return sx_pi_mul;
    }
    if sx_near($c, 0.8660254037844386) {
        sx_pi_mul 1, 6;
        return sx_pi_mul;
    }
    if sx_near($c, -0.8660254037844386) {
        sx_pi_mul 5, 6;
        return sx_pi_mul;
    }
    mk_func K.Acos, $val;
    return mk_func;
}

func sx_tan_base(val, c) {
    if sx_near($c, 0) {
        mk_num 0, 1;
        return mk_num;
    }
    if sx_near($c, 1) {
        sx_pi_mul 1, 4;
        return sx_pi_mul;
    }
    if sx_near($c, -1) {
        sx_pi_mul -1, 4;
        return sx_pi_mul;
    }
    if sx_near($c, 1.7320508075688772) {
        sx_pi_mul 1, 3;
        return sx_pi_mul;
    }
    if sx_near($c, -1.7320508075688772) {
        sx_pi_mul -1, 3;
        return sx_pi_mul;
    }
    if sx_near($c, 0.5773502691896258) {
        sx_pi_mul 1, 6;
        return sx_pi_mul;
    }
    if sx_near($c, -0.5773502691896258) {
        sx_pi_mul -1, 6;
        return sx_pi_mul;
    }
    mk_func K.Atan, $val;
    return mk_func;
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

func sx_apply_linear(expr, a, b) {
    local num = 0;
    if $b == 0 or is_zero($b) {
        num = $expr;
    } else {
        mk_neg $b;
        local nb = mk_neg;
        mk_add $expr, nb;
        num = mk_add;
    }
    if num == 0 {
        return 0;
    }
    if is_zero(num) {
        mk_num 0, 1;
        return mk_num;
    }
    mk_pow $a, -1;
    local inv = mk_pow;
    mk_mul num, inv;
    local raw = mk_mul;
    if raw == 0 {
        return 0;
    }
    local s = solve_simp(raw);
    if err == "" and s != 0 {
        return s;
    }
    err = "";
    return raw;
}

func sx_norm_angle(base, tnode, tval) {
    eval_expr $base;
    if err != "" {
        err = "";
        return $base;
    }
    local v = eval_expr;
    local cur = $base;
    local i = 0;
    until v >= 0 or i >= 2 {
        mk_add cur, $tnode;
        cur = mk_add;
        v = v + $tval;
        i++;
    }
    return cur;
}

func sx_trig_family(base, period, kval, a, b) {
    local sum = 0;
    if is_zero($kval) {
        sum = $base;
    } else {
        mk_mul $period, $kval;
        local pk = mk_mul;
        mk_add $base, pk;
        sum = mk_add;
    }
    return sx_apply_linear(sum, $a, $b);
}

func sx_trig_enum(base, tnode, tval, lo, hi, a, b, av, bv) {
    eval_expr $base;
    if err != "" {
        err = "";
        return 2;
    }
    local bval = eval_expr;
    if $av == 0 {
        return 2;
    }
    local dx = $tval / $av;
    local x0 = (bval - $bv) / $av;
    local kmin = 0;
    local kmax = 0;
    if dx > 0 {
        kmin = ceil(($lo - x0) / dx);
        kmax = floor(($hi - x0) / dx);
    } else {
        kmin = ceil(($hi - x0) / dx);
        kmax = floor(($lo - x0) / dx);
    }
    if kmin < -512 {
        kmin = -512;
    }
    if kmax > 512 {
        kmax = 512;
    }
    if kmax < kmin {
        return 0;
    }
    if kmax - kmin > 512 {
        return 2;
    }
    local cnt = 0;
    local k = kmin;
    until k > kmax {
        mk_num k, 1;
        local kn = mk_num;
        local root = sx_trig_family($base, $tnode, kn, $a, $b);
        if root != 0 {
            sx_direct_add root;
            cnt = 1;
        }
        k++;
    }
    if cnt == 1 {
        return 1;
    }
    return 0;
}

func sx_trig_append(u, val, vname) {
    local kind = nd_kind[$u];
    local arg = nd_a[$u];
    sx_linear_u arg, $vname;
    if sx_linear_u != 1 {
        return 2;
    }
    local a = sx_alpha;
    local b = sx_beta;
    eval_expr a;
    if err != "" {
        err = "";
        return 2;
    }
    local av = eval_expr;
    eval_expr b;
    if err != "" {
        err = "";
        return 2;
    }
    local bv = eval_expr;
    eval_expr $val;
    if err != "" {
        err = "";
        return 2;
    }
    local cv = eval_expr;
    if (kind == K.Sin or kind == K.Cos) and abs(cv) > 1.0000000001 {
        return 0;
    }
    local b1 = 0;
    local b2 = 0;
    if kind == K.Sin {
        b1 = sx_sin_base($val, cv);
        sx_pi_mul 1, 1;
        local pi1 = sx_pi_mul;
        mk_neg b1;
        local nb1 = mk_neg;
        mk_add pi1, nb1;
        b2 = mk_add;
    } elif kind == K.Cos {
        b1 = sx_cos_base($val, cv);
        mk_neg b1;
        b2 = mk_neg;
    } else {
        b1 = sx_tan_base($val, cv);
    }
    if b1 == 0 or (kind != K.Tan and b2 == 0) {
        return 2;
    }
    local tnode = 0;
    local tval = 0;
    local lo = 0;
    local hi = 0;
    if kind == K.Tan {
        sx_pi_mul 1, 1;
        tnode = sx_pi_mul;
        tval = 3.141592653589793;
        lo = 0;
        hi = 3.141592652589793;
    } else {
        sx_pi_mul 2, 1;
        tnode = sx_pi_mul;
        tval = 6.283185307179586;
        lo = 0;
        hi = 6.283185306179586;
    }
    if solve_all == 1 {
        mk_var "_k";
        local kv = mk_var;
        local cnt = 0;
        local g1 = sx_norm_angle(b1, tnode, tval);
        local f1 = sx_trig_family(g1, tnode, kv, a, b);
        if f1 != 0 {
            sx_direct_add f1;
            cnt = 1;
        }
        if kind != K.Tan {
            local g2 = sx_norm_angle(b2, tnode, tval);
            local f2 = sx_trig_family(g2, tnode, kv, a, b);
            if f2 != 0 {
                sx_direct_add f2;
                cnt = 1;
            }
        }
        if cnt == 1 {
            return 1;
        }
        return 0;
    }
    local s1 = sx_trig_enum(b1, tnode, tval, lo, hi, a, b, av, bv);
    if s1 == 2 {
        return 2;
    }
    local found = s1;
    if kind != K.Tan {
        local s2 = sx_trig_enum(b2, tnode, tval, lo, hi, a, b, av, bv);
        if s2 == 2 {
            return 2;
        }
        if s2 == 1 {
            found = 1;
        }
    }
    return found;
}

proc sx_invert_append u, val, vname {
    sx_invert_append = 2;
    local k = nd_kind[$u];
    if k == K.Exp {
        sign_of $val;
        local s = sign_of;
        if s == -1 or s == 0 {
            sx_invert_append = 0;
        } else {
            local arg = nd_a[$u];
            mk_func K.Ln, $val;
            local inv = mk_func;
            if inv == 0 {
                sx_invert_append = 2;
            } else {
                local r = sx_sub(arg, inv);
                if r == 0 {
                    sx_invert_append = 2;
                } else {
                    sx_add_branch r;
                    sx_invert_append = 1;
                }
            }
        }
    } elif k == K.Ln {
        local arg2 = nd_a[$u];
        mk_func K.Exp, $val;
        local inv2 = mk_func;
        if inv2 == 0 {
            sx_invert_append = 2;
        } else {
            local r2 = sx_sub(arg2, inv2);
            if r2 == 0 {
                sx_invert_append = 2;
            } else {
                sx_add_branch r2;
                sx_invert_append = 1;
            }
        }
    } elif k == K.Sqrt {
        sign_of $val;
        local s2 = sign_of;
        if s2 == -1 {
            sx_invert_append = 0;
        } else {
            local arg3 = nd_a[$u];
            mk_mul $val, $val;
            local sq = mk_mul;
            local r3 = sx_sub(arg3, sq);
            if r3 == 0 {
                sx_invert_append = 2;
            } else {
                sx_add_branch r3;
                sx_invert_append = 1;
            }
        }
    } elif k == K.Abs {
        sign_of $val;
        local s3 = sign_of;
        if s3 == -1 {
            sx_invert_append = 0;
        } else {
            local arg4 = nd_a[$u];
            local r4 = sx_sub(arg4, $val);
            mk_neg $val;
            local nv = mk_neg;
            mk_add arg4, nv;
            local r5 = mk_add;
            if r4 == 0 or r5 == 0 {
                sx_invert_append = 2;
            } else {
                sx_add_branch r4;
                sx_add_branch r5;
                sx_invert_append = 1;
            }
        }
    } elif k == K.Sin or k == K.Cos or k == K.Tan {
        sx_invert_append = sx_trig_append($u, $val, $vname);
    } elif k == K.Pow {
        sx_invert_pow nd_a[$u], nd_num[$u], $val;
        sx_invert_append = sx_invert_pow;
    } elif k == K.PowE {
        local base = nd_a[$u];
        local ex = nd_b[$u];
        local bv = sx_count_var(base, $vname);
        local ev = sx_count_var(ex, $vname);
        if bv > 0 and ev == 0 {
            if nd_kind[ex] == K.Num and nd_den[ex] == 1 {
                sx_invert_pow base, nd_num[ex], $val;
                sx_invert_append = sx_invert_pow;
            } else {
                sx_invert_append = 2;
            }
        } elif ev > 0 and bv == 0 {
            sign_of $val;
            local sv = sign_of;
            sign_of base;
            local sb = sign_of;
            if sv == -1 or sv == 0 {
                sx_invert_append = 0;
            } elif sb == -1 or sb == 0 {
                sx_invert_append = 2;
            } elif is_one(base) {
                sx_invert_append = 2;
            } else {
                local lv = sx_log_value(base, $val);
                if lv == 0 {
                    sx_invert_append = 2;
                } else {
                    local r6 = sx_sub(ex, lv);
                    if r6 == 0 {
                        sx_invert_append = 2;
                    } else {
                        sx_add_branch r6;
                        sx_invert_append = 1;
                    }
                }
            }
        } else {
            sx_invert_append = 2;
        }
    }
}

proc sx_collect_candidates root, vname, mode {
    delete sx_cands;
    if $root != 0 {
        delete sx_cstk;
        local sp = 0;
        sp++;
        add $root to sx_cstk;
        until sp == 0 {
            local n = sx_cstk[sp];
            sp--;
            local k = nd_kind[n];
            local wanted = 0;
            if $mode == 1 {
                if k == K.Sin or k == K.Cos or k == K.Tan {
                    wanted = 1;
                }
            } else {
                if k == K.Exp or k == K.Ln or k == K.Sqrt or k == K.Abs or k == K.Sin or k == K.Cos or k == K.Tan or k == K.Pow or k == K.PowE {
                    wanted = 1;
                }
            }
            if wanted == 1 {
                if sx_count_var(n, $vname) == 1 {
                    local dup = 0;
                    local j = 1;
                    until j > length(sx_cands) {
                        if sx_cands[j] == n {
                            dup = 1;
                        }
                        j++;
                    }
                    if dup == 0 {
                        add n to sx_cands;
                    }
                }
            }
            if k == K.Add or k == K.Mul {
                sp++;
                if sp > length(sx_cstk) { add nd_b[n] to sx_cstk; } else { sx_cstk[sp] = nd_b[n]; }
                sp++;
                if sp > length(sx_cstk) { add nd_a[n] to sx_cstk; } else { sx_cstk[sp] = nd_a[n]; }
            } elif k == K.Pow {
                sp++;
                if sp > length(sx_cstk) { add nd_a[n] to sx_cstk; } else { sx_cstk[sp] = nd_a[n]; }
            } elif k == K.PowE {
                sp++;
                if sp > length(sx_cstk) { add nd_b[n] to sx_cstk; } else { sx_cstk[sp] = nd_b[n]; }
                sp++;
                if sp > length(sx_cstk) { add nd_a[n] to sx_cstk; } else { sx_cstk[sp] = nd_a[n]; }
            } elif k >= K.Sin and k <= K.Atan {
                sp++;
                if sp > length(sx_cstk) { add nd_a[n] to sx_cstk; } else { sx_cstk[sp] = nd_a[n]; }
            } elif k == K.Sgn or k == K.Approx {
                sp++;
                if sp > length(sx_cstk) { add nd_a[n] to sx_cstk; } else { sx_cstk[sp] = nd_a[n]; }
            }
        }
    }
}

var sx_abs_bignum = 0;

func sx_has_hard(root) {
    local found = false;
    if $root != 0 {
        delete sx_walk;
        local sp = 0;
        sp++;
        add $root to sx_walk;
        until sp == 0 or found == true {
            local n = sx_walk[sp];
            sp--;
            local k = nd_kind[n];
            if (k >= K.Sin and k <= K.Atan) or k == K.E or k == K.Pi or k == K.PowE or k == K.Sgn or k == K.Unknown or k == K.Approx or (sx_abs_bignum == 1 and (k == K.Big or k == K.BigFloat or k == K.Float)) {
                found = true;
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
            }
        }
    }
    return found;
}

func sx_is_atom(n, vname) {
    if sx_count_var($n, $vname) > 0 {
        return false;
    }
    local k = nd_kind[$n];
    if k == K.Big or k == K.BigFloat or k == K.Float {
        if sx_abs_bignum == 1 {
            return true;
        }
        return false;
    }
    if k == K.Num or k == K.Var {
        return false;
    }
    if k == K.Add or k == K.Mul or k == K.Pow {
        return sx_has_hard($n);
    }
    return true;
}

proc sx_collect_atoms root, vname {
    delete sx_atom_names;
    delete sx_atom_nodes;
    sx_atom_n = 0;
    if $root != 0 {
        delete sx_atom_stk;
        local sp = 0;
        sp++;
        add $root to sx_atom_stk;
        until sp == 0 {
            local n = sx_atom_stk[sp];
            sp--;
            if sx_is_atom(n, $vname) == true {
                sx_atom_n++;
                add n to sx_atom_nodes;
                add ("_p" & sx_atom_n) to sx_atom_names;
            } else {
                local k = nd_kind[n];
                if k == K.Add or k == K.Mul {
                    sp++;
                    if sp > length(sx_atom_stk) { add nd_b[n] to sx_atom_stk; } else { sx_atom_stk[sp] = nd_b[n]; }
                    sp++;
                    if sp > length(sx_atom_stk) { add nd_a[n] to sx_atom_stk; } else { sx_atom_stk[sp] = nd_a[n]; }
                } elif k == K.Pow {
                    sp++;
                    if sp > length(sx_atom_stk) { add nd_a[n] to sx_atom_stk; } else { sx_atom_stk[sp] = nd_a[n]; }
                } elif k == K.PowE {
                    sp++;
                    if sp > length(sx_atom_stk) { add nd_b[n] to sx_atom_stk; } else { sx_atom_stk[sp] = nd_b[n]; }
                    sp++;
                    if sp > length(sx_atom_stk) { add nd_a[n] to sx_atom_stk; } else { sx_atom_stk[sp] = nd_a[n]; }
                } elif k >= K.Sin and k <= K.Atan {
                    sp++;
                    if sp > length(sx_atom_stk) { add nd_a[n] to sx_atom_stk; } else { sx_atom_stk[sp] = nd_a[n]; }
                } elif k == K.Sgn or k == K.Approx {
                    sp++;
                    if sp > length(sx_atom_stk) { add nd_a[n] to sx_atom_stk; } else { sx_atom_stk[sp] = nd_a[n]; }
                }
            }
        }
    }
}

proc sx_abstract root, vname {
    sx_abstract = $root;
    sx_atom_used = 0;
    if $root != 0 {
        sx_collect_atoms $root, $vname;
        if sx_atom_n > 0 {
            local r = $root;
            local i = 1;
            until i > sx_atom_n or err != "" {
                mk_var sx_atom_names[i];
                local av = mk_var;
                sx_replace r, sx_atom_nodes[i], av;
                if sx_replace == 0 {
                    err = "";
                    i = sx_atom_n + 1;
                } else {
                    r = sx_replace;
                    i++;
                }
            }
            if err == "" {
                sx_abstract = r;
                sx_atom_used = 1;
            } else {
                err = "";
            }
        }
    }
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

proc sx_try_subst r, vname {
    sx_try_subst = 0;
    sx_collect_candidates $r, $vname, 0;
    local i = 1;
    until i > length(sx_cands) or sx_try_subst == 1 {
        local u = sx_cands[i];
        mk_var "_su";
        local sv = mk_var;
        sx_replace $r, u, sv;
        local ru = sx_replace;
        if ru != 0 and err == "" and sx_count_var(ru, $vname) == 0 {
            sx_linear_u ru, "_su";
            if sx_linear_u == 1 {
                sx_make_uval;
                if sx_uval != 0 {
                    sx_u = u;
                    sx_submode = 1;
                    sx_ru = 0;
                    sx_try_subst = 1;
                }
            } else {
                err = "";
                collect_vars_ast ru;
                pv_add "_su";
                poly_from_ast ru;
                if poly_ok and err == "" and pv_index($vname) == 0 and pv_index("_su") > 0 {
                    if sx_deg_in(poly_from_ast, "_su") >= 1 {
                        sx_u = u;
                        sx_submode = 2;
                        sx_ru = ru;
                        sx_try_subst = 1;
                    }
                }
            }
        }
        if err != "" {
            err = "";
        }
        i++;
    }
}

proc sx_try_trig r, vname {
    sx_try_trig = 0;
    sx_collect_candidates $r, $vname, 1;
    local i = 1;
    until i > length(sx_cands) or sx_try_trig == 1 {
        local u = sx_cands[i];
        mk_var "_su";
        local sv = mk_var;
        sx_replace $r, u, sv;
        local ru = sx_replace;
        if ru != 0 and err == "" and sx_count_var(ru, $vname) == 0 {
            sx_linear_u ru, "_su";
            if sx_linear_u == 1 {
                sx_make_uval;
                if sx_uval != 0 {
                    sx_u = u;
                    sx_submode = 1;
                    sx_ru = 0;
                    sx_try_trig = 1;
                }
            } else {
                err = "";
                collect_vars_ast ru;
                pv_add "_su";
                poly_from_ast ru;
                if poly_ok and err == "" and pv_index($vname) == 0 and pv_index("_su") > 0 {
                    if sx_deg_in(poly_from_ast, "_su") >= 1 {
                        sx_u = u;
                        sx_submode = 2;
                        sx_ru = ru;
                        sx_try_trig = 1;
                    }
                }
            }
        }
        if err != "" {
            err = "";
        }
        i++;
    }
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

func solve_u() {
    return sx_u;
}

func solve_submode() {
    return sx_submode;
}

func solve_uval() {
    return sx_uval;
}

func solve_ru() {
    return sx_ru;
}

func solve_poly_expr() {
    return sx_poly;
}

proc solve_invert_one u, val, vname, depth {
    delete sx_branch;
    delete sx_direct;
    delete sx_direct_vals;
    delete sx_direct_num;
    sx_direct_n = 0;
    sx_branch_n = 0;
    sx_invert_append $u, $val, $vname;
    solve_invert_one = sx_invert_append;
    if err != "" {
        err = "";
        solve_invert_one = 2;
    }
    sx_set_branch $depth;
}

proc solve_invert_list u, roots, vname, depth {
    delete sx_branch;
    delete sx_direct;
    delete sx_direct_vals;
    delete sx_direct_num;
    sx_direct_n = 0;
    sx_branch_n = 0;
    local st = 1;
    local any = 0;
    if $roots == 0 or nd_kind[$roots] != K.List {
        sx_invert_append $u, $roots, $vname;
        st = sx_invert_append;
        if st == 1 {
            any = 1;
        }
    } else {
        local n = nd_den[$roots];
        local off = nd_num[$roots];
        local i = 1;
        until i > n {
            local r = ct_elems[off + i - 1];
            sx_invert_append $u, r, $vname;
            if sx_invert_append == 2 {
                st = 2;
            } elif sx_invert_append == 1 {
                any = 1;
            }
            i++;
        }
    }
    if err != "" {
        err = "";
        st = 2;
    }
    if st == 2 {
        solve_invert_list = 2;
    } elif any == 1 {
        solve_invert_list = 1;
    } else {
        solve_invert_list = 0;
    }
    sx_set_branch $depth;
}

func solve_prep(e, vname, depth) {
    poly_reset;
    delete sx_branch;
    sx_branch_n = 0;
    sx_u = 0;
    sx_submode = 0;
    sx_uval = 0;
    sx_ru = 0;
    sx_poly = 0;
    sx_atom_used = 0;
    local vn = norm_ident($vname);
    local r = $e;
    if r == 0 {
        return 0;
    }
    # Try coefficient abstraction on the raw residual first: a linear or
    # quadratic equation whose coefficients contain exp/log constants
    # (e.g. x - ln(10)/ln(2)) should not be pushed through the rational
    # normalizer, which would only add denominator structure.
    sx_abstract r, vn;
    if sx_atom_used == 1 and sx_abstract != 0 and sx_abstract != r {
        collect_vars_ast sx_abstract;
        pv_add vn;
        poly_from_ast sx_abstract;
        if poly_ok and err == "" {
            sx_poly = sx_abstract;
            return 1;
        }
        if err != "" {
            err = "";
        }
        sx_atom_used = 0;
    }
    combine_fractions r;
    if err == "" and combine_fractions != 0 {
        r = combine_fractions;
    }
    if err != "" {
        err = "";
        r = $e;
    }
    local r_raw = r;
    tf_split r;
    if err == "" and tf_den != 0 and is_one(tf_den) == false {
        sx_add_den tf_den;
        r = tf_num;
    }
    if err != "" {
        err = "";
        r = r_raw;
    }
    ng_try_cancel_fraction r_raw;
    if err == "" and ng_try_cancel_fraction != 0 and ng_try_cancel_fraction != r_raw {
        local rc = ng_try_cancel_fraction;
        tf_split rc;
        if err == "" and tf_num != 0 {
            if tf_den != 0 and is_one(tf_den) == false {
                sx_add_den tf_den;
            }
            r = tf_num;
        }
    }
    if err != "" {
        err = "";
    }
    local ex_eq = sx_try_exp_eq(r);
    if ex_eq != 0 {
        r = ex_eq;
    }

    collect_vars_ast r;
    pv_add vn;
    poly_from_ast r;
    if poly_ok and err == "" {
        sx_poly = r;
        return 1;
    }
    if err != "" {
        err = "";
    }
    sx_try_trig r, vn;
    if sx_try_trig == 1 {
        return 5;
    }
    sx_abs_bignum = 1;
    sx_abstract r, vn;
    sx_abs_bignum = 0;
    if sx_atom_used == 1 and sx_abstract != 0 and sx_abstract != r {
        collect_vars_ast sx_abstract;
        pv_add vn;
        poly_from_ast sx_abstract;
        if poly_ok and err == "" {
            sx_poly = sx_abstract;
            return 1;
        }
        if err != "" {
            err = "";
        }
        sx_atom_used = 0;
    }
    expand_expr r;
    local re = r;
    if err == "" and expand_expr != 0 {
        re = expand_expr;
    }
    if err != "" {
        err = "";
        re = r;
    }
    collect_vars_ast re;
    pv_add vn;
    poly_from_ast re;
    if poly_ok and err == "" {
        sx_poly = re;
        return 1;
    }
    if err != "" {
        err = "";
    }
    r = re;
    if sx_find_kind(r, K.Abs) != 0 {
        sx_split_abs r;
        if sx_split_abs == 1 {
            sx_set_branch $depth;
            return 2;
        }
        if err != "" {
            err = "";
        }
    }
    if sx_find_kind(r, K.Sqrt) != 0 {
        sx_split_sqrt r, vn;
        if sx_split_sqrt == 1 {
            sx_set_branch $depth;
            return 2;
        }
        if err != "" {
            err = "";
        }
    }
    sx_try_subst r, vn;
    if sx_try_subst == 1 {
        return 5;
    }
    if err != "" {
        err = "";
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
#   1 = verified zero, 0 = verified nonzero/domain error, 2 = cannot evaluate
func sx_eval_at(cand, expr, vname) {
    err = "";
    eval_expr $cand;
    if err != "" {
        local em = err;
        err = "";
        if sx_is_unassigned(em) == true {
            return 2;
        }
        return 0;
    }
    local cv = eval_expr;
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
        return 0;
    }
    local rv = eval_expr;
    env_clear;
    if is_finite_num(rv) and abs(rv) <= 1e-7 {
        return 1;
    }
    return 0;
}

list sx_pvars;

func sx_split_exp_term(t) {
    # Extract (coef, exp_arg) when t = c * exp(A) or c * e^A, returning exp_arg;
    # sets sx_coef to c (AST node). Returns 0 when not exponential.
    local cur = $t;
    local c = 0;
    local exp_arg = 0;
    if nd_kind[cur] == K.Exp {
        exp_arg = nd_a[cur];
        mk_num 1, 1;
        c = mk_num;
    } elif nd_kind[cur] == K.PowE and nd_kind[nd_a[cur]] == K.E {
        exp_arg = nd_b[cur];
        mk_num 1, 1;
        c = mk_num;
    } elif nd_kind[cur] == K.Mul {
        local a = nd_a[cur];
        local b = nd_b[cur];
        if nd_kind[a] == K.Exp {
            exp_arg = nd_a[a];
            c = b;
        } elif nd_kind[b] == K.Exp {
            exp_arg = nd_a[b];
            c = a;
        } elif nd_kind[a] == K.PowE and nd_kind[nd_a[a]] == K.E {
            exp_arg = nd_b[a];
            c = b;
        } elif nd_kind[b] == K.PowE and nd_kind[nd_a[b]] == K.E {
            exp_arg = nd_b[b];
            c = a;
        }
    }
    if exp_arg == 0 or c == 0 or sx_find_kind(c, K.Var) != 0 {
        return 0;
    }
    sx_coef = c;
    return exp_arg;
}

func sx_try_exp_eq(r) {
    if $r == 0 or nd_kind[$r] != K.Add { return 0; }
    sx_collect_terms $r;
    if length(sx_terms) != 2 { return 0; }
    local a1 = sx_split_exp_term(sx_terms[1]);
    if a1 == 0 { return 0; }
    local c1 = sx_coef;
    local a2 = sx_split_exp_term(sx_terms[2]);
    if a2 == 0 { return 0; }
    local c2 = sx_coef;
    mk_neg c2;
    mk_pow c1, -1;
    mk_mul mk_neg, mk_pow;
    rules_simplify mk_mul;
    local ratio = rules_simplify;
    if err != "" or ratio == 0 { err = ""; return 0; }
    sign_of ratio;
    if sign_of != 1 { return 0; }
    mk_neg a2;
    mk_add a1, mk_neg;
    local diff = mk_add;
    if is_one(ratio) {
        return diff;
    }
    mk_func K.Ln, ratio;
    mk_neg mk_func;
    mk_add diff, mk_neg;
    return mk_add;
}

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
    sign_of $ast;
    local sg = sign_of;
    if $is_den == 0 {
        if sg == 1 or sg == -1 { return -1; }
    } else {
        if sg == 0 { return -1; }
        if sg == 1 or sg == -1 { return 1; }
    }
    local np = sx_collect_pvars($ast);
    if np == 0 {
        return -1;
    }
    local valid_cnt = 0;
    local zero_cnt = 0;
    local nz_cnt = 0;
    local s = 1;
    until s > 4 {
        env_clear;
        local j = 1;
        until j > np {
            local pv = 1.37;
            if s == 1 { pv = 1.37 + 0.31 * (j - 1); }
            elif s == 2 { pv = -1.73 - 0.29 * (j - 1); }
            elif s == 3 {
                if j % 2 == 1 { pv = 2.11 + 0.19 * j; } else { pv = -0.79 - 0.23 * j; }
            } else {
                if j % 2 == 1 { pv = -2.41 - 0.17 * j; } else { pv = 0.67 + 0.37 * j; }
            }
            env_set sx_pvars[j], pv;
            j++;
        }
        err = "";
        eval_expr $ast;
        if err == "" and is_finite_num(eval_expr) {
            valid_cnt++;
            local av = abs(eval_expr);
            if av <= 1e-7 { zero_cnt++; }
            elif av > 1e-6 { nz_cnt++; }
        } else {
            err = "";
        }
        env_clear;
        s++;
    }
    if $is_den == 0 {
        if zero_cnt > 0 { return 1; }
        if valid_cnt == 0 or nz_cnt > 0 { return -1; }
        return 0;
    }
    if valid_cnt == 0 or nz_cnt == 0 or zero_cnt >= 2 { return -1; }
    return 1;
}

list sx_el_n;
list sx_el_p;
list sx_el_fac;
var sx_el_ok = 0;
var sx_el_sgn = 0;
var sx_el_log = 0;

proc sx_eval_log_term t {
    sx_el_ok = 1;
    sx_el_sgn = 1;
    sx_el_log = 0;
    if $t == 0 { sx_el_ok = 0; }
    else {
        delete sx_el_n;
        delete sx_el_p;
        local sp = 1;
        add $t to sx_el_n;
        add 1 to sx_el_p;
        until sp == 0 or sx_el_ok == 0 {
            local cur = sx_el_n[sp];
            local pw = sx_el_p[sp];
            sp--;
            if cur == 0 {
                sx_el_ok = 0;
            } elif pw == 0 {
                # factor^0 == 1
            } else {
                local k = nd_kind[cur];
                if k == K.Mul {
                    sp++;
                    if sp > length(sx_el_n) { add nd_b[cur] to sx_el_n; add pw to sx_el_p; }
                    else { sx_el_n[sp] = nd_b[cur]; sx_el_p[sp] = pw; }
                    sp++;
                    if sp > length(sx_el_n) { add nd_a[cur] to sx_el_n; add pw to sx_el_p; }
                    else { sx_el_n[sp] = nd_a[cur]; sx_el_p[sp] = pw; }
                } elif k == K.Pow {
                    sp++;
                    if sp > length(sx_el_n) { add nd_a[cur] to sx_el_n; add (pw * nd_num[cur]) to sx_el_p; }
                    else { sx_el_n[sp] = nd_a[cur]; sx_el_p[sp] = pw * nd_num[cur]; }
                } elif k == K.Sqrt {
                    sp++;
                    if sp > length(sx_el_n) { add nd_a[cur] to sx_el_n; add (pw * 0.5) to sx_el_p; }
                    else { sx_el_n[sp] = nd_a[cur]; sx_el_p[sp] = pw * 0.5; }
                } elif k == K.Exp {
                    err = "";
                    eval_expr nd_a[cur];
                    if err == "" and is_finite_num(eval_expr) {
                        sx_el_log += pw * eval_expr;
                    } else {
                        err = "";
                        sx_el_ok = 0;
                    }
                } elif k == K.PowE and nd_kind[nd_a[cur]] == K.E {
                    err = "";
                    eval_expr nd_b[cur];
                    if err == "" and is_finite_num(eval_expr) {
                        sx_el_log += pw * eval_expr;
                    } else {
                        err = "";
                        sx_el_ok = 0;
                    }
                } elif k == K.PowE {
                    err = "";
                    eval_expr nd_a[cur];
                    local va = eval_expr;
                    if err == "" and is_finite_num(va) and va > 0 {
                        eval_expr nd_b[cur];
                        local vb = eval_expr;
                        if err == "" and is_finite_num(vb) {
                            sx_el_log += pw * vb * ln(va);
                        } else {
                            err = "";
                            sx_el_ok = 0;
                        }
                    } else {
                        err = "";
                        sx_el_ok = 0;
                    }
                } else {
                    err = "";
                    eval_expr cur;
                    if err != "" or not is_finite_num(eval_expr) {
                        err = "";
                        sx_el_ok = 0;
                    } else {
                        local v = eval_expr;
                        if v == 0 {
                            if pw > 0 {
                                sx_el_sgn = 0;
                                sp = 0;
                            } else {
                                sx_el_ok = 0;
                            }
                        } else {
                            if v < 0 {
                                if pw != floor(pw) {
                                    sx_el_ok = 0;
                                } elif abs(pw) % 2 == 1 {
                                    sx_el_sgn = -sx_el_sgn;
                                }
                            }
                            if sx_el_ok == 1 {
                                sx_el_log += pw * ln(abs(v));
                            }
                        }
                    }
                }
            }
        }
    }
}

func sx_check_exp_cancel(e) {
    if $e == 0 { return 0; }
    if nd_kind[$e] == K.Add {
        sx_collect_terms $e;
        if length(sx_terms) == 2 {
            local t1 = sx_terms[1];
            local t2 = sx_terms[2];
            sx_eval_log_term t1;
            if sx_el_ok == 1 {
                local s1 = sx_el_sgn;
                local l1 = sx_el_log;
                sx_eval_log_term t2;
                if sx_el_ok == 1 {
                    local s2 = sx_el_sgn;
                    local l2 = sx_el_log;
                    if s1 == 0 and s2 == 0 { return 1; }
                    if s1 == -s2 and s1 != 0 {
                        if abs(l1 - l2) <= 1e-9 { return 1; }
                        if abs(l1 - l2) > 1e-6 { return -1; }
                        return 0;
                    }
                    if s1 == s2 and s1 != 0 { return -1; }
                }
            }
        }
        return 0;
    }
    if nd_kind[$e] == K.Mul {
        delete sx_el_fac;
        delete sx_walk;
        local sp = 1;
        add $e to sx_walk;
        until sp == 0 {
            local x = sx_walk[sp];
            sp--;
            if x != 0 and nd_kind[x] == K.Mul {
                sp++;
                if sp > length(sx_walk) { add nd_b[x] to sx_walk; } else { sx_walk[sp] = nd_b[x]; }
                sp++;
                if sp > length(sx_walk) { add nd_a[x] to sx_walk; } else { sx_walk[sp] = nd_a[x]; }
            } elif x != 0 {
                add x to sx_el_fac;
            }
        }
        local has_zero = 0;
        local any_bad = 0;
        local all_nz = 1;
        local fi = 1;
        until fi > length(sx_el_fac) {
            local f = sx_el_fac[fi];
            if nd_kind[f] == K.Add {
                local cc = sx_check_exp_cancel(f);
                if cc == 1 { has_zero = 1; all_nz = 0; }
                elif cc != -1 { all_nz = 0; }
            } else {
                sx_eval_log_term f;
                if sx_el_ok == 0 {
                    any_bad = 1;
                    all_nz = 0;
                } elif sx_el_sgn == 0 {
                    has_zero = 1;
                    all_nz = 0;
                }
            }
            fi++;
        }
        if has_zero == 1 and any_bad == 0 { return 1; }
        if all_nz == 1 { return -1; }
    }
    return 0;
}

func sys_check_param(e) {
    local ex_diff = sx_try_exp_eq($e);
    if ex_diff != 0 {
        eval_expr ex_diff;
        if err == "" and is_finite_num(eval_expr) {
            if abs(eval_expr) <= 1e-8 { return 1; }
            return -1;
        }
        err = "";
    }
    if sx_collect_pvars($e) == 0 {
        local ce = sx_check_exp_cancel($e);
        if ce != 0 { return ce; }
    }
    return sx_probe_param($e, 0);
}

func sx_verify(cand, orig, vname) {
    if sx_count_var($cand, "_k") > 0 {
        return 1;
    }
    local ev = sx_eval_at($cand, $orig, $vname);
    if ev == 1 {
        return 1;
    }
    local ok = 1;
    subst_clear;
    subst_add $vname, $cand;
    local i = 1;
    until i > length(sx_dens) or ok == 0 {
        subst_expr sx_dens[i];
        local d = subst_expr;
        if d == 0 or err != "" {
            err = "";
            ok = 0;
        } else {
            local d2 = solve_simp(d);
            if err == "" and d2 != 0 {
                d = d2;
            }
            if err != "" {
                err = "";
                ok = 0;
            } elif is_zero(d) {
                ok = 0;
            } else {
                eval_expr d;
                if err == "" {
                    if not is_finite_num(eval_expr) or abs(eval_expr) <= 1e-12 {
                        ok = 0;
                    }
                } else {
                    local em = err;
                    err = "";
                    if sx_is_unassigned(em) == false {
                        ok = 0;
                    } elif sx_probe_param(d, 1) != 1 {
                        ok = 0;
                    }
                }
            }
        }
        i++;
    }
    if ok == 1 {
        subst_expr $orig;
        local r = subst_expr;
        if r == 0 or err != "" {
            err = "";
            ok = 0;
        } else {
            local r2 = solve_simp(r);
            if err == "" and r2 != 0 {
                r = r2;
            }
            if err == "" and not is_zero(r) and ev == 0 {
                expand_expr r;
                if err == "" and expand_expr != 0 {
                    local r3 = solve_simp(expand_expr);
                    if err == "" and r3 != 0 { r = r3; }
                } else {
                    err = "";
                }
            }
            if err != "" {
                err = "";
                ok = 0;
            } elif is_zero(r) {
                ok = 1;
            } elif ev == 0 {
                ok = 0;
            } else {
                eval_expr r;
                if err == "" {
                    if is_finite_num(eval_expr) and abs(eval_expr) <= 1e-7 {
                        ok = 1;
                    } else {
                        ok = 0;
                    }
                } else {
                    local em2 = err;
                    err = "";
                    if sx_is_unassigned(em2) == true {
                        if sx_probe_param(r, 0) == 1 {
                            ok = 1;
                        } else {
                            ok = 0;
                        }
                    } else {
                        ok = 0;
                    }
                }
            }
        }
    }
    return ok;
}

func solve_atom_count() {
    if sx_atom_used == 1 {
        return sx_atom_n;
    }
    return 0;
}

proc solve_atom_subst roots {
    if $roots == 0 or nd_kind[$roots] != K.List {
        solve_atom_subst = $roots;
    } else {
        delete sx_keep;
        local n = nd_den[$roots];
        local off = nd_num[$roots];
        local i = 1;
        until i > n {
            local r = ct_elems[off + i - 1];
            subst_clear;
            local j = 1;
            until j > sx_atom_n {
                subst_add sx_atom_names[j], sx_atom_nodes[j];
                j++;
            }
            subst_expr r;
            local sr = subst_expr;
            if sr == 0 or err != "" {
                err = "";
                add r to sx_keep;
            } else {
                local s2 = solve_simp(sr);
                if err == "" and s2 != 0 {
                    sr = s2;
                } else {
                    err = "";
                }
                add sr to sx_keep;
            }
            i++;
        }
        ctb_begin K.List;
        i = 1;
        until i > length(sx_keep) {
            ctb_add sx_keep[i];
            i++;
        }
        ctb_end;
        solve_atom_subst = ctb_out;
    }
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

proc solve_filter roots, orig, vname {
    if $roots == 0 or nd_kind[$roots] != K.List {
        solve_filter = $roots;
    } else {
        delete sx_keep;
        local n = nd_den[$roots];
        local off = nd_num[$roots];
        local i = 1;
        until i > n {
            local c = ct_elems[off + i - 1];
            if sx_verify(c, $orig, $vname) == 1 {
                add c to sx_keep;
            }
            i++;
        }
        ctb_begin K.List;
        i = 1;
        until i > length(sx_keep) {
            ctb_add sx_keep[i];
            i++;
        }
        ctb_end;
        solve_filter = ctb_out;
    }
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
