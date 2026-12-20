list sub_name;
list sub_node;
var sub_count = 0;

list sb_done;
list sb_val;
var sb_gen = 0;
var sb_arena_gen = -1;
list sb_stk_node;
list sb_stk_state;
var sb_sp = 0;

proc subst_clear {
    delete sub_name;
    delete sub_node;
    sub_count = 0;
}

proc subst_add name, node {
    local nm = norm_ident($name);
    local i = 1;
    local found = 0;
    until i > sub_count {
        if sub_name[i] == nm {
            found = i;
            i = sub_count + 1;
        } else {
            i++;
        }
    }
    if found > 0 {
        sub_node[found] = $node;
    } else {
        sub_count++;
        add nm to sub_name;
        add $node to sub_node;
    }
}

func subst_lookup(name) {
    local i = 1;
    until i > sub_count {
        if sub_name[i] == $name {
            return sub_node[i];
        }
        i++;
    }
    return 0;
}

proc sb_push id, state {
    sb_sp++;
    if sb_sp > length(sb_stk_node) {
        add $id to sb_stk_node;
        add $state to sb_stk_state;
    } else {
        sb_stk_node[sb_sp] = $id;
        sb_stk_state[sb_sp] = $state;
    }
}

proc subst_expr root {
    if $root == 0 or err != "" {
        subst_expr = 0;
    } else {
        if sb_arena_gen != arena_gen or sb_gen >= 1000000000 {
            delete sb_done;
            delete sb_val;
            sb_gen = 0;
            sb_arena_gen = arena_gen;
        }
        sb_gen++;
        until length(sb_done) >= node_count {
            add 0 to sb_done;
            add 0 to sb_val;
        }
        sb_sp = 0;
        sb_push $root, 0;
        until sb_sp == 0 or err != "" {
            local n = sb_stk_node[sb_sp];
            local st = sb_stk_state[sb_sp];
            sb_sp--;
            if st == 0 {
                if sb_done[n] != sb_gen {
                    sb_push n, 1;
                    if nd_kind[n] == K.Add or nd_kind[n] == K.Mul or nd_kind[n] == K.Cmp {
                        sb_push nd_b[n], 0;
                        sb_push nd_a[n], 0;
                    } elif nd_kind[n] == K.Pow {
                        sb_push nd_a[n], 0;
                    } elif nd_kind[n] == K.PowE {
                        sb_push nd_b[n], 0;
                        sb_push nd_a[n], 0;
                    } elif nd_kind[n] >= K.Sin and nd_kind[n] <= K.Atan {
                        sb_push nd_a[n], 0;
                    } elif nd_kind[n] == K.Unknown or nd_kind[n] == K.Approx or nd_kind[n] == K.Sgn {
                        sb_push nd_a[n], 0;
                    } elif nd_kind[n] == K.Psi {
                        sb_push nd_b[n], 0;
                        sb_push nd_a[n], 0;
                    } elif is_container(n) {
                        local ci = nd_den[n];
                        until ci < 1 {
                            sb_push ct_elems[nd_num[n] + ci - 1], 0;
                            ci--;
                        }
                    }
                }
            } else {
                if sb_done[n] != sb_gen {
                    local k = nd_kind[n];
                    local d = n;
                    if k == K.Var {
                        local r = subst_lookup(nd_txt[n]);
                        if r != 0 {
                            d = r;
                        }
                    } elif k == K.Add {
                        mk_add sb_val[nd_a[n]], sb_val[nd_b[n]];
                        d = mk_add;
                    } elif k == K.Mul {
                        mk_mul sb_val[nd_a[n]], sb_val[nd_b[n]];
                        d = mk_mul;
                    } elif k == K.Pow {
                        mk_pow sb_val[nd_a[n]], nd_num[n];
                        d = mk_pow;
                    } elif k == K.PowE {
                        mk_pow_expr sb_val[nd_a[n]], sb_val[nd_b[n]];
                        d = mk_pow_expr;
                    } elif k == K.Cmp {
                        mk_cmp sb_val[nd_a[n]], sb_val[nd_b[n]], nd_num[n];
                        d = mk_cmp;
                    } elif k >= K.Sin and k <= K.Atan {
                        mk_func k, sb_val[nd_a[n]];
                        d = mk_func;
                    } elif k == K.Unknown {
                        if nd_txt[n] == "sgn" {
                            mk_func K.Sgn, sb_val[nd_a[n]];
                            d = mk_func;
                        } else {
                            mk_genfunc nd_txt[n], sb_val[nd_a[n]];
                            d = mk_genfunc;
                        }
                    } elif k == K.Approx {
                        mk_func K.Approx, sb_val[nd_a[n]];
                        d = mk_func;
                    } elif k == K.Psi {
                        psi_make sb_val[nd_a[n]], sb_val[nd_b[n]];
                        d = psi_make;
                    } elif k == K.Sgn {
                        local cv = sb_val[nd_a[n]];
                        if nd_kind[cv] == K.Num {
                            if nd_num[cv] > 0 { mk_num 1, 1; }
                            elif nd_num[cv] < 0 { mk_num -1, 1; }
                            else { mk_num 0, 1; }
                            d = mk_num;
                        } else {
                            mk_func K.Sgn, cv;
                            d = mk_func;
                        }
                    } elif is_container(n) {
                        ctb_begin k;
                        local ci = 1;
                        until ci > nd_den[n] or err != "" {
                            local elem = ct_elems[nd_num[n] + ci - 1];
                            local sv = sb_val[elem];
                            if sv == 0 { sv = elem; }
                            ctb_add sv;
                            ci++;
                        }
                        if err != "" {
                            ctb_depth--;
                            d = 0;
                        } else {
                            ctb_end;
                            d = ctb_out;
                        }
                    }
                    if d != 0 {
                        sb_val[n] = d;
                    }
                    sb_done[n] = sb_gen;
                }
            }
        }
        if err != "" {
            subst_expr = 0;
        } else {
            subst_expr = sb_val[$root];
        }
    }
}

# ---------------------------------------------------------- domain checking
# A substitution of numbers must respect the domain of the expression *as
# written*.  The parser cancels x/x to 1 before subst ever sees it, so we
# re-parse in raw (non-cancelling) AST mode, substitute each denominator and
# negative-power base subtree, and test zero via exact simplification +
# BigFloat evaluation (preventing IEEE-754 double underflow false positives).

func subst_node_is_zero(dnode) {
    if $dnode == 0 { return false; }
    local saved_err = err;
    err = "";
    subst_expr $dnode;
    if err != "" {
        err = saved_err;
        return false;
    }
    local sd = subst_expr;
    rules_simplify sd;
    if err == "" and rules_simplify != 0 {
        sd = rules_simplify;
    } else {
        err = "";
    }
    local cx = cx_normalize(sd);
    if err == "" and cx != 0 {
        sd = cx;
    } else {
        err = "";
    }
    if sd == 0 or is_zero(sd) {
        err = saved_err;
        return true;
    }
    ap_bf_eval sd;
    local bfv = ap_bf_eval;
    if err == "" and bfv != 0 {
        if nd_kind[bfv] == K.BigFloat {
            bf_parts bfv, 1;
            if is_finite_num(bf_m1) and bf_m1 == 0 {
                err = saved_err;
                return true;
            }
        } elif is_zero(bfv) {
            err = saved_err;
            return true;
        }
    }
    err = saved_err;
    return false;
}

func subst_node_is_neg(enode) {
    if $enode == 0 { return false; }
    local saved_err = err;
    err = "";
    subst_expr $enode;
    if err != "" {
        err = saved_err;
        return false;
    }
    local se = subst_expr;
    rules_simplify se;
    if err == "" and rules_simplify != 0 { se = rules_simplify; } else { err = ""; }
    local cx = cx_normalize(se);
    if err == "" and cx != 0 { se = cx; } else { err = ""; }
    if se != 0 {
        if nd_kind[se] == K.Num and nd_num[se] < 0 {
            err = saved_err;
            return true;
        }
        sign_of se;
        if sign_of == -1 {
            err = saved_err;
            return true;
        }
        ap_bf_eval se;
        local bfv = ap_bf_eval;
        if err == "" and bfv != 0 {
            if nd_kind[bfv] == K.BigFloat {
                bf_parts bfv, 1;
                if is_finite_num(bf_m1) and bf_m1 < 0 {
                    err = saved_err;
                    return true;
                }
            } elif nd_kind[bfv] == K.Float and nd_num[bfv] < 0 {
                err = saved_err;
                return true;
            }
        }
    }
    err = saved_err;
    return false;
}

list sd_raw_dens;
list sd_raw_powe;

# 1 when some "/" denominator or 0^(negative) in the uncancelled AST is zero
# at the substituted values.
func subst_den_zero(text) {
    local saved_err = err;
    local saved_pok = parse_ok;
    local saved_lok = lex_ok;
    local saved_pr = parse_root;
    err = "";
    parse_raw_mode = true;
    parse_text $text;
    parse_raw_mode = false;
    local ok = parse_ok and err == "";
    local rroot = parse_root;
    parse_ok = saved_pok;
    lex_ok = saved_lok;
    parse_root = saved_pr;
    err = "";
    if ok == false or rroot == 0 {
        err = saved_err;
        return 0;
    }
    delete sd_raw_dens;
    local i = 1;
    until i > length(raw_dens) {
        add raw_dens[i] to sd_raw_dens;
        i++;
    }
    local bad = 0;
    i = 1;
    until i > length(sd_raw_dens) or bad == 1 {
        if subst_node_is_zero(sd_raw_dens[i]) {
            bad = 1;
        }
        i++;
    }
    if bad == 0 {
        # Also inspect uncancelled PowE nodes for 0^(negative) such as x^(-1)*x at x=0.
        delete sd_raw_powe;
        delete sd_stk;
        local sp = 1;
        add rroot to sd_stk;
        until sp == 0 {
            local x = sd_stk[sp];
            sp--;
            if x != 0 {
                local k = nd_kind[x];
                if k == K.PowE {
                    add x to sd_raw_powe;
                    sp++;
                    if sp > length(sd_stk) { add nd_b[x] to sd_stk; } else { sd_stk[sp] = nd_b[x]; }
                    sp++;
                    if sp > length(sd_stk) { add nd_a[x] to sd_stk; } else { sd_stk[sp] = nd_a[x]; }
                } elif k == K.Add or k == K.Mul {
                    sp++;
                    if sp > length(sd_stk) { add nd_b[x] to sd_stk; } else { sd_stk[sp] = nd_b[x]; }
                    sp++;
                    if sp > length(sd_stk) { add nd_a[x] to sd_stk; } else { sd_stk[sp] = nd_a[x]; }
                } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Unknown or k == K.Approx or k == K.Sgn {
                    sp++;
                    if sp > length(sd_stk) { add nd_a[x] to sd_stk; } else { sd_stk[sp] = nd_a[x]; }
                } elif k == K.Psi {
                    sp++;
                    if sp > length(sd_stk) { add nd_b[x] to sd_stk; } else { sd_stk[sp] = nd_b[x]; }
                    sp++;
                    if sp > length(sd_stk) { add nd_a[x] to sd_stk; } else { sd_stk[sp] = nd_a[x]; }
                } elif is_container(x) {
                    local ci = nd_den[x];
                    until ci < 1 {
                        sp++;
                        if sp > length(sd_stk) { add ct_elems[nd_num[x] + ci - 1] to sd_stk; }
                        else { sd_stk[sp] = ct_elems[nd_num[x] + ci - 1]; }
                        ci--;
                    }
                }
            }
        }
        i = 1;
        until i > length(sd_raw_powe) or bad == 1 {
            local pn = sd_raw_powe[i];
            if subst_node_is_zero(nd_a[pn]) and subst_node_is_neg(nd_b[pn]) {
                bad = 1;
            }
            i++;
        }
    }
    err = saved_err;
    return bad;
}

# 1 when the substituted tree contains ln/log of a non-positive number or
# sqrt of a negative one.
func subst_domain_bad(root) {
    local bad = 0;
    delete sd_stk;
    local sp = 1;
    add $root to sd_stk;
    until sp == 0 or bad == 1 {
        local x = sd_stk[sp];
        sp--;
        if x != 0 {
            local k = nd_kind[x];
            local c = nd_a[x];
            if k == K.Ln or k == K.Log {
                if is_zero(c) { bad = 1; }
                elif nd_kind[c] == K.Num and nd_num[c] <= 0 { bad = 1; }
                elif nd_kind[c] == K.Float and nd_num[c] <= 0 { bad = 1; }
                elif nd_kind[c] == K.BigFloat and nd_num[c] <= 0 { bad = 1; }
                elif is_big(c) and (nd_txt[c][1] == "-" or nd_txt[c] == "0") { bad = 1; }
                else { sign_of c; if sign_of == -1 or sign_of == 0 { bad = 1; } }
            } elif k == K.Sqrt {
                if nd_kind[c] == K.Num and nd_num[c] < 0 { bad = 1; }
                elif nd_kind[c] == K.Float and nd_num[c] < 0 { bad = 1; }
                elif nd_kind[c] == K.BigFloat and nd_num[c] < 0 { bad = 1; }
                elif is_big(c) and nd_txt[c][1] == "-" { bad = 1; }
                else { sign_of c; if sign_of == -1 { bad = 1; } }
            } elif k == K.Asin or k == K.Acos {
                if sg_is_out_of_unit(c) { bad = 1; }
            }
            if bad == 0 {
                if k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp {
                    sp++;
                    if sp > length(sd_stk) { add nd_b[x] to sd_stk; } else { sd_stk[sp] = nd_b[x]; }
                    sp++;
                    if sp > length(sd_stk) { add nd_a[x] to sd_stk; } else { sd_stk[sp] = nd_a[x]; }
                } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Unknown or k == K.Sgn or k == K.Approx {
                    sp++;
                    if sp > length(sd_stk) { add nd_a[x] to sd_stk; } else { sd_stk[sp] = nd_a[x]; }
                } elif k == K.Psi {
                    sp++;
                    if sp > length(sd_stk) { add nd_b[x] to sd_stk; } else { sd_stk[sp] = nd_b[x]; }
                    sp++;
                    if sp > length(sd_stk) { add nd_a[x] to sd_stk; } else { sd_stk[sp] = nd_a[x]; }
                } elif is_container(x) {
                    local ci = nd_den[x];
                    until ci < 1 {
                        sp++;
                        if sp > length(sd_stk) { add ct_elems[nd_num[x] + ci - 1] to sd_stk; }
                        else { sd_stk[sp] = ct_elems[nd_num[x] + ci - 1]; }
                        ci--;
                    }
                }
            }
        }
    }
    return bad;
}

list sd_stk;
