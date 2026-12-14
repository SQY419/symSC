# Numeric summation and product over a container or an integer range.

var br_n = "0";
var br_d = "1";
var br_sn = 0;
var br_sd = 1;
var br_safe = true;
var br_ops = 0;
var sum_seen_num = false;

proc br_reduce n, d {
    local nn = bi_norm($n);
    local dd = bi_norm($d);
    if dd == "0" {
        set_err "除数为零";
    } else {
        if dd[1] == "-" {
            bi_neg_str nn; nn = bi_neg_str;
            dd = substr(dd, 2, length(dd));
        }
        bi_gcd_str nn, dd;
        local g = bi_gcd_str;
        if g != "1" and g != "0" {
            bi_div_str nn, g; nn = bi_div_str;
            bi_div_str dd, g; dd = bi_div_str;
        }
        if nn == "0" { dd = "1"; }
        br_n = nn;
        br_d = dd;
    }
}

# Raw big-rational operations.  Reducing after every term is very expensive
# in Scratch, so we only reduce every 16 operations and once at the end.
proc br_add_lcm an, ad, bn, bd {
    bi_gcd_str $ad, $bd;
    local g = bi_gcd_str;
    bi_div_str $ad, g;
    local da = bi_div_str;
    bi_div_str $bd, g;
    local db = bi_div_str;
    bi_mul_str $an, db;
    local x = bi_mul_str;
    bi_mul_str $bn, da;
    local y = bi_mul_str;
    bi_add_str x, y;
    br_n = bi_add_str;
    bi_mul_str $ad, db;
    br_d = bi_mul_str;
    br_ops = 1;
}

proc br_mul_raw an, ad, bn, bd {
    bi_mul_str $an, $bn;
    local n = bi_mul_str;
    bi_mul_str $ad, $bd;
    br_n = n;
    br_d = bi_mul_str;
    br_ops++;
    if br_ops >= 64 {
        br_reduce br_n, br_d;
        br_ops = 0;
    }
}

proc br_finalize {
    if br_ops > 0 {
        br_reduce br_n, br_d;
        br_ops = 0;
    }
}

proc br_node {
    br_finalize;
    if br_d == "1" {
        mk_big br_n;
        br_node = mk_big;
    } else {
        mk_big br_n;
        local num = mk_big;
        mk_big br_d;
        local den = mk_big;
        mk_pow den, -1;
        local inv = mk_pow;
        mk_mul num, inv;
        
        br_node = mk_mul;
    }
}

list sum_stk;
var sum_acc = 0;

proc sum_flatten c {
    delete sum_stk;
    local sp = 0;
    sp++; add $c to sum_stk;
    until sp == 0 {
        local x = sum_stk[sp];
        sp--;
        if is_container(x) {
            local i = 1;
            until i > nd_den[x] {
                sp++;
                if sp > length(sum_stk) { add ct_elems[nd_num[x] + i - 1] to sum_stk; }
                else { sum_stk[sp] = ct_elems[nd_num[x] + i - 1]; }
                i++;
            }
        } else {
            if sum_acc == 0 { sum_acc = x; }
            else {
                mk_add sum_acc, x;
                sum_acc = mk_add;
            }
        }
    }
}

proc cont_sum c {
    if nd_kind[$c] == K.Nil {
        mk_num 0, 1;
        cont_sum = mk_num;
    } else {
        sum_acc = 0;
        sum_flatten $c;
        if sum_acc == 0 {
            mk_num 0, 1;
            cont_sum = mk_num;
        } else {
            rules_simplify sum_acc;
            if err == "" { cont_sum = rules_simplify; } else { cont_sum = 0; }
        }
    }
}

proc prod_flatten c {
    delete sum_stk;
    local sp = 0;
    sp++; add $c to sum_stk;
    until sp == 0 {
        local x = sum_stk[sp];
        sp--;
        if is_container(x) {
            local i = 1;
            until i > nd_den[x] {
                sp++;
                if sp > length(sum_stk) { add ct_elems[nd_num[x] + i - 1] to sum_stk; }
                else { sum_stk[sp] = ct_elems[nd_num[x] + i - 1]; }
                i++;
            }
        } else {
            if sum_acc == 1 { sum_acc = x; }
            else {
                mk_mul sum_acc, x;
                sum_acc = mk_mul;
            }
        }
    }
}

proc cont_prod c {
    mk_num 1, 1;
    cont_prod = mk_num;
    if nd_kind[$c] == K.Nil {
        cont_prod = mk_num;
    } else {
        sum_acc = mk_num;
        prod_flatten $c;
        rules_simplify sum_acc;
        if err == "" { cont_prod = rules_simplify; } else { cont_prod = 0; }
    }
}

# Fast exact rational evaluation of a term that is a rational function of the
# summation variable (Num/Var/Add/Mul/Pow with integer exponents).  This avoids
# rebuilding and re-simplifying the AST for every k.
list sf_node;
list sf_state;
list sf_vn;
list sf_vd;
var sf_sp = 0;
var sf_vp = 0;
var sf_ok = false;
var sf_out_n = 0;
var sf_out_d = 1;

proc sf_push node, state {
    sf_sp++;
    if sf_sp > length(sf_node) {
        add $node to sf_node;
        add $state to sf_state;
    } else {
        sf_node[sf_sp] = $node;
        sf_state[sf_sp] = $state;
    }
}

proc sf_push_val n, d {
    sf_vp++;
    if sf_vp > length(sf_vn) {
        add $n to sf_vn;
        add $d to sf_vd;
    } else {
        sf_vn[sf_vp] = $n;
        sf_vd[sf_vp] = $d;
    }
}

func sum_fast_eval(expr, vname, k) {
    sf_ok = true;
    sf_sp = 0;
    sf_vp = 0;
    delete sf_node;
    delete sf_state;
    delete sf_vn;
    delete sf_vd;
    sf_push $expr, 0;
    until sf_sp == 0 or sf_ok == false {
        local node = sf_node[sf_sp];
        local st = sf_state[sf_sp];
        sf_sp--;
        if st == 0 {
            local kd = nd_kind[node];
            if kd == K.Num {
                sf_push_val nd_num[node], nd_den[node];
            } elif kd == K.Var {
                if nd_txt[node] == $vname {
                    sf_push_val $k, 1;
                } else {
                    sf_ok = false;
                }
            } elif kd == K.Add or kd == K.Mul {
                sf_push node, 1;
                sf_push nd_b[node], 0;
                sf_push nd_a[node], 0;
            } elif kd == K.Pow {
                if nd_den[node] != 1 {
                    sf_ok = false;
                } else {
                    sf_push node, 1;
                    sf_push nd_a[node], 0;
                }
            } else {
                sf_ok = false;
            }
        } else {
            local kd = nd_kind[node];
            if kd == K.Add or kd == K.Mul {
                if sf_vp < 2 {
                    sf_ok = false;
                } else {
                    local bn = sf_vn[sf_vp];
                    local bd = sf_vd[sf_vp];
                    sf_vp--;
                    local an = sf_vn[sf_vp];
                    local ad = sf_vd[sf_vp];
                    sf_vp--;
                    if kd == K.Add {
                        rat_add an, ad, bn, bd;
                    } else {
                        rat_mul an, ad, bn, bd;
                    }
                    if rok == false {
                        sf_ok = false;
                    } else {
                        sf_push_val rn, rd;
                    }
                }
            } elif kd == K.Pow {
                if sf_vp < 1 {
                    sf_ok = false;
                } else {
                    local bn = sf_vn[sf_vp];
                    local bd = sf_vd[sf_vp];
                    sf_vp--;
                    rat_pow bn, bd, nd_num[node];
                    if rok == false {
                        sf_ok = false;
                    } else {
                        sf_push_val rn, rd;
                    }
                }
            } else {
                sf_ok = false;
            }
        }
    }
    if sf_ok == false or sf_vp != 1 {
        sf_ok = false;
        err = "";
        return 0;
    }
    sf_out_n = sf_vn[1];
    sf_out_d = sf_vd[1];
    err = "";
    return 1;
}

proc sum_acc_int n, d, is_prod {
    if br_safe {
        if $is_prod == 1 {
            rat_mul br_sn, br_sd, $n, $d;
        } else {
            rat_add br_sn, br_sd, $n, $d;
        }
        if rok {
            br_sn = rn;
            br_sd = rd;
        } else {
            err = "";
            br_safe = false;
            br_n = "" & br_sn;
            br_d = "" & br_sd;
            br_ops = 0;
            if $is_prod == 1 {
                br_mul_raw br_n, br_d, "" & $n, "" & $d;
            } else {
                br_add_lcm br_n, br_d, "" & $n, "" & $d;
            }
        }
    } else {
        if $is_prod == 1 {
            br_mul_raw br_n, br_d, "" & $n, "" & $d;
        } else {
            br_add_lcm br_n, br_d, "" & $n, "" & $d;
        }
    }
}

proc sum_acc_str n, d, is_prod {
    if br_safe {
        br_safe = false;
        br_n = "" & br_sn;
        br_d = "" & br_sd;
        br_ops = 0;
    }
    if $is_prod == 1 {
        br_mul_raw br_n, br_d, $n, $d;
    } else {
        br_add_lcm br_n, br_d, $n, $d;
    }
}

var sum_nr_acc = 0;
var sum_nr_mixed = false;
var sum_nr_sym_steps = 0;
var sum_nr_n0 = 0;

proc sum_init_acc is_prod {
    mk_num 0, 1;
    sum_nr_acc = mk_num;
    br_n = "0"; br_d = "1"; br_sn = 0; br_sd = 1; br_safe = true; br_ops = 0;
    if $is_prod == 1 {
        mk_num 1, 1;
        sum_nr_acc = mk_num;
        br_n = "1"; br_sn = 1;
    }
    sum_seen_num = false;
    sum_nr_mixed = false;
    sum_nr_sym_steps = 0;
    sum_nr_n0 = node_count;
}

proc sum_push_val val, is_prod {
    if (nd_kind[$val] == K.Num or is_big($val)) and sum_nr_mixed == false {
        if nd_kind[$val] == K.Num { sum_acc_int nd_num[$val], nd_den[$val], $is_prod; }
        else { sum_acc_str nd_txt[$val], "1", $is_prod; }
        sum_seen_num = true;
    } else {
        if sum_nr_mixed == false {
            if sum_seen_num == true {
                if br_safe { mk_num br_sn, br_sd; sum_nr_acc = mk_num; }
                else { br_finalize; br_node; sum_nr_acc = br_node; }
            }
            sum_nr_mixed = true;
        }
        if $is_prod == 1 { mk_mul sum_nr_acc, $val; sum_nr_acc = mk_mul; }
        else { mk_add sum_nr_acc, $val; sum_nr_acc = mk_add; }
        sum_nr_sym_steps++;
        if not unlimited_mode and (sum_nr_sym_steps > 64 or node_count - sum_nr_n0 > 4096) {
            set_err "表达式过大";
        }
    }
}

proc sum_finish_acc {
    if err == "" {
        if sum_nr_mixed == false and sum_seen_num == true {
            if br_safe { mk_num br_sn, br_sd; sum_numeric_range = mk_num; }
            else { br_finalize; br_node; sum_numeric_range = br_node; }
        } else {
            rules_simplify sum_nr_acc;
            if err == "" { sum_numeric_range = rules_simplify; }
        }
    }
}

proc sum_numeric_range expr, vnode, bnode, enode, is_prod {
    sum_numeric_range = 0;
    local b_ok = (nd_kind[$bnode] == K.Num and nd_den[$bnode] == 1) or nd_kind[$bnode] == K.Big;
    local e_ok = (nd_kind[$enode] == K.Num and nd_den[$enode] == 1) or nd_kind[$enode] == K.Big;
    if nd_kind[$vnode] != K.Var or not b_ok or not e_ok {
        set_err "sum 范围必须是整数";
    } elif nd_kind[$bnode] == K.Big or nd_kind[$enode] == K.Big {
        local vn = nd_txt[$vnode];
        local bs = nt_dec($bnode);
        local es = nt_dec($enode);
        local swapped = (nt_cmp(bs, es) > 0);
        if swapped { bi_sub_str bs, es; } else { bi_sub_str es, bs; }
        local diff_s = bi_sub_str;
        if nt_cmp(diff_s, ("" & MAX_SUM_RANGE)) > 0 {
            set_err "sum 范围过大";
        } else {
            sum_init_acc $is_prod;
            local ks = bs;
            local total_cnt = round(diff_s) + 1;
            local idx = 1;
            until idx > total_cnt or err != "" {
                subst_clear;
                local knode = nt_node(ks);
                subst_add vn, knode;
                subst_expr $expr;
                local val = subst_expr;
                if err == "" {
                    rules_simplify val;
                    if err == "" { val = rules_simplify; }
                }
                if err == "" { sum_push_val val, $is_prod; }
                if swapped { bi_sub_str ks, "1"; ks = bi_sub_str; }
                else { bi_add_str ks, "1"; ks = bi_add_str; }
                idx++;
            }
            sum_finish_acc;
        }
    } else {
        local vn = nd_txt[$vnode];
        local b = nd_num[$bnode];
        local e = nd_num[$enode];
        local step = 1;
        if b > e { step = -1; }
        if abs(e - b) > MAX_SUM_RANGE {
            set_err "sum 范围过大";
        } else {
            local shortcut = false;
            if $is_prod == 0 and nd_kind[$expr] == K.Var and nd_txt[$expr] == vn {
                local cnt = abs(e - b) + 1;
                local total = b + e;
                rat_mul total, 1, cnt, 2;
                if rok {
                    mk_num rn, rd;
                    sum_numeric_range = mk_num;
                } else {
                    err = "";
                    bi_mul_str ("" & total), ("" & cnt);
                    local prod = bi_mul_str;
                    bi_div_str prod, "2";
                    mk_big bi_div_str;
                    sum_numeric_range = mk_big;
                }
                shortcut = true;
            }
            if shortcut == false {
                sum_init_acc $is_prod;
                local k = b;
                local guard = 0;
                until (step > 0 and k > e) or (step < 0 and k < e) or err != "" or guard > 10001 {
                    local fast = sum_fast_eval($expr, vn, k);
                    if fast == 1 {
                        if sum_nr_mixed == false {
                            sum_acc_int sf_out_n, sf_out_d, $is_prod;
                            sum_seen_num = true;
                        } else {
                            mk_num sf_out_n, sf_out_d;
                            local fv = mk_num;
                            if $is_prod == 1 { mk_mul sum_nr_acc, fv; sum_nr_acc = mk_mul; }
                            else { mk_add sum_nr_acc, fv; sum_nr_acc = mk_add; }
                        }
                    } else {
                        subst_clear;
                        mk_num k, 1;
                        subst_add vn, mk_num;
                        subst_expr $expr;
                        local val = subst_expr;
                        if err == "" {
                            rules_simplify val;
                            if err == "" { val = rules_simplify; }
                        }
                        if err == "" {
                            exact_fold val;
                            if err == "" { val = exact_fold; }
                        }
                        if err == "" { sum_push_val val, $is_prod; }
                    }
                    k += step;
                    guard++;
                }
                sum_finish_acc;
            }
        }
    }
}


proc sum_range expr, vnode, bnode, enode, is_prod {
    local sym = 0;
    if $is_prod == 0 and nd_kind[$vnode] == K.Var {
        sym = symsum_try($expr, $bnode, $enode, nd_txt[$vnode]);
    }
    if sym != 0 {
        sum_range = sym;
    } elif err != "" {
        sum_range = 0;
    } else {
        sum_numeric_range $expr, $vnode, $bnode, $enode, $is_prod;
        sum_range = sum_numeric_range;
    }
}
