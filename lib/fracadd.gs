# Bring sums of fractions over a common denominator.
# This is intentionally a structural pass: it runs before polynomial
# cancellation, so (x+1)/x + 1/x becomes (x+2)/x and 1 + 1/x becomes
# (x+1)/x.

list fa_terms;
list fa_nums;
list fa_dens;
list fa_stk;
list tf_facs;
list tf_stk;
var tf_num = 0;
var tf_den = 1;
var fa_count = 0;
list fa_lcm_base;
list fa_lcm_exp;
list fa_df_base;
list fa_df_exp;
list fa_df_stk;

proc fa_extract_den_facs d {
    delete fa_df_base;
    delete fa_df_exp;
    delete fa_df_stk;
    if $d == 0 or is_one($d) { return 0; }
    local sp = 1;
    add $d to fa_df_stk;
    until sp == 0 {
        local x = fa_df_stk[sp];
        sp--;
        if nd_kind[x] == K.Mul {
            sp++;
            if sp > length(fa_df_stk) { add nd_b[x] to fa_df_stk; } else { fa_df_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(fa_df_stk) { add nd_a[x] to fa_df_stk; } else { fa_df_stk[sp] = nd_a[x]; }
        } elif not is_one(x) {
            local fb = x;
            local fe = 1;
            if nd_kind[x] == K.Pow and nd_den[x] == 1 and nd_num[x] > 0 {
                fb = nd_a[x];
                fe = nd_num[x];
            }
            local fk = 1;
            local fnd = 0;
            until fk > length(fa_df_base) or fnd > 0 {
                if nd_sig[fa_df_base[fk]] == nd_sig[fb] { fnd = fk; } else { fk++; }
            }
            if fnd > 0 { fa_df_exp[fnd] = fa_df_exp[fnd] + fe; }
            else { add fb to fa_df_base; add fe to fa_df_exp; }
        }
    }
}

proc fa_push_terms root {
    delete fa_terms;
    delete fa_stk;
    local sp = 0;
    sp++; add $root to fa_stk;
    until sp == 0 {
        local x = fa_stk[sp];
        sp--;
        if nd_kind[x] == K.Add {
            sp++;
            if sp > length(fa_stk) { add nd_b[x] to fa_stk; } else { fa_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(fa_stk) { add nd_a[x] to fa_stk; } else { fa_stk[sp] = nd_a[x]; }
        } elif nd_kind[x] == K.Mul and nd_kind[nd_a[x]] == K.Num and nd_num[nd_a[x]] == -1 and nd_den[nd_a[x]] == 1 and nd_kind[nd_b[x]] == K.Add {
            mk_neg nd_a[nd_b[x]];
            local fna = mk_neg;
            mk_neg nd_b[nd_b[x]];
            local fnb = mk_neg;
            sp++;
            if sp > length(fa_stk) { add fnb to fa_stk; } else { fa_stk[sp] = fnb; }
            sp++;
            if sp > length(fa_stk) { add fna to fa_stk; } else { fa_stk[sp] = fna; }
        } elif nd_kind[x] == K.Mul and nd_kind[nd_b[x]] == K.Num and nd_num[nd_b[x]] == -1 and nd_den[nd_b[x]] == 1 and nd_kind[nd_a[x]] == K.Add {
            mk_neg nd_a[nd_a[x]];
            local fna2 = mk_neg;
            mk_neg nd_b[nd_a[x]];
            local fnb2 = mk_neg;
            sp++;
            if sp > length(fa_stk) { add fnb2 to fa_stk; } else { fa_stk[sp] = fnb2; }
            sp++;
            if sp > length(fa_stk) { add fna2 to fa_stk; } else { fa_stk[sp] = fna2; }
        } else {
            add x to fa_terms;
        }
    }
}

proc tf_split term {
    delete tf_facs;
    delete tf_stk;
    local sp = 0;
    sp++; add $term to tf_stk;
    until sp == 0 {
        local x = tf_stk[sp];
        sp--;
        if nd_kind[x] == K.Mul {
            sp++;
            if sp > length(tf_stk) { add nd_b[x] to tf_stk; } else { tf_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(tf_stk) { add nd_a[x] to tf_stk; } else { tf_stk[sp] = nd_a[x]; }
        } else {
            add x to tf_facs;
        }
    }
    mk_num 1, 1;
    local num = mk_num;
    mk_num 1, 1;
    local den = mk_num;
    local i = 1;
    until i > length(tf_facs) or err != "" {
        local f = tf_facs[i];
        local is_den = false;
        local dbase = 0;
        if nd_kind[f] == K.Pow and nd_num[f] < 0 {
            is_den = true;
            mk_pow nd_a[f], -nd_num[f];
            dbase = mk_pow;
        } elif nd_kind[f] == K.PowE and nd_kind[nd_b[f]] == K.Num and nd_num[nd_b[f]] < 0 {
            is_den = true;
            mk_num 0 - nd_num[nd_b[f]], nd_den[nd_b[f]];
            local ne = mk_num;
            mk_pow_expr nd_a[f], ne;
            dbase = mk_pow_expr;
        }
        if is_den {
            mk_mul den, dbase;
            den = mk_mul;
        } else {
            mk_mul num, f;
            num = mk_mul;
        }
        i++;
    }
    tf_num = num;
    tf_den = den;
}

func fa_sum_has_mul(root) {
    if $root == 0 { return false; }
    local se = err;
    local r = vm_ineq(43, $root, 1);
    if ("#" & err) != "#表达式过大" { err = se; }
    return r == 1;
}

proc combine_fractions_add root {
    combine_fractions_add = 0;
    if $root == 0 or nd_kind[$root] != K.Add or err != "" {
        combine_fractions_add = 0;
    } else {
        fa_push_terms $root;
        delete fa_nums;
        delete fa_dens;
        local i = 1;
        local has_den = false;
        until i > length(fa_terms) or err != "" {
            tf_split fa_terms[i];
            add tf_num to fa_nums;
            add tf_den to fa_dens;
            if not is_one(tf_den) { has_den = true; }
            i++;
        }
        if has_den == false {
            combine_fractions_add = 0;
        } else {
            delete fa_lcm_base;
            delete fa_lcm_exp;
            local big_den_cnt = 0;
            i = 1;
            until i > length(fa_dens) or big_den_cnt > 12 {
                fa_extract_den_facs fa_dens[i];
                local fi = 1;
                until fi > length(fa_df_base) or big_den_cnt > 12 {
                    local fb = fa_df_base[fi];
                    local fe = fa_df_exp[fi];
                    local found = 0;
                    local j = 1;
                    until j > length(fa_lcm_base) or found > 0 {
                        if nd_sig[fa_lcm_base[j]] == nd_sig[fb] { found = j; }
                        else { j++; }
                    }
                    if found > 0 {
                        if fe > fa_lcm_exp[found] { fa_lcm_exp[found] = fe; }
                    } else {
                        add fb to fa_lcm_base;
                        add fe to fa_lcm_exp;
                        if nd_kind[fb] == K.Big { big_den_cnt++; }
                    }
                    fi++;
                }
                i++;
            }
            if big_den_cnt > 12 {
                combine_fractions_add = 0;
            } else {
                mk_num 1, 1;
                local common = mk_num;
                local ui = 1;
                until ui > length(fa_lcm_base) or err != "" {
                    local lf = fa_lcm_base[ui];
                    if fa_lcm_exp[ui] > 1 {
                        mk_pow lf, fa_lcm_exp[ui];
                        lf = mk_pow;
                    }
                    mk_mul common, lf;
                    common = mk_mul;
                    ui++;
                }
                mk_num 0, 1;
                local sum = mk_num;
                i = 1;
                until i > length(fa_nums) or err != "" {
                    local term = 0;
                    if nd_sig[fa_dens[i]] == nd_sig[common] {
                        term = fa_nums[i];
                    } else {
                        fa_extract_den_facs fa_dens[i];
                        mk_num 1, 1;
                        local mult = mk_num;
                        ui = 1;
                        until ui > length(fa_lcm_base) or err != "" {
                            local cur_e = 0;
                            local fk = 1;
                            until fk > length(fa_df_base) or cur_e > 0 {
                                if nd_sig[fa_df_base[fk]] == nd_sig[fa_lcm_base[ui]] { cur_e = fa_df_exp[fk]; }
                                else { fk++; }
                            }
                            local diff_e = fa_lcm_exp[ui] - cur_e;
                            if diff_e == 1 {
                                mk_mul mult, fa_lcm_base[ui];
                                mult = mk_mul;
                            } elif diff_e > 1 {
                                mk_pow fa_lcm_base[ui], diff_e;
                                mk_mul mult, mk_pow;
                                mult = mk_mul;
                            }
                            ui++;
                        }
                        mk_mul fa_nums[i], mult;
                        term = mk_mul;
                    }
                    mk_add sum, term;
                    sum = mk_add;
                    i++;
                }
                if err == "" {
                    rules_simplify sum;
                    if err == "" and rules_simplify != 0 { sum = rules_simplify; }
                }
                if err == "" {
                    combine_powers sum;
                    if err == "" and combine_powers != 0 { sum = combine_powers; }
                }
                if err == "" and fa_sum_has_mul(sum) {
                    expand_expr sum;
                    if err == "" and expand_expr != 0 { sum = expand_expr; }
                    if err == "" {
                        rules_simplify sum;
                        if err == "" and rules_simplify != 0 { sum = rules_simplify; }
                    }
                }
                if err == "" and sum != 0 and pr_is_neg(sum) {
                    local flip_idx = 0;
                    ui = 1;
                    until ui > length(fa_lcm_base) or flip_idx > 0 {
                        if fa_lcm_exp[ui] == 1 and nd_kind[fa_lcm_base[ui]] == K.Add {
                            local lx = fa_lcm_base[ui];
                            until nd_kind[lx] != K.Add { lx = nd_a[lx]; }
                            if pr_is_neg(lx) { flip_idx = ui; }
                        }
                        if flip_idx == 0 { ui++; }
                    }
                    if flip_idx > 0 {
                        mk_num -1, 1;
                        local fm1 = mk_num;
                        expand_mul fm1, fa_lcm_base[flip_idx];
                        if err == "" and expand_mul != 0 {
                            fa_lcm_base[flip_idx] = expand_mul;
                            mk_neg sum;
                            if err == "" and mk_neg != 0 { sum = mk_neg; }
                            mk_num 1, 1;
                            common = mk_num;
                            ui = 1;
                            until ui > length(fa_lcm_base) or err != "" {
                                local lf2 = fa_lcm_base[ui];
                                if fa_lcm_exp[ui] > 1 {
                                    mk_pow lf2, fa_lcm_exp[ui];
                                    lf2 = mk_pow;
                                }
                                mk_mul common, lf2;
                                common = mk_mul;
                                ui++;
                            }
                        } else {
                            err = "";
                        }
                    }
                }
                if err == "" {
                    mk_pow common, -1;
                    local invc = mk_pow;
                    if err == "" and invc != 0 {
                        mk_mul sum, invc;
                    }
                }
                if err == "" and mk_mul != 0 {
                    combine_fractions_add = mk_mul;
                    frac_combined = true;
                } else {
                    combine_fractions_add = 0;
                }
            }
        }
    }
}

list fa_rn_val;
list fa_rn_done;
var fa_rn_gen = 0;
var fa_rn_agen = -1;
var fa_recip_busy = false;

func fa_has_nested_recip(root) {
    if $root == 0 { return false; }
    local se = err;
    local r = vm_ineq(43, $root, 2);
    if ("#" & err) != "#表达式过大" { err = se; }
    return r == 1;
}

func fa_recip_flip(vb, e) {
    local b_comb = $vb;
    if nd_kind[b_comb] == K.Add {
        combine_fractions_add b_comb;
        if err == "" and combine_fractions_add != 0 { b_comb = combine_fractions_add; }
    }
    tf_split b_comb;
    if err == "" and tf_den != 0 and not is_one(tf_den) {
        mk_pow tf_den, 0 - $e;
        local p_num = mk_pow;
        mk_pow tf_num, $e;
        local p_den = mk_pow;
        if err == "" and p_num != 0 and p_den != 0 {
            mk_mul p_num, p_den;
            local r = mk_mul;
            if err == "" and r != 0 {
                ng_try_cancel_fraction r;
                if err == "" and ng_try_cancel_fraction != 0 { r = ng_try_cancel_fraction; }
                return r;
            }
        }
    }
    return 0;
}

proc combine_fractions root {
    combine_fractions = 0;
    if $root == 0 or err != "" { return 0; }
    if fa_recip_busy or not fa_has_nested_recip($root) {
        if nd_kind[$root] == K.Add {
            combine_fractions_add $root;
            combine_fractions = combine_fractions_add;
        }
        return 0;
    }
    if fa_rn_agen != arena_gen or fa_rn_gen >= 1000000000 {
        delete fa_rn_done;
        delete fa_rn_val;
        fa_rn_gen = 0;
        fa_rn_agen = arena_gen;
    }
    fa_rn_gen++;
    fa_recip_busy = true;
    local out_r = vm_ineq(44, $root, 0);
    fa_recip_busy = false;
    if err != "" { combine_fractions = 0; return 0; }
    if out_r != 0 and nd_kind[out_r] == K.Add {
        combine_fractions_add out_r;
        if err == "" and combine_fractions_add != 0 { out_r = combine_fractions_add; }
    }
    if err == "" and out_r != 0 and out_r != $root {
        combine_fractions = out_r;
        frac_combined = true;
    }
}

proc frac_tidy root {
    frac_tidy = 0;
    if $root == 0 or nd_kind[$root] != K.Add { return 0; }
    combine_fractions_add $root;
    if err != "" { err = ""; frac_tidy = 0; }
    else { frac_tidy = combine_fractions_add; }
}

func frac_ratio_norm(root) {
    if $root == 0 or err != "" { return 0; }
    if vm_ineq(43, $root, 3) == 0 { return $root; }
    local res = vm_alg_run(22, $root, 0, 0);
    if err != "" { return 0; }
    if res != 0 { return res; }
    return $root;
}

# ---- recursive tidy-up for nested subexpressions --------------------------
# `combine_fractions` and `combine_powers` intentionally work on the top
# level only.  A result such as ln((x^2)/(d) + (x)/(d) + 1/(d)) or an
# expanded polynomial containing a^(2/3)*a^(2/3) therefore keeps its
# unsimplified pieces: there is no top-level fraction/product for the
# existing passes to see.
#
# The walk below rebuilds the tree bottom-up and, at every node, does two
# limited local rewrites:
#   * Add: merge terms whose denominators are already identical, without
#     computing an LCM or expanding anything;
#   * Mul: merge repeated bases, including rational powers.
# It never expands brackets, so it is safe to run inside function arguments.

list fn_val;
list fn_done;
var fn_gen = 0;
var fn_arena_gen = -1;
var fn_busy = false;
list fn_keep;
list fn_g_den;
list fn_g_num;
list fn_g_cnt;
list fn_g_first;

func fn_merge_same_den(root) {
    fn_merge_same_den = 0;
    if $root == 0 or nd_kind[$root] != K.Add or err != "" { return 0; }
    fa_push_terms $root;
    delete fn_keep;
    delete fn_g_den;
    delete fn_g_num;
    delete fn_g_cnt;
    delete fn_g_first;
    local merged = false;
    local i = 1;
    until i > length(fa_terms) or err != "" {
        local t = fa_terms[i];
        tf_split t;
        local n0 = tf_num;
        local d0 = tf_den;
        if is_one(d0) {
            add t to fn_keep;
        } else {
            local g = 1;
            until g > length(fn_g_den) or nd_sig[fn_g_den[g]] == nd_sig[d0] { g++; }
            if g <= length(fn_g_den) {
                mk_add fn_g_num[g], n0;
                fn_g_num[g] = mk_add;
                fn_g_cnt[g] = fn_g_cnt[g] + 1;
                merged = true;
            } else {
                add d0 to fn_g_den;
                add n0 to fn_g_num;
                add 1 to fn_g_cnt;
                add t to fn_g_first;
            }
        }
        i++;
    }
    if err != "" { err = ""; return 0; }
    if merged == false { return 0; }
    local out = 0;
    i = 1;
    until i > length(fn_keep) or err != "" {
        if out == 0 {
            out = fn_keep[i];
        } else {
            mk_add out, fn_keep[i];
            out = mk_add;
        }
        i++;
    }
    i = 1;
    until i > length(fn_g_den) or err != "" {
        local term = 0;
        if fn_g_cnt[i] == 1 {
            term = fn_g_first[i];
        } else {
            mk_pow fn_g_den[i], -1;
            local inv = mk_pow;
            mk_mul fn_g_num[i], inv;
            term = mk_mul;
        }
        if out == 0 {
            out = term;
        } else {
            mk_add out, term;
            out = mk_add;
        }
        i++;
    }
    if err != "" { err = ""; return 0; }
    return out;
}

proc fn_tidy_nested root {
    fn_tidy_nested = 0;
    if $root == 0 or err != "" { return 0; }
    local rk = nd_kind[$root];
    if fn_busy or (rk <= K.Var and not is_container($root)) {
        fn_tidy_nested = $root;
        return 0;
    }
    if fn_arena_gen != arena_gen or fn_gen >= 1000000000 {
        delete fn_done;
        delete fn_val;
        fn_gen = 0;
        fn_arena_gen = arena_gen;
    }
    fn_gen++;
    fn_busy = true;
    local r = vm_ineq(46, $root, 0);
    fn_busy = false;
    if err != "" { fn_tidy_nested = 0; }
    else { fn_tidy_nested = r; }
}
