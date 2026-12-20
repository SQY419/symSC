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
list fa_mscan;
list fa_uniq;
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
    delete fa_mscan;
    local sp = 0;
    sp++; add $root to fa_mscan;
    until sp == 0 {
        local x = fa_mscan[sp];
        sp--;
        if nd_kind[x] == K.Mul { return true; }
        elif nd_kind[x] == K.Add {
            sp++;
            if sp > length(fa_mscan) { add nd_b[x] to fa_mscan; } else { fa_mscan[sp] = nd_b[x]; }
            sp++;
            if sp > length(fa_mscan) { add nd_a[x] to fa_mscan; } else { fa_mscan[sp] = nd_a[x]; }
        } elif nd_kind[x] == K.Pow or (nd_kind[x] >= K.Sin and nd_kind[x] <= K.Atan) {
            sp++;
            if sp > length(fa_mscan) { add nd_a[x] to fa_mscan; } else { fa_mscan[sp] = nd_a[x]; }
        }
    }
    return false;
}

proc combine_fractions root {
    combine_fractions = 0;
    if $root == 0 or nd_kind[$root] != K.Add or err != "" {
        combine_fractions = 0;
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
            combine_fractions = 0;
        } else {
            delete fa_lcm_base;
            delete fa_lcm_exp;
            local big_den_cnt = 0;
            i = 1;
            until i > length(fa_dens) or big_den_cnt > 4 {
                fa_extract_den_facs fa_dens[i];
                local fi = 1;
                until fi > length(fa_df_base) or big_den_cnt > 4 {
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
            if big_den_cnt > 4 {
                combine_fractions = 0;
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
                    combine_fractions = mk_mul;
                    frac_combined = true;
                } else {
                    combine_fractions = 0;
                }
            }
        }
    }
}

# Combine fractional terms in a coefficient.  Series coefficients look like
# (number) * (Add of fractions) or a bare Add.  Only the top Add is combined:
# a recursive walk makes combine_fractions expand numerators until the node
# arena overflows, and a verbose-but-exact coefficient is better than a
# failure.  Errors here are swallowed so the caller keeps the unsimplified form.
list cft_facs;

proc frac_tidy root {
    frac_tidy = 0;
    if $root == 0 {
        frac_tidy = 0;
    } else {
        local k = nd_kind[$root];
        local out = 0;
        if k == K.Add {
            combine_fractions $root;
            if combine_fractions != 0 { out = combine_fractions; }
        } elif k == K.Mul {
            delete cft_facs;
            add $root to cft_facs;
            until length(cft_facs) == 0 {
                local si = length(cft_facs);
                local x = cft_facs[si];
                delete cft_facs[si];
                if nd_kind[x] == K.Mul {
                    add nd_b[x] to cft_facs;
                    add nd_a[x] to cft_facs;
                }
            }
            local i = 1;
            local acc = 0;
            local changed = false;
            until i > length(cft_facs) {
                local f = cft_facs[i];
                local nf = f;
                if changed == false and nd_kind[f] == K.Add {
                    local cf = 0;
                    combine_fractions f;
                    if combine_fractions != 0 {
                        cf = combine_fractions;
                        changed = true;
                    }
                    if changed { nf = cf; }
                }
                if acc == 0 { acc = nf; }
                else { mk_mul acc, nf; acc = mk_mul; }
                i++;
            }
            if changed { out = acc; }
        }
        if err != "" {
            err = "";
            frac_tidy = 0;
        } else {
            frac_tidy = out;
        }
    }
}

# ---- pull rational denominators out of a numerator sum --------------------
# (1/3*a^2 + 1)/a  ->  (a^2 + 3)/(3*a)
# Only the top-level terms of the numerator Add are inspected, and the pass
# is idempotent: after scaling, the coefficients are integers.

list frn_val;
list frn_node;
list frn_state;
list frn_facs;
list frn_num;
list frn_den;
list frn_terms;
list frn_stk;
list frn_cn;
list frn_cd;
list frn_rest;
list frn_keep;

proc frn_collect_terms src {
    delete frn_terms;
    delete frn_stk;
    local sp = 1;
    add $src to frn_stk;
    until sp == 0 {
        local n = frn_stk[sp];
        sp--;
        if nd_kind[n] == K.Add {
            sp++;
            if sp > length(frn_stk) { add nd_b[n] to frn_stk; } else { frn_stk[sp] = nd_b[n]; }
            sp++;
            if sp > length(frn_stk) { add nd_a[n] to frn_stk; } else { frn_stk[sp] = nd_a[n]; }
        } else {
            add n to frn_terms;
        }
    }
}

# Scale every term of the Add by q and return the new Add.
func frn_scale_terms(q) {
    if $q <= 0 { return 0; }
    local limit = floor(MAX_SAFE / $q);
    local j = 1;
    until j > length(frn_terms) {
        if abs(frn_cn[j]) > limit { return 0; }
        j++;
    }
    local acc = 0;
    local i = 1;
    until i > length(frn_terms) {
        local cn = frn_cn[i] * $q;
        local cd = frn_cd[i];
        local rest = frn_rest[i];
        local t = 0;
        if rest == 1 {
            mk_num cn, cd;
            t = mk_num;
        } else {
            if cd == 1 and cn == 1 {
                t = rest;
            } elif cd == 1 and cn == -1 {
                mk_neg rest;
                t = mk_neg;
            } else {
                mk_num cn, cd;
                local cnode = mk_num;
                if cnode == 0 or err != "" { return 0; }
                mk_mul cnode, rest;
                t = mk_mul;
            }
        }
        if t == 0 or err != "" { return 0; }
        if acc == 0 { acc = t; } else { mk_add acc, t; acc = mk_add; }
        if acc == 0 or err != "" { return 0; }
        i++;
    }
    return acc;
}

func frac_ratio_norm(root) {
    local orig = $root;
    if $root == 0 or err != "" { return 0; }
    # Fast scan: skip O(node_count) pass when no negative exponent exists anywhere in the tree.
    delete frn_stk;
    local fsp = 1;
    add $root to frn_stk;
    local has_neg = false;
    until fsp == 0 or has_neg {
        local fx = frn_stk[fsp];
        fsp--;
        local fk = nd_kind[fx];
        if fk == K.Pow and nd_num[fx] < 0 {
            has_neg = true;
        } elif fk == K.PowE and nd_kind[nd_b[fx]] == K.Num and nd_num[nd_b[fx]] < 0 {
            has_neg = true;
        } elif fk == K.Add or fk == K.Mul or fk == K.PowE {
            fsp++;
            if fsp > length(frn_stk) { add nd_b[fx] to frn_stk; } else { frn_stk[fsp] = nd_b[fx]; }
            fsp++;
            if fsp > length(frn_stk) { add nd_a[fx] to frn_stk; } else { frn_stk[fsp] = nd_a[fx]; }
        } elif fk == K.Pow or (fk >= K.Sin and fk <= K.Atan) or fk == K.Sgn or fk == K.Approx or fk == K.Unknown {
            fsp++;
            if fsp > length(frn_stk) { add nd_a[fx] to frn_stk; } else { frn_stk[fsp] = nd_a[fx]; }
        } elif fk == K.Psi {
            fsp++;
            if fsp > length(frn_stk) { add nd_b[fx] to frn_stk; } else { frn_stk[fsp] = nd_b[fx]; }
            fsp++;
            if fsp > length(frn_stk) { add nd_a[fx] to frn_stk; } else { frn_stk[fsp] = nd_a[fx]; }
        }
    }
    if not has_neg { return $root; }
    delete frn_val;
    delete frn_node;
    delete frn_state;
    local i = 1;
    until i > node_count { add 0 to frn_val; i++; }
    local sp = 1;
    add $root to frn_node;
    add 0 to frn_state;
    until sp == 0 or err != "" {
        local n = frn_node[sp];
        local st = frn_state[sp];
        sp--;
        if st == 0 {
            sp++;
            if sp > length(frn_node) { add n to frn_node; add 1 to frn_state; }
            else { frn_node[sp] = n; frn_state[sp] = 1; }
            local k0 = nd_kind[n];
            if k0 == K.Add or k0 == K.Mul or k0 == K.PowE {
                sp++;
                if sp > length(frn_node) { add nd_b[n] to frn_node; add 0 to frn_state; }
                else { frn_node[sp] = nd_b[n]; frn_state[sp] = 0; }
                sp++;
                if sp > length(frn_node) { add nd_a[n] to frn_node; add 0 to frn_state; }
                else { frn_node[sp] = nd_a[n]; frn_state[sp] = 0; }
            } elif k0 == K.Pow or (k0 >= K.Sin and k0 <= K.Atan) or k0 == K.Sgn or k0 == K.Approx or k0 == K.Unknown {
                sp++;
                if sp > length(frn_node) { add nd_a[n] to frn_node; add 0 to frn_state; }
                else { frn_node[sp] = nd_a[n]; frn_state[sp] = 0; }
            } elif k0 == K.Psi {
                sp++;
                if sp > length(frn_node) { add nd_b[n] to frn_node; add 0 to frn_state; }
                else { frn_node[sp] = nd_b[n]; frn_state[sp] = 0; }
                sp++;
                if sp > length(frn_node) { add nd_a[n] to frn_node; add 0 to frn_state; }
                else { frn_node[sp] = nd_a[n]; frn_state[sp] = 0; }
            }
        } else {
            local k = nd_kind[n];
            local r = n;
            if k == K.Add {
                mk_add frn_val[nd_a[n]], frn_val[nd_b[n]];
                r = mk_add;
            } elif k == K.Mul {
                mk_mul frn_val[nd_a[n]], frn_val[nd_b[n]];
                r = mk_mul;
                local rapp = frn_apply(r);
                if rapp != 0 { r = rapp; }
            } elif k == K.Pow {
                mk_pow frn_val[nd_a[n]], nd_num[n];
                r = mk_pow;
            } elif k == K.PowE {
                mk_pow_expr frn_val[nd_a[n]], frn_val[nd_b[n]];
                r = mk_pow_expr;
            } elif (k >= K.Sin and k <= K.Atan) or k == K.Sgn or k == K.Approx {
                mk_func k, frn_val[nd_a[n]];
                r = mk_func;
            } elif k == K.Unknown {
                mk_genfunc nd_txt[n], frn_val[nd_a[n]];
                r = mk_genfunc;
            } elif k == K.Psi {
                psi_make frn_val[nd_a[n]], frn_val[nd_b[n]];
                r = psi_make;
            }
            if err != "" { return 0; }
            frn_val[n] = r;
        }
    }
    if err != "" { return 0; }
    local out = frn_val[$root];
    return frn_apply(out);
}

# Rewrite one product node: move the common denominator of an additive
# numerator into the denominator.
func frn_apply(m) {
    local out = $m;
    if out == 0 or err != "" { return out; }
    delete frn_facs;
    add out to frn_facs;
    local fi = 1;
    until fi > length(frn_facs) {
        local f = frn_facs[fi];
        if nd_kind[f] == K.Mul {
            add nd_b[f] to frn_facs;
            add nd_a[f] to frn_facs;
            delete frn_facs[fi];
        } else {
            fi++;
        }
    }
    delete frn_num;
    delete frn_den;
    fi = 1;
    until fi > length(frn_facs) {
        local g = frn_facs[fi];
        local is_den = false;
        if nd_kind[g] == K.Pow and nd_num[g] < 0 { is_den = true; }
        elif nd_kind[g] == K.PowE and nd_kind[nd_b[g]] == K.Num and nd_num[nd_b[g]] < 0 { is_den = true; }
        if is_den { add g to frn_den; } else { add g to frn_num; }
        fi++;
    }
    if length(frn_den) == 0 { return out; }

    # Move a rational numerator coefficient into the denominator:
    # (1/3*(x+1))/a -> (x+1)/(3*a).  This is a node rewrite, so later
    # operations see the merged fraction too.
    local rn = 1;
    local rd = 1;
    delete frn_keep;
    fi = 1;
    until fi > length(frn_num) {
        local cf = frn_num[fi];
        if nd_kind[cf] == K.Num {
            local ann = abs(nd_num[cf]);
            local andd = nd_den[cf];
            if (ann > 0 and abs(rn) > floor(1000000000 / ann)) or (andd > 0 and rd > floor(1000000000 / andd)) {
                return out;
            }
            rn = rn * nd_num[cf];
            rd = rd * nd_den[cf];
        } else {
            add cf to frn_keep;
        }
        fi++;
    }
    if abs(rn) > 1000000000 or rd > 1000000000 { return out; }
    if rd > 1 {
        local cg = gcd_i(rn, rd);
        if cg > 1 { rn = floor(rn / cg); rd = floor(rd / cg); }
    }
    if rd > 1 {
        delete frn_num;
        if rn != 1 or length(frn_keep) == 0 {
            mk_num rn, 1;
            if err != "" { err = ""; return out; }
            add mk_num to frn_num;
        }
        fi = 1;
        until fi > length(frn_keep) {
            add frn_keep[fi] to frn_num;
            fi++;
        }
        mk_num rd, 1;
        if err != "" { err = ""; return out; }
        add mk_num to frn_den;
    }
    # Locate the single Add factor in the numerator.
    local add_i = 0;
    local add_cnt = 0;
    fi = 1;
    until fi > length(frn_num) {
        if nd_kind[frn_num[fi]] == K.Add {
            if add_cnt > 0 { return out; }
            add_cnt = 1;
            add_i = fi;
        }
        fi++;
    }
    if add_cnt == 0 { return out; }
    local addf = frn_num[add_i];
    frn_collect_terms addf;
    delete frn_cn;
    delete frn_cd;
    delete frn_rest;
    local q = 1;
    i = 1;
    until i > length(frn_terms) {
        local t = frn_terms[i];
        local cn = 1;
        local cd = 1;
        local rest = t;
        if nd_kind[t] == K.Num {
            cn = nd_num[t];
            cd = nd_den[t];
            rest = 1;
        } elif nd_kind[t] == K.Mul {
            if nd_kind[nd_a[t]] == K.Num {
                cn = nd_num[nd_a[t]];
                cd = nd_den[nd_a[t]];
                rest = nd_b[t];
            } elif nd_kind[nd_b[t]] == K.Num {
                cn = nd_num[nd_b[t]];
                cd = nd_den[nd_b[t]];
                rest = nd_a[t];
            }
        }
        add cn to frn_cn;
        add cd to frn_cd;
        add rest to frn_rest;
        local lg = gcd_i(cd, q);
        local step = floor(cd / lg);
        if step > floor(1000000 / q) { return out; }
        q = step * q;
        i++;
    }
    if q <= 1 { return out; }
    local scaled = frn_scale_terms(q);
    if scaled == 0 or err != "" { err = ""; return out; }
    # Rebuild: product of numerator factors with the scaled Add, over the
    # old denominator times q.
    local num = 0;
    fi = 1;
    until fi > length(frn_num) or err != "" {
        local h = frn_num[fi];
        if fi == add_i { h = scaled; }
        if num == 0 { num = h; } else { mk_mul num, h; num = mk_mul; }
        fi++;
    }
    if err != "" { err = ""; return out; }
    local den = 0;
    mk_num q, 1;
    if err != "" { err = ""; return out; }
    den = mk_num;
    fi = 1;
    until fi > length(frn_den) or err != "" {
        local e = frn_den[fi];
        local u = 0;
        if nd_kind[e] == K.Num {
            # A rational numerator coefficient moved here by the merge above.
            u = e;
        } elif nd_kind[e] == K.Pow {
            mk_pow nd_a[e], -nd_num[e];
            u = mk_pow;
        } else {
            mk_num 0 - nd_num[nd_b[e]], nd_den[nd_b[e]];
            local ne = mk_num;
            mk_pow_expr nd_a[e], ne;
            u = mk_pow_expr;
        }
        if err == "" and u != 0 { mk_mul den, u; den = mk_mul; }
        fi++;
    }
    if err != "" or num == 0 or den == 0 { err = ""; return out; }
    mk_pow den, -1;
    local inv = mk_pow;
    mk_mul num, inv;
    if err != "" { err = ""; return out; }
    return mk_mul;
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
list fn_node;
list fn_state;
var fn_sp = 0;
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
    delete fn_val;
    local i = 1;
    local base_count = node_count;
    until i > base_count { add 0 to fn_val; i++; }
    delete fn_node;
    delete fn_state;
    fn_sp = 0;
    fn_sp++;
    add $root to fn_node;
    add 0 to fn_state;
    until fn_sp == 0 or err != "" {
        local n = fn_node[fn_sp];
        local st = fn_state[fn_sp];
        fn_sp--;
        if st == 0 {
            fn_sp++;
            if fn_sp > length(fn_node) {
                add n to fn_node;
                add 1 to fn_state;
            } else {
                fn_node[fn_sp] = n;
                fn_state[fn_sp] = 1;
            }
            local k0 = nd_kind[n];
            if k0 == K.Add or k0 == K.Mul or k0 == K.PowE or k0 == K.Cmp {
                fn_sp++;
                if fn_sp > length(fn_node) { add nd_b[n] to fn_node; add 0 to fn_state; }
                else { fn_node[fn_sp] = nd_b[n]; fn_state[fn_sp] = 0; }
                fn_sp++;
                if fn_sp > length(fn_node) { add nd_a[n] to fn_node; add 0 to fn_state; }
                else { fn_node[fn_sp] = nd_a[n]; fn_state[fn_sp] = 0; }
            } elif k0 == K.Pow {
                fn_sp++;
                if fn_sp > length(fn_node) { add nd_a[n] to fn_node; add 0 to fn_state; }
                else { fn_node[fn_sp] = nd_a[n]; fn_state[fn_sp] = 0; }
            } elif (k0 >= K.Sin and k0 <= K.Atan) or k0 == K.Sgn or k0 == K.Approx or k0 == K.Unknown {
                fn_sp++;
                if fn_sp > length(fn_node) { add nd_a[n] to fn_node; add 0 to fn_state; }
                else { fn_node[fn_sp] = nd_a[n]; fn_state[fn_sp] = 0; }
            } elif k0 == K.Psi {
                fn_sp++;
                if fn_sp > length(fn_node) { add nd_b[n] to fn_node; add 0 to fn_state; }
                else { fn_node[fn_sp] = nd_b[n]; fn_state[fn_sp] = 0; }
                fn_sp++;
                if fn_sp > length(fn_node) { add nd_a[n] to fn_node; add 0 to fn_state; }
                else { fn_node[fn_sp] = nd_a[n]; fn_state[fn_sp] = 0; }
            }
        } else {
            local k = nd_kind[n];
            local r = n;
            if k == K.Add {
                mk_add fn_val[nd_a[n]], fn_val[nd_b[n]];
                r = mk_add;
                if err == "" and r != 0 {
                    local mn = fn_merge_same_den(r);
                    if err == "" and mn != 0 { r = mn; }
                }
            } elif k == K.Mul {
                mk_mul fn_val[nd_a[n]], fn_val[nd_b[n]];
                r = mk_mul;
                if err == "" and r != 0 {
                    combine_powers r;
                    local cp = combine_powers;
                    if err == "" and cp != 0 { r = cp; }
                }
            } elif k == K.Pow {
                mk_pow fn_val[nd_a[n]], nd_num[n];
                r = mk_pow;
            } elif k == K.PowE {
                mk_pow_expr fn_val[nd_a[n]], fn_val[nd_b[n]];
                r = mk_pow_expr;
            } elif k == K.Cmp {
                if fn_val[nd_a[n]] == nd_a[n] and fn_val[nd_b[n]] == nd_b[n] {
                    r = n;
                } else {
                    mk_cmp fn_val[nd_a[n]], fn_val[nd_b[n]], nd_num[n];
                    r = mk_cmp;
                }
            } elif k == K.Unknown {
                mk_genfunc nd_txt[n], fn_val[nd_a[n]];
                r = mk_genfunc;
            } elif k == K.Psi {
                psi_make fn_val[nd_a[n]], fn_val[nd_b[n]];
                r = psi_make;
            } elif (k >= K.Sin and k <= K.Atan) or k == K.Sgn or k == K.Approx {
                mk_func k, fn_val[nd_a[n]];
                r = mk_func;
            }
            if err != "" { fn_tidy_nested = 0; return 0; }
            fn_val[n] = r;
        }
    }
    if err != "" {
        fn_tidy_nested = 0;
    } else {
        fn_tidy_nested = fn_val[$root];
    }
}
