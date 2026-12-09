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
            mk_num 1, 1;
            local common = mk_num;
            delete fa_uniq;
            local big_den_cnt = 0;
            i = 1;
            until i > length(fa_dens) or big_den_cnt > 4 {
                local found = false;
                local j = 1;
                until j > length(fa_uniq) or found {
                    if nd_sig[fa_uniq[j]] == nd_sig[fa_dens[i]] { found = true; }
                    else { j++; }
                }
                if found == false {
                    add fa_dens[i] to fa_uniq;
                    local fd = fa_dens[i];
                    if nd_kind[fd] == K.Big or (nd_kind[fd] == K.Pow and nd_kind[nd_a[fd]] == K.Big) {
                        big_den_cnt++;
                    }
                    mk_mul common, fd;
                    common = mk_mul;
                }
                i++;
            }
            if big_den_cnt > 4 {
                combine_fractions = 0;
            } else {
                mk_num 0, 1;
                local sum = mk_num;
                i = 1;
                until i > length(fa_nums) {
                    local term = 0;
                    if nd_sig[fa_dens[i]] == nd_sig[common] {
                        term = fa_nums[i];
                    } else {
                        mk_pow fa_dens[i], -1;
                        local inv = mk_pow;
                        mk_mul fa_nums[i], common;
                        local base = mk_mul;
                        mk_mul base, inv;
                        term = mk_mul;
                    }
                    mk_add sum, term;
                    sum = mk_add;
                    i++;
                }
                rules_simplify sum;
                if err == "" { sum = rules_simplify; }
                if fa_sum_has_mul(sum) {
                    expand_expr sum;
                    if err == "" { sum = expand_expr; }
                    rules_simplify sum;
                    if err == "" { sum = rules_simplify; }
                }
                if err == "" { sum = rules_simplify; }
                mk_pow common, -1;
                local invc = mk_pow;
                mk_mul sum, invc;
                if err == "" {
                    combine_fractions = mk_mul;
                    frac_combined = true;
                }
                else { combine_fractions = 0; }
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
            } elif k0 == K.Pow or (k0 >= K.Sin and k0 <= K.Atan) or k0 == K.Unknown {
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
            } elif k == K.Sqrt or k == K.Exp or k == K.Ln or (k >= K.Sin and k <= K.Atan) {
                mk_func k, frn_val[nd_a[n]];
                r = mk_func;
            } elif k == K.Unknown {
                mk_genfunc nd_txt[n], frn_val[nd_a[n]];
                r = mk_genfunc;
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
            rn = rn * nd_num[cf];
            rd = rd * nd_den[cf];
            if abs(rn) > 1000000000 or rd > 1000000000 { return out; }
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
