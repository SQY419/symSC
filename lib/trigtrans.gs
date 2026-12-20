# Trigonometric rewriting commands (AST walkers in lang/alg.sl; big-int even
# power reduction stays native here).

list tt_ep_terms;
var tt_fast_even = false;

func tt_is_even_str(s) {
    local n = length($s);
    if n == 0 { return false; }
    local ch = $s[n];
    return ch == "0" or ch == "2" or ch == "4" or ch == "6" or ch == "8";
}

func tt_div2_str(s) {
    local out = "";
    local carry = 0;
    local i = 1;
    local n = length($s);
    until i > n {
        local d = ($s[i] + 0) + carry * 10;
        local q = floor(d / 2);
        carry = d % 2;
        if out != "" or q > 0 {
            out &= q;
        }
        i++;
    }
    if out == "" { out = "0"; }
    return out;
}

proc tt_pow2_frac c_str, den_exp, neg {
    tt_pow2_frac = 0;
    local num_s = $c_str;
    local p = $den_exp;
    until p <= 0 or not tt_is_even_str(num_s) {
        num_s = tt_div2_str(num_s);
        p--;
    }
    if num_s == "0" {
        mk_num 0, 1;
        tt_pow2_frac = mk_num;
    } elif p == 0 {
        if $neg { bi_neg_str num_s; num_s = bi_neg_str; }
        if is_safe_int_str(num_s) {
            mk_num num_s + 0, 1;
            tt_pow2_frac = mk_num;
        } else {
            mk_big num_s;
            tt_pow2_frac = mk_big;
        }
    } elif p <= 52 and is_safe_int_str(num_s) {
        local dv = 1;
        local j = 0;
        until j >= p { dv = dv * 2; j++; }
        local nv = num_s + 0;
        if $neg { nv = -nv; }
        mk_num nv, dv;
        tt_pow2_frac = mk_num;
    } else {
        bi_pow_str "2", p;
        local den_s = bi_pow_str;
        if err == "" {
            mk_big den_s;
            local bd = mk_big;
            local pid = new_node(K.Pow, bd, 0, -1, 1, "");
            if pid != 0 {
                nd_sig[pid] = "P(" & nd_sig[bd] & ",-1)";
                nd_deg[pid] = 0;
            }
            if num_s == "1" {
                if $neg {
                    mk_num -1, 1;
                    local m1 = mk_num;
                    local mid = new_node(K.Mul, m1, pid, 0, 1, "");
                    if mid != 0 {
                        nd_sig[mid] = "M[" & nd_sig[m1] & ";" & nd_sig[pid] & "]";
                        nd_deg[mid] = 0;
                    }
                    tt_pow2_frac = mid;
                } else {
                    tt_pow2_frac = pid;
                }
            } elif is_safe_int_str(num_s) {
                local nv = num_s + 0;
                if $neg { nv = -nv; }
                mk_num nv, 1;
                local bn = mk_num;
                local mid = new_node(K.Mul, bn, pid, 0, 1, "");
                if mid != 0 {
                    nd_sig[mid] = "M[" & nd_sig[bn] & ";" & nd_sig[pid] & "]";
                    nd_deg[mid] = 0;
                }
                tt_pow2_frac = mid;
            } else {
                mk_big num_s;
                local bn = mk_big;
                local mid = new_node(K.Mul, bn, pid, 0, 1, "");
                if mid != 0 {
                    nd_sig[mid] = "M[" & nd_sig[bn] & ";" & nd_sig[pid] & "]";
                    nd_deg[mid] = 0;
                }
                if $neg {
                    mk_num -1, 1;
                    local m1 = mk_num;
                    local mid2 = new_node(K.Mul, m1, mid, 0, 1, "");
                    if mid2 != 0 {
                        nd_sig[mid2] = "M[" & nd_sig[m1] & ";" & nd_sig[mid] & "]";
                        nd_deg[mid2] = 0;
                    }
                    tt_pow2_frac = mid2;
                } else {
                    tt_pow2_frac = mid;
                }
            }
        }
    }
}

proc tt_even_pow kind, arg, n {
    tt_even_pow = 0;
    delete tt_ep_terms;
    local m = $n / 2;
    local fast = ($n > 12);
    local c = "1";
    local k = 0;
    until k >= m or err != "" {
        local is_neg = false;
        if $kind == K.Sin {
            local pp = m - k;
            if pp % 2 == 1 { is_neg = true; }
        }
        tt_pow2_frac c, $n - 1, is_neg;
        local co = tt_pow2_frac;
        if err == "" {
            local mult = $n - 2 * k;
            mk_num mult, 1;
            mk_mul mk_num, $arg;
            local ang2 = mk_mul;
            mk_func K.Cos, ang2;
            local ct = mk_func;
            if fast {
                local term = new_node(K.Mul, co, ct, 0, 1, "");
                if term != 0 {
                    nd_sig[term] = "M[" & nd_sig[co] & ";" & nd_sig[ct] & "]";
                    nd_deg[term] = nd_deg[ct];
                }
                add term to tt_ep_terms;
            } else {
                mk_mul co, ct;
                add mk_mul to tt_ep_terms;
            }
            bi_mul_str c, int_str($n - k);
            local prod = bi_mul_str;
            bi_div_str prod, int_str(k + 1);
            c = bi_div_str;
        }
        k++;
    }
    if err == "" {
        tt_pow2_frac c, $n, false;
        if err == "" {
            add tt_pow2_frac to tt_ep_terms;
        }
    }
    if err == "" {
        local cnt = length(tt_ep_terms);
        if cnt == 0 {
            mk_num 0, 1;
            tt_even_pow = mk_num;
        } else {
            until cnt <= 1 or err != "" {
                local half = 0;
                local idx = 1;
                until idx > cnt or err != "" {
                    if idx + 1 <= cnt {
                        if fast {
                            local lnode = tt_ep_terms[idx];
                            local rnode = tt_ep_terms[idx + 1];
                            local anode = new_node(K.Add, lnode, rnode, 0, 1, "");
                            if anode != 0 {
                                nd_sig[anode] = "A[" & nd_sig[lnode] & ";" & nd_sig[rnode] & "]";
                                local dl = nd_deg[lnode];
                                local dr = nd_deg[rnode];
                                if dr > dl { dl = dr; }
                                nd_deg[anode] = dl;
                            }
                            half++;
                            tt_ep_terms[half] = anode;
                        } else {
                            mk_add tt_ep_terms[idx], tt_ep_terms[idx + 1];
                            half++;
                            tt_ep_terms[half] = mk_add;
                        }
                    } else {
                        half++;
                        tt_ep_terms[half] = tt_ep_terms[idx];
                    }
                    idx += 2;
                }
                cnt = half;
            }
            if err == "" { tt_even_pow = tt_ep_terms[1]; }
        }
    }
    if err != "" { tt_even_pow = 0; }
}

func tt_has_sym_den(root) {
    if $root == 0 { return false; }
    return vm_alg_run(3, $root, 0, 0) == 1;
}

proc tt_apply root, mode {
    tt_fast_even = false;
    tt_apply = vm_alg_run(2, $root, $mode, 0);
}

# ---------------------------------------------------------------------------
# Collapse tan(u/2) rational forms back to sin/cos of 2*u when that lowers
# the number of trigonometric nodes.  This is used by simplify, trigcos and
# the integration command (never by the explicit halftan transformation).
# ---------------------------------------------------------------------------

list ttg_stk;

func tt_half_arg(x) {
    if nd_kind[$x] != K.Mul { return 0; }
    local a1 = nd_a[$x];
    local b1 = nd_b[$x];
    if nd_kind[a1] == K.Num and nd_den[a1] == 2 and abs(nd_num[a1]) == 1 { return 1; }
    if nd_kind[b1] == K.Num and nd_den[b1] == 2 and abs(nd_num[b1]) == 1 { return 1; }
    return 0;
}

func tt_trig_count(root) {
    if $root == 0 { return 0; }
    delete ttg_stk;
    local sp = 1;
    add $root to ttg_stk;
    local cnt = 0;
    until sp == 0 {
        local n = ttg_stk[sp];
        sp--;
        local k = nd_kind[n];
        if k >= K.Sin and k <= K.Tan { cnt++; }
        if k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp {
            sp++;
            if sp > length(ttg_stk) { add nd_b[n] to ttg_stk; } else { ttg_stk[sp] = nd_b[n]; }
            sp++;
            if sp > length(ttg_stk) { add nd_a[n] to ttg_stk; } else { ttg_stk[sp] = nd_a[n]; }
        } elif k == K.Pow {
            sp++;
            if sp > length(ttg_stk) { add nd_a[n] to ttg_stk; } else { ttg_stk[sp] = nd_a[n]; }
        } elif (k >= K.Sin and k <= K.Atan) or k == K.Sgn or k == K.Approx or k == K.Unknown {
            sp++;
            if sp > length(ttg_stk) { add nd_a[n] to ttg_stk; } else { ttg_stk[sp] = nd_a[n]; }
        } elif k == K.Psi {
            sp++;
            if sp > length(ttg_stk) { add nd_b[n] to ttg_stk; } else { ttg_stk[sp] = nd_b[n]; }
            sp++;
            if sp > length(ttg_stk) { add nd_a[n] to ttg_stk; } else { ttg_stk[sp] = nd_a[n]; }
        }
    }
    return cnt;
}

func tt_has_half_tan(root) {
    if $root == 0 { return 0; }
    delete ttg_stk;
    local sp = 1;
    add $root to ttg_stk;
    until sp == 0 {
        local n = ttg_stk[sp];
        sp--;
        local k = nd_kind[n];
        if k == K.Tan and tt_half_arg(nd_a[n]) == 1 { return 1; }
        if k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp {
            sp++;
            if sp > length(ttg_stk) { add nd_b[n] to ttg_stk; } else { ttg_stk[sp] = nd_b[n]; }
            sp++;
            if sp > length(ttg_stk) { add nd_a[n] to ttg_stk; } else { ttg_stk[sp] = nd_a[n]; }
        } elif k == K.Pow {
            sp++;
            if sp > length(ttg_stk) { add nd_a[n] to ttg_stk; } else { ttg_stk[sp] = nd_a[n]; }
        } elif (k >= K.Sin and k <= K.Atan) or k == K.Sgn or k == K.Approx or k == K.Unknown {
            sp++;
            if sp > length(ttg_stk) { add nd_a[n] to ttg_stk; } else { ttg_stk[sp] = nd_a[n]; }
        } elif k == K.Psi {
            sp++;
            if sp > length(ttg_stk) { add nd_b[n] to ttg_stk; } else { ttg_stk[sp] = nd_b[n]; }
            sp++;
            if sp > length(ttg_stk) { add nd_a[n] to ttg_stk; } else { ttg_stk[sp] = nd_a[n]; }
        }
    }
    return 0;
}

func trig_half_tidy(root) {
    if $root == 0 or err != "" { return 0; }
    if tt_has_half_tan($root) == 0 { return 0; }
    local oc = tt_trig_count($root);
    local cand = vm_alg_run(2, $root, 10, 0);
    if cand == 0 or err != "" { err = ""; return 0; }
    local c7 = vm_alg_run(2, cand, 7, 0);
    if c7 == 0 or err != "" { err = ""; return 0; }
    cand = c7;
    trig_simplify cand;
    if err == "" and trig_simplify != 0 { cand = trig_simplify; }
    if err != "" { err = ""; return 0; }
    expand_expr cand;
    if err == "" and expand_expr != 0 { cand = expand_expr; }
    if err != "" { err = ""; return 0; }
    if tt_has_sym_den(cand) == 1 {
        combine_fractions cand;
        if err == "" and combine_fractions != 0 { cand = combine_fractions; }
        if err != "" { err = ""; return 0; }
    }
    rules_simplify cand;
    if err == "" and rules_simplify != 0 { cand = rules_simplify; }
    if err != "" { err = ""; return 0; }
    local c2 = vm_alg_run(2, cand, 2, 0);
    if c2 == 0 or err != "" { err = ""; return 0; }
    rules_simplify c2;
    if err == "" and rules_simplify != 0 { cand = rules_simplify; }
    if err != "" { err = ""; return 0; }
    local nc = tt_trig_count(cand);
    if nc < oc { return cand; }
    return 0;
}
