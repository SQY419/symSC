# Perfect-square polynomial extraction for sqrt.
# Sparse polynomial pool primitives stay native; AST collect/load/build and
# square-root extraction control flow live in lang/alg.sl.

var sqt_nv = 0;
var sqt_pcount = 0;
var sqt_ok = true;
var sqt_max_terms = 512;
var sqt_max_deg = 64;
var sqt_qn = 0;
var sqt_qd = 1;
var sqt_cur_pos = 1;
list sqt_min;
list sqt_names;
list sqt_start;
list sqt_len;
list sqt_tn;
list sqt_td;
list sqt_te;
list sqt_exp;

func sqt_new() {
    sqt_pcount++;
    add length(sqt_tn) + 1 to sqt_start;
    add 0 to sqt_len;
    if sqt_pcount > 20000 { sqt_ok = false; }
    return sqt_pcount;
}

proc sqt_zero_exp {
    delete sqt_exp;
    local v = 1;
    until v > sqt_nv { add 0 to sqt_exp; v++; }
    sqt_zero_exp = 0;
}

func sqt_add_term(pid, n, d) {
    if $n == 0 { return 0; }
    if sqt_len[$pid] >= sqt_max_terms { sqt_ok = false; return 0; }
    local found = 0;
    local i = 1;
    until i > sqt_len[$pid] or found != 0 {
        local pos = sqt_start[$pid] + i - 1;
        local same = true;
        local v = 1;
        until v > sqt_nv or same == false {
            if sqt_te[(pos - 1) * sqt_nv + v] != sqt_exp[v] { same = false; } else { v++; }
        }
        if same { found = i; }
        i++;
    }
    if found > 0 {
        local pos = sqt_start[$pid] + found - 1;
        rat_add sqt_tn[pos], sqt_td[pos], $n, $d;
        if rok == false { sqt_ok = false; }
        else { sqt_tn[pos] = rn; sqt_td[pos] = rd; }
    } else {
        add $n to sqt_tn;
        add $d to sqt_td;
        local v = 1;
        until v > sqt_nv { add sqt_exp[v] to sqt_te; v++; }
        sqt_len[$pid] = sqt_len[$pid] + 1;
    }
    return 1;
}

func sqt_set_term_exp(pid, i) {
    local pos = sqt_start[$pid] + $i - 1;
    local v = 1;
    until v > sqt_nv {
        sqt_exp[v] = sqt_te[(pos - 1) * sqt_nv + v];
        v++;
    }
    return 1;
}

func sqt_add(a, b, sign_b) {
    local out = sqt_new();
    local i = 1;
    until i > sqt_len[$a] {
        local pos = sqt_start[$a] + i - 1;
        local d1 = sqt_set_term_exp($a, i);
        local d2 = sqt_add_term(out, sqt_tn[pos], sqt_td[pos]);
        i++;
    }
    i = 1;
    until i > sqt_len[$b] {
        local pos = sqt_start[$b] + i - 1;
        local d1 = sqt_set_term_exp($b, i);
        local d2 = sqt_add_term(out, $sign_b * sqt_tn[pos], sqt_td[pos]);
        i++;
    }
    return out;
}

func sqt_mul(a, b) {
    local out = sqt_new();
    local i = 1;
    until i > sqt_len[$a] {
        local pa = sqt_start[$a] + i - 1;
        local j = 1;
        until j > sqt_len[$b] {
            local pb = sqt_start[$b] + j - 1;
            local good = true;
            local v = 1;
            until v > sqt_nv {
                local e = sqt_te[(pa - 1) * sqt_nv + v] + sqt_te[(pb - 1) * sqt_nv + v];
                if e > sqt_max_deg { good = false; } else { sqt_exp[v] = e; }
                v++;
            }
            if good {
                rat_mul sqt_tn[pa], sqt_td[pa], sqt_tn[pb], sqt_td[pb];
                if rok == false { sqt_ok = false; }
                else { local d0 = sqt_add_term(out, rn, rd); }
            } else {
                sqt_ok = false;
            }
            j++;
        }
        i++;
    }
    return out;
}

func sqt_leading(p) {
    local best = 0;
    local i = 1;
    until i > sqt_len[$p] {
        local pos = sqt_start[$p] + i - 1;
        if sqt_tn[pos] != 0 {
            if best == 0 { best = i; }
            else {
                local bpos = sqt_start[$p] + best - 1;
                local greater = false;
                local v = 1;
                until v > sqt_nv or greater {
                    local e = sqt_te[(pos - 1) * sqt_nv + v];
                    local b = sqt_te[(bpos - 1) * sqt_nv + v];
                    if e > b { greater = true; }
                    elif e < b { v = sqt_nv + 1; }
                    else { v++; }
                }
                if greater { best = i; }
            }
        }
        i++;
    }
    return best;
}

func sqt_op(op, a, b, c) {
    if $op == 0 {
        sqt_ok = true;
        sqt_pcount = 0;
        sqt_nv = 0;
        delete sqt_names;
        delete sqt_start;
        delete sqt_len;
        delete sqt_tn;
        delete sqt_td;
        delete sqt_te;
        return 1;
    } elif $op == 1 {
        local i = 1;
        until i > length(sqt_names) {
            if sqt_names[i] == $a { return 1; }
            i++;
        }
        add $a to sqt_names;
        local j = length(sqt_names);
        until j <= 1 or sqt_names[j - 1] <= $a {
            sqt_names[j] = sqt_names[j - 1];
            j--;
        }
        sqt_names[j] = $a;
        return 1;
    } elif $op == 2 {
        sqt_nv = length(sqt_names);
        if sqt_nv > 8 { sqt_ok = false; return 0; }
        sqt_zero_exp;
        return 1;
    } elif $op == 3 {
        if $a == 1 { if sqt_ok { return 1; } return 0; }
        elif $a == 2 { return sqt_nv; }
        elif $a == 3 { return sqt_len[$b]; }
        elif $a == 4 {
            local i = 1;
            until i > sqt_nv { if sqt_names[i] == $b { return i; } i++; }
            return 0;
        } elif $a == 5 {
            local i = 1;
            until i > sqt_len[$b] { if sqt_tn[sqt_start[$b] + i - 1] != 0 { return 0; } i++; }
            return 1;
        } elif $a == 6 {
            if sqt_len[$b] != 1 { return 0; }
            local pos = sqt_start[$b];
            if sqt_tn[pos] != 1 or sqt_td[pos] != 1 { return 0; }
            local v = 1;
            until v > sqt_nv { if sqt_te[(pos - 1) * sqt_nv + v] != 0 { return 0; } v++; }
            return 1;
        } elif $a == 7 { return sqt_leading($b); }
        elif $a == 8 { return sqt_names[$b]; }
        else { sqt_ok = false; return 0; }
    } elif $op == 4 {
        if $a == 1 {
            local out = sqt_new(); sqt_zero_exp;
            local d0 = sqt_add_term(out, $b, $c);
            return out;
        } elif $a == 2 {
            local out = sqt_new(); sqt_zero_exp;
            if $b >= 1 { sqt_exp[$b] = 1; }
            local d0 = sqt_add_term(out, 1, 1);
            return out;
        } elif $a == 3 { return sqt_add($b, $c, 1); }
        elif $a == 4 { return sqt_add($b, $c, -1); }
        elif $a == 5 { return sqt_mul($b, $c); }
        elif $a == 6 {
            local out = sqt_new(); sqt_zero_exp; local d0 = sqt_add_term(out, 1, 1);
            if $c == 0 { return out; }
            local base = $b;
            local k = $c;
            until k == 0 or sqt_ok == false {
                if k % 2 == 1 { out = sqt_mul(out, base); }
                k = floor(k / 2);
                if k > 0 { base = sqt_mul(base, base); }
            }
            return out;
        } elif $a == 7 {
            local out = sqt_new();
            local i = 1;
            until i > sqt_len[$b] {
                local pos = sqt_start[$b] + i - 1;
                local d1 = sqt_set_term_exp($b, i);
                rat_mul sqt_tn[pos], sqt_td[pos], $c, 1;
                if rok == false { sqt_ok = false; } else { local d2 = sqt_add_term(out, rn, rd); }
                i++;
            }
            return out;
        } elif $a == 8 { return sqt_new(); }
        else {
            local out = sqt_new();
            local d0 = sqt_add_term(out, $b, $c);
            return out;
        }
    } elif $op == 5 {
        if $a == 3 { sqt_cur_pos = sqt_start[$b] + $c - 1; return sqt_tn[sqt_cur_pos]; }
        elif $a == 4 { return sqt_td[sqt_cur_pos]; }
        elif $a == 5 { return sqt_te[(sqt_cur_pos - 1) * sqt_nv + $b]; }
        elif $a == 6 { sqt_zero_exp; return 1; }
        elif $a == 7 { sqt_exp[$b] = $c; return 1; }
        elif $a == 8 { return sqt_exp[$b]; }
        elif $a == 9 { return sqt_set_term_exp($b, $c); }
    } elif $op == 6 {
        if $a == 1 {
            local n0 = sqt_tn[sqt_cur_pos];
            local d0 = sqt_td[sqt_cur_pos];
            if n0 < 0 or d0 <= 0 { return 0; }
            local an = floor(sqrt(n0));
            local ad = floor(sqrt(d0));
            if an * an != n0 or ad * ad != d0 { return 0; }
            rat_norm an, ad;
            if rok == false { return 0; }
            sqt_qn = rn; sqt_qd = rd;
            return 1;
        } elif $a == 2 {
            local out = sqt_new();
            local d0 = sqt_add_term(out, sqt_qn, sqt_qd);
            return out;
        } elif $a == 3 {
            local lr = sqt_leading($b);
            local lq = sqt_leading($c);
            if lr == 0 or lq == 0 { return 0; }
            local pr = sqt_start[$b] + lr - 1;
            local pq = sqt_start[$c] + lq - 1;
            local v = 1;
            until v > sqt_nv {
                local er = sqt_te[(pr - 1) * sqt_nv + v];
                local eq = sqt_te[(pq - 1) * sqt_nv + v];
                if er < eq { return 0; }
                sqt_exp[v] = er - eq;
                v++;
            }
            rat_mul 2, 1, sqt_tn[pq], sqt_td[pq];
            if rok == false { sqt_ok = false; return 0; }
            local dcn = rn; local dcd = rd;
            rat_div sqt_tn[pr], sqt_td[pr], dcn, dcd;
            if rok == false { sqt_ok = false; return 0; }
            local out = sqt_new();
            local d0 = sqt_add_term(out, rn, rd);
            return out;
        }
    } elif $op == 7 {
        if $a == 1 {
            delete sqt_min;
            local v = 1;
            until v > sqt_nv { add 0 to sqt_min; v++; }
            return 1;
        } elif $a == 2 { sqt_min[$b] = $c; return 1; }
        elif $a == 3 { return sqt_min[$b]; }
        else { return sqt_add_term($b, sqt_tn[sqt_cur_pos], sqt_td[sqt_cur_pos]); }
    }
    return 0;
}

func sqt_sqrt_poly(root) {
    if $root != 0 and nd_kind[$root] == K.Add {
        local la = nd_a[$root];
        local lb = nd_b[$root];
        if nd_kind[la] != K.Add and nd_kind[lb] != K.Add {
            if nd_kind[la] == K.Num or nd_kind[lb] == K.Num {
                return 0;
            }
        }
    }
    local olderr = err;
    sqt_ok = true;
    local out = vm_alg_run(6, $root, 0, 0);
    err = olderr;
    return out;
}
