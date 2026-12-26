var sp_ns = "1";
var sp_ds = "1";
var sp_base = 0;

proc push_m id {
    msp++;
    if msp > length(mstk) {
        add $id to mstk;
    } else {
        mstk[msp] = $id;
    }
}

proc push_s id {
    ssp++;
    if ssp > length(sstk) {
        add $id to sstk;
    } else {
        sstk[ssp] = $id;
    }
}

proc push_a id {
    asp++;
    if asp > length(astk) {
        add $id to astk;
    } else {
        astk[asp] = $id;
    }
}

proc push_p id {
    psp++;
    if psp > length(pstk) {
        add $id to pstk;
    } else {
        pstk[psp] = $id;
    }
}

list fac_base;
list fac_exp;
list fac_node;
var fac_count = 0;

list mstk;
var msp = 0;

list sstk;
var ssp = 0;

list astk;
var asp = 0;

list pstk;
var psp = 0;

list add_base;
list add_ns;
list add_ds;
var add_count = 0;

list comb_base;
list comb_ns;
list comb_ds;
var comb_count = 0;

list sum_nodes;

var rs_n = "0";
var rs_d = "1";
var alg_br_n = 1;
var alg_br_d = 1;
var alg_br_ns = "1";
var alg_br_ds = "1";
var alg_br_big = false;

func is_safe_int_str(s) {
    local n = length($s);
    if n == 0 { return false; }
    if $s[1] == "-" { return n <= 16; }
    return n <= 15;
}

func bi_mod_small(s, dv) {
    if $dv <= 1 { return 0; }
    local i = 1;
    local n = length($s);
    if n > 0 and $s[1] == "-" { i = 2; }
    local rem = 0;
    until i > n {
        rem = (rem * 10 + ($s[i] + 0)) % $dv;
        i++;
    }
    return rem;
}

func bi_gcd_fast(a, b) {
    local aa = bi_norm($a);
    local bb = bi_norm($b);
    if length(aa) > 0 and aa[1] == "-" { aa = substr(aa, 2, length(aa)); }
    if length(bb) > 0 and bb[1] == "-" { bb = substr(bb, 2, length(bb)); }
    if aa == "0" { return bb; }
    if bb == "0" { return aa; }
    if aa == "1" or bb == "1" { return "1"; }
    if length(aa) <= 14 and length(bb) <= 14 {
        return "" & gcd_i(aa + 0, bb + 0);
    }
    if length(bb) <= 14 {
        local bv = bb + 0;
        return "" & gcd_i(bv, bi_mod_small(aa, bv));
    }
    if length(aa) <= 14 {
        local av = aa + 0;
        return "" & gcd_i(av, bi_mod_small(bb, av));
    }
    bi_gcd_str aa, bb;
    return bi_gcd_str;
}

proc rs_norm n, d {
    if length($n) > 0 and length($d) > 0 and length($n) <= 14 and length($d) <= 14 {
        local qn = $n + 0;
        local qd = $d + 0;
        if qd == 0 {
            set_err "除数为零";
            rs_n = "0";
            rs_d = "1";
        } else {
            if qd < 0 { qn = 0 - qn; qd = 0 - qd; }
            if qn == 0 {
                rs_n = "0";
                rs_d = "1";
            } elif qd == 1 {
                rs_n = "" & qn;
                rs_d = "1";
            } else {
                local qg = gcd_i(qn, qd);
                if qg > 1 { qn = qn / qg; qd = qd / qg; }
                rs_n = "" & qn;
                rs_d = "" & qd;
            }
        }
    } else {
        local nn = bi_norm($n);
        local dd = bi_norm($d);
        if ("[" & dd) == "[0" {
            set_err "除数为零";
            rs_n = "0";
            rs_d = "1";
        } else {
            if length(dd) > 0 and dd[1] == "-" {
                dd = substr(dd, 2, length(dd));
                bi_neg_str nn;
                nn = bi_neg_str;
            }
            if ("[" & nn) == "[0" {
                rs_n = "0";
                rs_d = "1";
            } elif ("[" & dd) == "[1" {
                rs_n = nn;
                rs_d = "1";
            } elif is_safe_int_str(nn) and is_safe_int_str(dd) {
                local nv = nn + 0;
                local dv = dd + 0;
                local g = gcd_i(nv, dv);
                if g > 1 {
                    nv = nv / g;
                    dv = dv / g;
                }
                rs_n = int_str(nv);
                rs_d = int_str(dv);
            } else {
                local g = bi_gcd_fast(nn, dd);
                if ("[" & g) != "[0" and ("[" & g) != "[1" {
                    nn = frac_div_str(nn, g);
                    dd = frac_div_str(dd, g);
                }
                rs_n = nn;
                rs_d = dd;
            }
        }
    }
}

proc rs_add an, ad, bn, bd {
    if ("[" & $ad) == "[0" or ("[" & $bd) == "[0" {
        set_err "除数为零";
        rs_n = "0";
        rs_d = "1";
    } elif ("[" & $an) == "[0" {
        rs_norm $bn, $bd;
    } elif ("[" & $bn) == "[0" {
        rs_norm $an, $ad;
    } elif is_safe_int_str($an) and is_safe_int_str($ad) and is_safe_int_str($bn) and is_safe_int_str($bd) {
        local prev_err = err;
        rat_add $an + 0, $ad + 0, $bn + 0, $bd + 0;
        if rok {
            rs_n = int_str(rn);
            rs_d = int_str(rd);
        } elif prev_err == "" and (err == "数值乘法溢出" or err == "数值加法溢出" or err == "数值超出安全整数范围") {
            err = "";
            local g = bi_gcd_fast($ad, $bd);
            local ad1 = $ad;
            local bd1 = $bd;
            if ("[" & g) != "[0" and ("[" & g) != "[1" {
                ad1 = frac_div_str($ad, g);
                bd1 = frac_div_str($bd, g);
            }
            bi_mul_str $an, bd1;
            local t1 = bi_mul_str;
            bi_mul_str $bn, ad1;
            local t2 = bi_mul_str;
            bi_add_str t1, t2;
            local num = bi_add_str;
            bi_mul_str $ad, bd1;
            local den = bi_mul_str;
            rs_norm num, den;
        } else {
            rs_n = "0";
            rs_d = "1";
        }
    } elif ("[" & $ad) == "[1" and ("[" & $bd) == "[1" {
        bi_add_str $an, $bn;
        rs_n = bi_add_str;
        rs_d = "1";
    } else {
        local g = bi_gcd_fast($ad, $bd);
        local ad1 = $ad;
        local bd1 = $bd;
        if ("[" & g) != "[0" and ("[" & g) != "[1" {
            ad1 = frac_div_str($ad, g);
            bd1 = frac_div_str($bd, g);
        }
        bi_mul_str $an, bd1;
        local t1 = bi_mul_str;
        bi_mul_str $bn, ad1;
        local t2 = bi_mul_str;
        bi_add_str t1, t2;
        local num = bi_add_str;
        bi_mul_str $ad, bd1;
        local den = bi_mul_str;
        rs_norm num, den;
    }
}

proc rs_mul an, ad, bn, bd {
    if ("[" & $ad) == "[0" or ("[" & $bd) == "[0" {
        set_err "除数为零";
        rs_n = "0";
        rs_d = "1";
    } elif ("[" & $an) == "[0" or ("[" & $bn) == "[0" {
        rs_n = "0";
        rs_d = "1";
    } elif is_safe_int_str($an) and is_safe_int_str($ad) and is_safe_int_str($bn) and is_safe_int_str($bd) {
        local prev_err = err;
        rat_mul $an + 0, $ad + 0, $bn + 0, $bd + 0;
        if rok {
            rs_n = int_str(rn);
            rs_d = int_str(rd);
        } elif prev_err == "" and (err == "数值乘法溢出" or err == "数值超出安全整数范围") {
            err = "";
            local g1 = bi_gcd_fast($an, $bd);
            local g2 = bi_gcd_fast($bn, $ad);
            local a1 = $an;
            local b2 = $bd;
            if ("[" & g1) != "[0" and ("[" & g1) != "[1" {
                a1 = frac_div_str(a1, g1);
                b2 = frac_div_str(b2, g1);
            }
            local b1 = $bn;
            local a2 = $ad;
            if ("[" & g2) != "[0" and ("[" & g2) != "[1" {
                b1 = frac_div_str(b1, g2);
                a2 = frac_div_str(a2, g2);
            }
            bi_mul_str a1, b1;
            local num = bi_mul_str;
            bi_mul_str a2, b2;
            local den = bi_mul_str;
            rs_norm num, den;
        } else {
            rs_n = "0";
            rs_d = "1";
        }
    } else {
        local g1 = bi_gcd_fast($an, $bd);
        local g2 = bi_gcd_fast($bn, $ad);
        local a1 = $an;
        local b2 = $bd;
        if ("[" & g1) != "[0" and ("[" & g1) != "[1" {
            a1 = frac_div_str(a1, g1);
            b2 = frac_div_str(b2, g1);
        }
        local b1 = $bn;
        local a2 = $ad;
        if ("[" & g2) != "[0" and ("[" & g2) != "[1" {
            b1 = frac_div_str(b1, g2);
            a2 = frac_div_str(a2, g2);
        }
        bi_mul_str a1, b1;
        local num = bi_mul_str;
        bi_mul_str a2, b2;
        local den = bi_mul_str;
        rs_norm num, den;
    }
}

proc alg_br_init {
    alg_br_n = 1;
    alg_br_d = 1;
    alg_br_ns = "1";
    alg_br_ds = "1";
    alg_br_big = false;
}

proc alg_br_promote {
    if alg_br_big == false {
        alg_br_ns = int_str(alg_br_n);
        alg_br_ds = int_str(alg_br_d);
        alg_br_big = true;
    }
}

proc alg_br_mul_num n, d {
    if alg_br_big == false {
        local prev_err = err;
        rat_mul alg_br_n, alg_br_d, $n, $d;
        if rok {
            alg_br_n = rn;
            alg_br_d = rd;
        } elif prev_err == "" and (err == "数值乘法溢出" or err == "数值超出安全整数范围") {
            err = "";
            alg_br_promote;
            rs_mul alg_br_ns, alg_br_ds, int_str($n), int_str($d);
            alg_br_ns = rs_n;
            alg_br_ds = rs_d;
        }
    } else {
        rs_mul alg_br_ns, alg_br_ds, int_str($n), int_str($d);
        alg_br_ns = rs_n;
        alg_br_ds = rs_d;
    }
}

proc alg_br_mul_str ns, ds {
    alg_br_promote;
    rs_mul alg_br_ns, alg_br_ds, $ns, $ds;
    alg_br_ns = rs_n;
    alg_br_ds = rs_d;
}

proc alg_br_mul_node id {
    if $id != 0 {
        local k = nd_kind[$id];
        if k == K.Num {
            alg_br_mul_num nd_num[$id], nd_den[$id];
        } elif k == K.Big {
            alg_br_mul_str nd_txt[$id], "1";
        } elif k == K.Pow and nd_num[$id] == -1 and nd_kind[nd_a[$id]] == K.Big {
            alg_br_mul_str "1", nd_txt[nd_a[$id]];
        } elif k == K.Mul {
            local fa = nd_a[$id];
            local fb = nd_b[$id];
            if nd_kind[fa] == K.Num { alg_br_mul_num nd_num[fa], nd_den[fa]; }
            elif nd_kind[fa] == K.Big { alg_br_mul_str nd_txt[fa], "1"; }
            if nd_kind[fb] == K.Pow and nd_num[fb] == -1 and nd_kind[nd_a[fb]] == K.Big {
                alg_br_mul_str "1", nd_txt[nd_a[fb]];
            } elif nd_kind[fb] == K.Num {
                alg_br_mul_num nd_num[fb], nd_den[fb];
            } elif nd_kind[fb] == K.Big {
                alg_br_mul_str nd_txt[fb], "1";
            }
        }
    }
}

proc num_pow_node n, d, e {
    if $e == 0 {
        if $n == 0 {
            mk_undef;
            num_pow_node = mk_undef;
        } else {
            mk_num 1, 1;
            num_pow_node = mk_num;
        }
    } elif $n == 0 {
        if $e < 0 {
            mk_undef;
            num_pow_node = mk_undef;
        } else {
            mk_num 0, 1;
            num_pow_node = mk_num;
        }
    } elif $e == 1 {
        mk_num $n, $d;
        num_pow_node = mk_num;
    } elif $n == 1 and $d == 1 {
        mk_num 1, 1;
        num_pow_node = mk_num;
    } elif $n == -1 and $d == 1 {
        if $e % 2 == 0 { mk_num 1, 1; } else { mk_num -1, 1; }
        num_pow_node = mk_num;
    } elif abs($e) > MAX_SYM_POW {
        set_err "指数过大";
        num_pow_node = 0;
    } else {
        local can_fast = abs($e) <= 64;
        if can_fast {
            local prev_err = err;
            rat_pow $n, $d, $e;
            if rok {
                mk_num rn, rd;
                num_pow_node = mk_num;
            } elif prev_err == "" and (err == "数值乘法溢出" or err == "数值超出安全整数范围") {
                err = "";
                can_fast = false;
            } else {
                num_pow_node = 0;
            }
        }
        if can_fast == false and err == "" {
            local k = abs($e);
            local bn = int_str($n);
            local bd = int_str($d);
            if $e < 0 {
                bn = int_str($d);
                bd = int_str($n);
            }
            local pn = "1";
            local pd = "1";
            if ("[" & bn) != "[1" {
                bi_pow_str bn, k;
                pn = bi_pow_str;
            }
            if err == "" and ("[" & bd) != "[1" {
                bi_pow_str bd, k;
                pd = bi_pow_str;
            }
            if err != "" {
                num_pow_node = 0;
            } else {
                frac_node pn, pd;
                num_pow_node = frac_node;
            }
        }
    }
}

proc add_factor base, exp {
    if $exp != 0 and $base != 0 {
        local found = 0;
        local i = 1;
        until i > fac_count {
            if nd_sig[$base] != "" and nd_sig[fac_base[i]] == nd_sig[$base] {
                found = i;
                i = fac_count + 1;
            } else {
                i++;
            }
        }
        if found > 0 {
            if abs($exp) > MAX_SYM_POW or abs(fac_exp[found]) > MAX_SYM_POW or ($exp > 0 and fac_exp[found] > MAX_SYM_POW - $exp) or ($exp < 0 and fac_exp[found] < -MAX_SYM_POW - $exp) {
                set_err "指数过大";
            } else {
                fac_exp[found] = fac_exp[found] + $exp;
            }
        } else {
            fac_count++;
            add $base to fac_base;
            add $exp to fac_exp;
        }
    }
}

proc pow_node base, e {
    if $base == 0 or err != "" {
        pow_node = 0;
    } elif $e == 0 {
        if is_zero($base) {
            mk_undef;
            pow_node = mk_undef;
        } else {
            mk_num 1, 1;
            pow_node = mk_num;
        }
    } elif $e == 1 {
        pow_node = $base;
    } elif nd_kind[$base] == K.I {
        # i has period 4: i^0=1, i^1=i, i^2=-1, i^3=-i.  Scratch's modulo
        # is non-negative for a positive divisor, so negative exponents work.
        local r = $e % 4;
        if r == 0 {
            mk_num 1, 1;
            pow_node = mk_num;
        } elif r == 1 {
            pow_node = new_node(K.I, 0, 0, 0, 1, "");
            if pow_node != 0 {
                nd_sig[pow_node] = "I";
                nd_deg[pow_node] = 0;
            }
        } elif r == 2 {
            mk_num -1, 1;
            pow_node = mk_num;
        } else {
            mk_num -1, 1;
            local neg = mk_num;
            local iv = new_node(K.I, 0, 0, 0, 1, "");
            if iv != 0 {
                nd_sig[iv] = "I";
                nd_deg[iv] = 0;
            }
            local id = new_node(K.Mul, neg, iv, 0, 1, "");
            if id != 0 {
                nd_sig[id] = "M[N-1/1;I]";
                nd_deg[id] = 0;
            }
            pow_node = id;
        }
    } elif (nd_kind[$base] == K.E or nd_kind[$base] == K.Pi or nd_kind[$base] == K.EulerGamma) and abs($e) <= MAX_SYM_POW {
        local id = new_node(K.Pow, $base, 0, $e, 1, "");
        if id != 0 {
            nd_sig[id] = "P(" & nd_sig[$base] & "," & int_str($e) & ")";
            nd_deg[id] = 0;
        }
        pow_node = id;
    } elif nd_kind[$base] == K.RootOf and abs($e) <= MAX_SYM_POW {
        pow_node = ro_pow_eval($base, $e);
    } elif nd_kind[$base] == K.Num {
        num_pow_node nd_num[$base], nd_den[$base], $e;
        pow_node = num_pow_node;
    } elif abs($e) > MAX_SYM_POW {
        set_err "指数过大";
        pow_node = 0;
    } elif nd_kind[$base] == K.Big {
        if $e >= 1 and $e <= MAX_SYM_POW {
            bi_pow_str nd_txt[$base], $e;
            if err == "" {
                mk_big bi_pow_str;
                pow_node = mk_big;
            } else {
                pow_node = 0;
            }
        } elif $e == 0 {
            mk_num 1, 1;
            pow_node = mk_num;
        } elif $e == -1 {
            local id = new_node(K.Pow, $base, 0, -1, 1, "");
            if id != 0 {
                nd_sig[id] = "P(" & nd_sig[$base] & ",-1)";
                nd_deg[id] = 0;
            }
            pow_node = id;
        } else {
            bi_pow_str nd_txt[$base], 0 - $e;
            if err == "" {
                mk_big bi_pow_str;
                local bd = mk_big;
                local id = new_node(K.Pow, bd, 0, -1, 1, "");
                if id != 0 {
                    nd_sig[id] = "P(" & nd_sig[bd] & ",-1)";
                    nd_deg[id] = 0;
                }
                pow_node = id;
            } else {
                pow_node = 0;
            }
        }
    } elif nd_kind[$base] == K.BigFloat {
        mk_bf_pow $base, $e;
        pow_node = mk_bf_pow;
    } elif nd_kind[$base] == K.Float {
        local fv = float_pow_value(nd_num[$base], $e);
        if err == "" {
            pow_node = new_float(fv);
        } else {
            pow_node = 0;
        }
    } else {
        local b = $base;
        local ee = $e;
        until nd_kind[b] != K.Pow {
            local ne = ee * nd_num[b];
            if abs(ne) > MAX_SYM_POW {
                set_err "指数过大";
                ee = 0;
                b = 0;
            } else {
                ee = ne;
                b = nd_a[b];
            }
        }
        if b == 0 {
            pow_node = 0;
        } elif ee == 0 {
            mk_num 1, 1;
            pow_node = mk_num;
        } elif ee == 1 {
            pow_node = b;
        } elif nd_kind[b] == K.Num {
            num_pow_node nd_num[b], nd_den[b], ee;
            pow_node = num_pow_node;
        } elif nd_kind[b] == K.Big {
            if ee >= 1 and ee <= MAX_SYM_POW {
                bi_pow_str nd_txt[b], ee;
                if err == "" { mk_big bi_pow_str; pow_node = mk_big; } else { pow_node = 0; }
            } elif ee == -1 {
                local id = new_node(K.Pow, b, 0, -1, 1, "");
                if id != 0 {
                    nd_sig[id] = "P(" & nd_sig[b] & ",-1)";
                    nd_deg[id] = 0;
                }
                pow_node = id;
            } else {
                bi_pow_str nd_txt[b], 0 - ee;
                if err == "" {
                    mk_big bi_pow_str;
                    local bd = mk_big;
                    local id = new_node(K.Pow, bd, 0, -1, 1, "");
                    if id != 0 {
                        nd_sig[id] = "P(" & nd_sig[bd] & ",-1)";
                        nd_deg[id] = 0;
                    }
                    pow_node = id;
                } else {
                    pow_node = 0;
                }
            }
        } elif nd_kind[b] == K.BigFloat {
            mk_bf_pow b, ee;
            pow_node = mk_bf_pow;
        } elif nd_kind[b] == K.Float {
            local fv = float_pow_value(nd_num[b], ee);
            if err == "" {
                pow_node = new_float(fv);
            } else {
                pow_node = 0;
            }
        } elif nd_kind[b] == K.RootOf {
            pow_node = ro_pow_eval(b, ee);
        } else {
            local id = new_node(K.Pow, b, 0, ee, 1, "");
            nd_sig[id] = "P(" & nd_sig[b] & "," & int_str(ee) & ")";
            if ee > 0 {
                nd_deg[id] = nd_deg[b] * ee;
            } else {
                nd_deg[id] = 0;
            }
            pow_node = id;
        }
    }
}

var sqrt_combining = false;
list cs_base;
list cs_exp;

proc combine_sqrt_factors {
    if sqrt_combining { } else {
        local found = 0;
        local rad_n = 1;
        local neg_rad_cnt = 0;
        delete cs_base;
        delete cs_exp;
        local i = 1;
        until i > fac_count {
            local b = fac_base[i];
            local e = fac_exp[i];
            if nd_kind[b] == K.Sqrt and e == 1 and nd_kind[nd_a[b]] == K.Num and nd_den[nd_a[b]] == 1 {
                local rv = nd_num[nd_a[b]];
                if rv == 0 {
                    rad_n = 0;
                    found = 1;
                    i++;
                } else {
                    local av = abs(rv);
                    if rad_n <= floor(MAX_SAFE / av) {
                        if rv < 0 { neg_rad_cnt++; }
                        rad_n *= av;
                        found = 1;
                        i++;
                    } else {
                        add b to cs_base;
                        add e to cs_exp;
                        i++;
                    }
                }
            } else {
                add b to cs_base;
                add e to cs_exp;
                i++;
            }
        }
        if found == 1 and err == "" {
            if rad_n == 0 {
                mk_num 0, 1;
                add mk_num to cs_base;
                add 1 to cs_exp;
            } else {
                local kn = 1;
                local rn = rad_n;
                local kk = floor(sqrt(rn));
                until kk < 2 or rn % (kk * kk) == 0 {
                    kk--;
                }
                if kk >= 2 {
                    kn = kk;
                    rn = rn / (kk * kk);
                }
                if kn != 1 {
                    mk_num kn, 1;
                    add mk_num to cs_base;
                    add 1 to cs_exp;
                }
                if rn != 1 {
                    mk_num rn, 1;
                    local rr = mk_num;
                    new_func_raw K.Sqrt, rr;
                    add new_func_raw to cs_base;
                    add 1 to cs_exp;
                }
                local ir = neg_rad_cnt % 4;
                if ir == 2 or ir == 3 {
                    mk_num -1, 1;
                    add mk_num to cs_base;
                    add 1 to cs_exp;
                }
                if ir == 1 or ir == 3 {
                    local ii = 1;
                    local i_idx = 0;
                    until ii > length(cs_base) or i_idx > 0 {
                        if nd_kind[cs_base[ii]] == K.I { i_idx = ii; }
                        ii++;
                    }
                    if i_idx > 0 {
                        cs_exp[i_idx] = cs_exp[i_idx] + 1;
                    } else {
                        local iv = new_node(K.I, 0, 0, 0, 1, "");
                        if iv != 0 {
                            nd_sig[iv] = "I";
                            nd_deg[iv] = 0;
                            add iv to cs_base;
                            add 1 to cs_exp;
                        }
                    }
                }
            }
            if length(cs_base) == 0 {
                mk_num 1, 1;
                add mk_num to cs_base;
                add 1 to cs_exp;
            }
            delete fac_base;
            delete fac_exp;
            fac_count = length(cs_base);
            i = 1;
            until i > fac_count {
                add cs_base[i] to fac_base;
                add cs_exp[i] to fac_exp;
                i++;
            }
        }
    }
}

proc build_product cn, cd {
    local out_n = $cn;
    local out_d = $cd;
    local out_ns = "1";
    local out_ds = "1";
    local out_big = false;
    if out_n == 0 {
        mk_num 0, 1;
        build_product = mk_num;
    } else {
        combine_sqrt_factors;
        local i = 2;
        until i > fac_count {
            local bb = fac_base[i];
            local ee = fac_exp[i];
            local j = i;
            until j <= 1 or nd_sig[fac_base[j - 1]] <= nd_sig[bb] {
                fac_base[j] = fac_base[j - 1];
                fac_exp[j] = fac_exp[j - 1];
                j--;
            }
            fac_base[j] = bb;
            fac_exp[j] = ee;
            i++;
        }
        delete fac_node;
        local deg = 0;
        local ro_red = false;
        local i = 1;
        until i > fac_count or err != "" {
            if fac_exp[i] == 0 {
                i++;
            } else {
                pow_node fac_base[i], fac_exp[i];
                local f = pow_node;
                if f == 0 or err != "" {
                    i = fac_count + 1;
                } elif nd_kind[f] == K.Num {
                    if out_big == false {
                        local prev_err = err;
                        rat_mul out_n, out_d, nd_num[f], nd_den[f];
                        if rok {
                            out_n = rn;
                            out_d = rd;
                        } elif prev_err == "" and (err == "数值乘法溢出" or err == "数值超出安全整数范围") {
                            err = "";
                            out_big = true;
                            out_ns = int_str(out_n);
                            out_ds = int_str(out_d);
                            rs_mul out_ns, out_ds, int_str(nd_num[f]), int_str(nd_den[f]);
                            out_ns = rs_n;
                            out_ds = rs_d;
                        } else {
                            i = fac_count + 1;
                        }
                    } else {
                        rs_mul out_ns, out_ds, int_str(nd_num[f]), int_str(nd_den[f]);
                        out_ns = rs_n;
                        out_ds = rs_d;
                    }
                    i++;
                } elif nd_kind[fac_base[i]] == K.RootOf and nd_kind[f] != K.Pow and nd_kind[f] != K.RootOf {
                    ro_red = true;
                    if nd_kind[f] == K.Mul and nd_kind[nd_a[f]] == K.Num {
                        local fcf = nd_a[f];
                        if out_big == false {
                            local prev_err2 = err;
                            rat_mul out_n, out_d, nd_num[fcf], nd_den[fcf];
                            if rok {
                                out_n = rn;
                                out_d = rd;
                            } elif prev_err2 == "" and (err == "数值乘法溢出" or err == "数值超出安全整数范围") {
                                err = "";
                                out_big = true;
                                out_ns = int_str(out_n);
                                out_ds = int_str(out_d);
                                rs_mul out_ns, out_ds, int_str(nd_num[fcf]), int_str(nd_den[fcf]);
                                out_ns = rs_n;
                                out_ds = rs_d;
                            }
                        } else {
                            rs_mul out_ns, out_ds, int_str(nd_num[fcf]), int_str(nd_den[fcf]);
                            out_ns = rs_n;
                            out_ds = rs_d;
                        }
                        f = nd_b[f];
                    }
                    add f to fac_node;
                    i++;
                } else {
                    add f to fac_node;
                    if fac_exp[i] > 0 {
                        deg += nd_deg[fac_base[i]] * fac_exp[i];
                    }
                    i++;
                }
            }
        }
        if err != "" or (out_big == false and out_n == 0) or (out_big and ("[" & out_ns) == "[0") {
            if err != "" { build_product = 0; }
            else { mk_num 0, 1; build_product = mk_num; }
        } elif ro_red and length(fac_node) == 1 and nd_kind[fac_node[1]] == K.Add {
            if out_big {
                build_product = ro_scale_sum(out_ns, out_ds, fac_node[1]);
            } elif out_n != 1 or out_d != 1 {
                build_product = ro_scale_sum(int_str(out_n), int_str(out_d), fac_node[1]);
            } else {
                build_product = fac_node[1];
            }
        } else {
            if ro_red and out_big == false and length(fac_node) > 1 {
                local rsi = 2;
                until rsi > length(fac_node) {
                    local rsf = fac_node[rsi];
                    local rsj = rsi;
                    until rsj <= 1 or nd_sig[fac_node[rsj - 1]] <= nd_sig[rsf] {
                        fac_node[rsj] = fac_node[rsj - 1];
                        rsj--;
                    }
                    fac_node[rsj] = rsf;
                    rsi++;
                }
            }
            local cur = 0;
            local coef_id = 0;
            local comps = 0;
            if out_big {
                rs_norm out_ns, out_ds;
                out_ns = rs_n;
                out_ds = rs_d;
                if is_safe_int_str(out_ns) and is_safe_int_str(out_ds) {
                    out_n = out_ns + 0;
                    out_d = out_ds + 0;
                    out_big = false;
                } else {
                    if is_safe_int_str(out_ds) {
                        local cn_v = 1;
                        local cd_v = out_ds + 0;
                        if out_ns[1] == "-" and (length(fac_node) > 0 or cd_v > 1) {
                            cn_v = -1;
                            mk_big substr(out_ns, 2, length(out_ns));
                        } else {
                            mk_big out_ns;
                        }
                        add mk_big to fac_node;
                        if cn_v != 1 or cd_v != 1 {
                            mk_num cn_v, cd_v;
                            coef_id = mk_num;
                        }
                    } else {
                        mk_big out_ds;
                        local bd = mk_big;
                        local pid = new_node(K.Pow, bd, 0, -1, 1, "");
                        if pid != 0 {
                            nd_sig[pid] = "P(" & nd_sig[bd] & ",-1)";
                            nd_deg[pid] = 0;
                            add pid to fac_node;
                        }
                        if is_safe_int_str(out_ns) {
                            if ("[" & out_ns) != "[1" {
                                mk_num out_ns + 0, 1;
                                coef_id = mk_num;
                            }
                        } else {
                            if out_ns[1] == "-" {
                                mk_num -1, 1;
                                coef_id = mk_num;
                                mk_big substr(out_ns, 2, length(out_ns));
                            } else {
                                mk_big out_ns;
                            }
                            add mk_big to fac_node;
                        }
                    }
                    local si = 2;
                    until si > length(fac_node) {
                        local sf = fac_node[si];
                        local sj = si;
                        until sj <= 1 or nd_sig[fac_node[sj - 1]] <= nd_sig[sf] {
                            fac_node[sj] = fac_node[sj - 1];
                            sj--;
                        }
                        fac_node[sj] = sf;
                        si++;
                    }
                    if coef_id != 0 {
                        cur = coef_id;
                        comps = 1;
                    }
                }
            }
            if out_big == false and (out_n != 1 or out_d != 1) {
                mk_num out_n, out_d;
                coef_id = mk_num;
                cur = coef_id;
                comps = 1;
            }
            local k = 1;
            until k > length(fac_node) {
                local f = fac_node[k];
                if cur == 0 {
                    cur = f;
                } else {
                    cur = new_node(K.Mul, cur, f, 0, 1, "");
                }
                comps++;
                k++;
            }
            if cur == 0 {
                mk_num 1, 1;
                build_product = mk_num;
            } elif comps == 1 {
                build_product = cur;
            } else {
                local s = "M[";
                if coef_id != 0 {
                    s &= nd_sig[coef_id];
                }
                local k = 1;
                until k > length(fac_node) {
                    if length(s) > 1 and s[length(s)] != "[" {
                        s &= ";";
                    }
                    s &= nd_sig[fac_node[k]];
                    k++;
                }
                s &= "]";
                nd_sig[cur] = s;
                nd_deg[cur] = deg;
                build_product = cur;
            }
        }
    }
}

var bf_m1 = 0;
var bf_e1 = 0;
var bf_m2 = 0;
var bf_e2 = 0;
var bf_es1 = "0";
var bf_es2 = "0";

func bf_numeric(x) {
    local k = nd_kind[$x];
    return k == K.BigFloat or k == K.Num or k == K.Float or k == K.Big;
}

func is_bf_pair(aa, bb) {
    if not arena_has_bf { return false; }
    if nd_kind[$aa] == K.BigFloat { return bf_numeric($bb); }
    if nd_kind[$bb] == K.BigFloat { return bf_numeric($aa); }
    return false;
}

func is_bigint_pair(aa, bb) {
    if not arena_has_big { return false; }
    local ka = nd_kind[$aa];
    local kb = nd_kind[$bb];
    if ka != K.Big and kb != K.Big { return false; }
    if ka != K.Big and not (ka == K.Num and nd_den[$aa] == 1) { return false; }
    if kb != K.Big and not (kb == K.Num and nd_den[$bb] == 1) { return false; }
    return true;
}

func bf_txt_exp_str(txt) {
    local slen = length($txt);
    local ep = 0;
    local i = 1;
    until i > slen {
        if $txt[i] == "e" or $txt[i] == "E" { ep = i; i = slen + 1; }
        else { i++; }
    }
    if ep == 0 or ep >= slen { return "0"; }
    local es = substr($txt, ep + 1, slen);
    local neg = false;
    if length(es) > 0 and (es[1] == "-" or es[1] == "+") {
        if es[1] == "-" { neg = true; }
        es = substr(es, 2, length(es));
    }
    local norm = bi_norm(es);
    if norm == "0" { return "0"; }
    if neg { return "-" & norm; }
    return norm;
}

proc bf_parts x, which {
    local k = nd_kind[$x];
    if k == K.BigFloat {
        local exs = bf_txt_exp_str(nd_txt[$x]);
        if $which == 1 { bf_m1 = nd_num[$x]; bf_e1 = nd_den[$x]; bf_es1 = exs; }
        else { bf_m2 = nd_num[$x]; bf_e2 = nd_den[$x]; bf_es2 = exs; }
    } elif k == K.Big {
        local t = nd_txt[$x];
        local neg = false;
        local p = 1;
        if length(t) > 0 and t[1] == "-" { neg = true; p = 2; }
        local ndg = length(t) - p + 1;
        local take = ndg;
        if take > 16 { take = 16; }
        local d = substr(t, p, p + take - 1);
        local mm = d + 0;
        if length(d) > 1 {
            mm = (substr(d, 1, 1) & "." & substr(d, 2, length(d))) + 0;
        }
        if neg { mm = -mm; }
        if $which == 1 { bf_m1 = mm; bf_e1 = ndg - 1; bf_es1 = int_str(ndg - 1); }
        else { bf_m2 = mm; bf_e2 = ndg - 1; bf_es2 = int_str(ndg - 1); }
    } else {
        local mm = 0;
        if k == K.Num { mm = nd_num[$x] / nd_den[$x]; }
        else { mm = nd_num[$x]; }
        if $which == 1 { bf_m1 = mm; bf_e1 = 0; bf_es1 = "0"; }
        else { bf_m2 = mm; bf_e2 = 0; bf_es2 = "0"; }
    }
}

proc mk_bf_mul a, b {
    if err != "" { mk_bf_mul = 0; }
    else { mk_bf_mul = vm_alg_run(71, 1, $a, $b); }
}

proc mk_bf_add a, b {
    if err != "" { mk_bf_add = 0; }
    else { mk_bf_add = vm_alg_run(71, 2, $a, $b); }
}

proc mk_bf_pow base, e {
    if err != "" { mk_bf_pow = 0; }
    else { mk_bf_pow = vm_alg_run(71, 3, $base, $e); }
}

proc mk_mul_inf inf_n, other {
    if is_zero($other) or (nd_kind[$other] == K.BigFloat and nd_num[$other] == 0) {
        mk_undef;
        mk_mul_inf = mk_undef;
    } elif nd_kind[$other] == K.Num or nd_kind[$other] == K.Float or nd_kind[$other] == K.BigFloat {
        if nd_num[$other] < 0 { mk_inf (0 - nd_num[$inf_n]); } else { mk_inf nd_num[$inf_n]; }
        mk_mul_inf = mk_inf;
    } elif nd_kind[$other] == K.Big {
        if length(nd_txt[$other]) > 0 and nd_txt[$other][1] == "-" { mk_inf (0 - nd_num[$inf_n]); } else { mk_inf nd_num[$inf_n]; }
        mk_mul_inf = mk_inf;
    } else {
        sign_of $other;
        local s = sign_of;
        local is_cx = sign_is_complex;
        if s == 4 and not is_cx and cx_is_const_real($other) {
            s = cx_real_sign($other);
        }
        if s == 1 {
            mk_inf nd_num[$inf_n];
            mk_mul_inf = mk_inf;
        } elif s == -1 {
            mk_inf (0 - nd_num[$inf_n]);
            mk_mul_inf = mk_inf;
        } elif s == 0 {
            mk_undef;
            mk_mul_inf = mk_undef;
        } else {
            local left = $inf_n;
            local right = $other;
            if nd_sig[$other] < nd_sig[$inf_n] { left = $other; right = $inf_n; }
            local id = new_node(K.Mul, left, right, 0, 1, "");
            if id != 0 {
                nd_sig[id] = "M(" & nd_sig[left] & "," & nd_sig[right] & ")";
                nd_deg[id] = nd_deg[left] + nd_deg[right];
            }
            mk_mul_inf = id;
        }
    }
}

proc mk_deferred_vec_mul a, b {
    local id = new_node(K.Mul, $a, $b, 0, 1, "");
    if id != 0 {
        nd_sig[id] = "M(" & nd_sig[$a] & "," & nd_sig[$b] & ")";
        nd_deg[id] = nd_deg[$a] + nd_deg[$b];
    }
    mk_deferred_vec_mul = id;
}

proc mk_mul a, b {
    local aa = num_coerce($a);
    local bb = num_coerce($b);
    if has_deferred_vec(aa) or has_deferred_vec(bb) {
        if (is_container(aa) or has_deferred_vec(aa)) and (is_container(bb) or has_deferred_vec(bb)) {
            local ma = aa;
            local mb = bb;
            if has_deferred_vec(ma) { ma = materialize_scaled_vec(ma); }
            if has_deferred_vec(mb) { mb = materialize_scaled_vec(mb); }
            if err != "" or ma == 0 or mb == 0 {
                mk_mul = 0;
            } elif is_container(ma) and is_container(mb) {
                cont_mul ma, mb;
                mk_mul = cont_mul;
            } else {
                mk_mul ma, mb;
            }
        } elif has_deferred_vec(aa) and is_scalar_node(bb) {
            if is_one(bb) {
                mk_mul = aa;
            } elif is_zero(bb) {
                local ma0 = materialize_scaled_vec(aa);
                if err == "" and is_container(ma0) { cont_scale bb, ma0; mk_mul = cont_scale; }
                else { mk_mul = 0; }
            } else {
                mk_deferred_vec_mul aa, bb;
                mk_mul = mk_deferred_vec_mul;
            }
        } elif has_deferred_vec(bb) and is_scalar_node(aa) {
            if is_one(aa) {
                mk_mul = bb;
            } elif is_zero(aa) {
                local mb0 = materialize_scaled_vec(bb);
                if err == "" and is_container(mb0) { cont_scale aa, mb0; mk_mul = cont_scale; }
                else { mk_mul = 0; }
            } else {
                mk_deferred_vec_mul aa, bb;
                mk_mul = mk_deferred_vec_mul;
            }
        } else {
            set_err "容器乘法不支持";
            mk_mul = 0;
        }
    } elif is_container(aa) or is_container(bb) {
        if is_container(aa) and is_container(bb) {
            cont_mul aa, bb;
            mk_mul = cont_mul;
        } elif is_container(aa) and is_scalar_node(bb) {
            if not force_vec_scale and nd_kind[aa] == K.Vec {
                pc_has_var bb;
                if pc_has_var {
                    mk_deferred_vec_mul aa, bb;
                    mk_mul = mk_deferred_vec_mul;
                } else {
                    cont_scale bb, aa;
                    mk_mul = cont_scale;
                }
            } else {
                cont_scale bb, aa;
                mk_mul = cont_scale;
            }
        } elif is_container(bb) and is_scalar_node(aa) {
            if not force_vec_scale and nd_kind[bb] == K.Vec {
                pc_has_var aa;
                if pc_has_var {
                    mk_deferred_vec_mul aa, bb;
                    mk_mul = mk_deferred_vec_mul;
                } else {
                    cont_scale aa, bb;
                    mk_mul = cont_scale;
                }
            } else {
                cont_scale aa, bb;
                mk_mul = cont_scale;
            }
        } else {
            set_err "容器乘法不支持";
            mk_mul = 0;
        }
    } elif nd_kind[aa] == K.UN or nd_kind[bb] == K.UN {
        mk_undef;
        mk_mul = mk_undef;
    } elif nd_kind[aa] == K.Inf or nd_kind[bb] == K.Inf {
        if nd_kind[aa] == K.Inf and nd_kind[bb] == K.Inf {
            mk_inf nd_num[aa] * nd_num[bb];
            mk_mul = mk_inf;
        } elif nd_kind[aa] == K.Inf {
            mk_mul_inf aa, bb;
            mk_mul = mk_mul_inf;
        } else {
            mk_mul_inf bb, aa;
            mk_mul = mk_mul_inf;
        }
    } elif aa == 0 or bb == 0 {
        mk_mul = 0;
    } elif err != "" {
        mk_mul = 0;
    } elif is_bf_pair(aa, bb) {
        mk_bf_mul aa, bb;
        mk_mul = mk_bf_mul;
    } elif is_zero(aa) or is_zero(bb) {
        mk_num 0, 1;
        mk_mul = mk_num;
    } elif is_bigint_pair(aa, bb) {
        local asv = "";
        local bsv = "";
        if is_big(aa) { asv = nd_txt[aa]; } else { asv = int_str(nd_num[aa]); }
        if is_big(bb) { bsv = nd_txt[bb]; } else { bsv = int_str(nd_num[bb]); }
        bi_mul_str asv, bsv;
        if ("[" & bi_mul_str) == "[0" {
            mk_num 0, 1;
            mk_mul = mk_num;
        } elif is_safe_int_str(bi_mul_str) {
            mk_num bi_mul_str + 0, 1;
            mk_mul = mk_num;
        } else {
            mk_big bi_mul_str;
            mk_mul = mk_big;
        }
    } elif is_one(aa) {
        mk_mul = bb;
    } elif is_one(bb) {
        mk_mul = aa;
    } elif is_num_like(aa) and is_num_like(bb) {
        if nd_kind[aa] == K.Float or nd_kind[bb] == K.Float {
            mk_mul = new_float(num_value(aa) * num_value(bb));
        } else {
            local promote = false;
            if nd_kind[aa] == K.Num and nd_kind[bb] == K.Num and nd_den[aa] == 1 and nd_den[bb] == 1 {
                local an = abs(nd_num[aa]);
                local bn = abs(nd_num[bb]);
                if an != 0 and bn != 0 and an > floor(MAX_SAFE / bn) {
                    promote = true;
                }
            }
            if promote {
                bi_mul_str int_str(nd_num[aa]), int_str(nd_num[bb]);
                if is_safe_int_str(bi_mul_str) {
                    mk_num bi_mul_str + 0, 1;
                    mk_mul = mk_num;
                } else {
                    mk_big bi_mul_str;
                    mk_mul = mk_big;
                }
            } else {
                local prev_err = err;
                rat_mul nd_num[aa], nd_den[aa], nd_num[bb], nd_den[bb];
                if rok == false {
                    if prev_err == "" and (err == "数值乘法溢出" or err == "数值超出安全整数范围") {
                        err = "";
                        bi_mul_str int_str(nd_num[aa]), int_str(nd_num[bb]);
                        local mn = bi_mul_str;
                        bi_mul_str int_str(nd_den[aa]), int_str(nd_den[bb]);
                        local md = bi_mul_str;
                        frac_node mn, md;
                        mk_mul = frac_node;
                    } else {
                        mk_mul = 0;
                    }
                } else {
                    mk_num rn, rd;
                    mk_mul = mk_num;
                }
            }
        }
    } else {
        delete fac_base;
        delete fac_exp;
        fac_count = 0;
        alg_br_init;
        delete mstk;
        msp = 0;
        push_m aa;
        push_m bb;
        until msp == 0 or err != "" {
            local x = mstk[msp];
            msp--;
            local k = nd_kind[x];
            if k == K.Mul {
                push_m nd_b[x];
                push_m nd_a[x];
            } elif k == K.Num {
                alg_br_mul_num nd_num[x], nd_den[x];
            } elif k == K.Big {
                alg_br_mul_str nd_txt[x], "1";
            } elif k == K.Pow {
                local bb = nd_a[x];
                local ee = nd_num[x];
                if nd_kind[bb] == K.Num {
                    num_pow_node nd_num[bb], nd_den[bb], ee;
                    if err == "" { alg_br_mul_node num_pow_node; }
                } elif nd_kind[bb] == K.BigFloat {
                    mk_bf_pow bb, ee;
                    if err == "" { add_factor mk_bf_pow, 1; }
                } elif nd_kind[bb] == K.Big {
                    if ee >= 1 and ee <= MAX_SYM_POW {
                        bi_pow_str nd_txt[bb], ee;
                        if err == "" { alg_br_mul_str bi_pow_str, "1"; }
                    } elif ee < 0 and abs(ee) <= MAX_SYM_POW {
                        bi_pow_str nd_txt[bb], 0 - ee;
                        if err == "" { alg_br_mul_str "1", bi_pow_str; }
                    } else {
                        add_factor bb, ee;
                    }
                } else {
                    add_factor bb, ee;
                }
            } else {
                add_factor x, 1;
            }
        }
        if err != "" {
            mk_mul = 0;
        } elif alg_br_big {
            rs_norm alg_br_ns, alg_br_ds;
            if err != "" {
                mk_mul = 0;
            } elif ("[" & rs_n) == "[0" {
                mk_num 0, 1;
                mk_mul = mk_num;
            } elif is_safe_int_str(rs_n) and is_safe_int_str(rs_d) {
                build_product rs_n + 0, rs_d + 0;
                mk_mul = build_product;
            } else {
                local pcn = 1;
                local pcd = 1;
                if is_safe_int_str(rs_d) {
                    pcd = rs_d + 0;
                    if rs_n[1] == "-" and (fac_count > 0 or pcd > 1) {
                        pcn = -1;
                        mk_big substr(rs_n, 2, length(rs_n));
                    } else {
                        mk_big rs_n;
                    }
                    add_factor mk_big, 1;
                } else {
                    mk_big rs_d;
                    add_factor mk_big, -1;
                    if is_safe_int_str(rs_n) {
                        pcn = rs_n + 0;
                    } elif rs_n[1] == "-" {
                        pcn = -1;
                        mk_big substr(rs_n, 2, length(rs_n));
                        add_factor mk_big, 1;
                    } else {
                        mk_big rs_n;
                        add_factor mk_big, 1;
                    }
                }
                build_product pcn, pcd;
                mk_mul = build_product;
            }
        } else {
            build_product alg_br_n, alg_br_d;
            mk_mul = build_product;
        }
    }
}

proc mk_neg x {
    local xx = num_coerce($x);
    if is_container(xx) {
        cont_neg xx;
        mk_neg = cont_neg;
    } elif is_big(xx) {
        bi_neg_str nd_txt[xx];
        if ("[" & bi_neg_str) == "[0" {
            mk_num 0, 1;
            mk_neg = mk_num;
        } elif is_safe_int_str(bi_neg_str) {
            mk_num bi_neg_str + 0, 1;
            mk_neg = mk_num;
        } else {
            mk_big bi_neg_str;
            mk_neg = mk_big;
        }
    } elif nd_kind[xx] == K.Inf {
        mk_inf -nd_num[xx];
        mk_neg = mk_inf;
    } elif nd_kind[xx] == K.UN {
        mk_undef;
        mk_neg = mk_undef;
    } elif xx == 0 {
        mk_neg = 0;
    } elif nd_kind[xx] == K.Num {
        mk_num -nd_num[xx], nd_den[xx];
        mk_neg = mk_num;
    } elif nd_kind[xx] == K.Float {
        mk_neg = new_float(-nd_num[xx]);
    } else {
        mk_num -1, 1;
        local m = mk_num;
        mk_mul m, xx;
        mk_neg = mk_mul;
    }
}

var surd_big = false;
list surd_stk;

proc surd_power base, e {
    surd_power = 0;
    surd_big = false;
    if $base == 0 or err != "" or abs($e) < 2 or abs($e) > MAX_SURD_POW { return 0; }
    local sk = nd_kind[$base];
    if sk != K.Add and sk != K.Mul { return 0; }
    surd_power = vm_alg_run(69, $base, $e, 0);
    if surd_power != 0 { surd_big = true; }
}

proc mk_pow base, e {
    if $base == 0 or err != "" {
        mk_pow = 0;
    } else {
        local pb = num_coerce($base);
        surd_power pb, $e;
        if surd_power != 0 {
            mk_pow = surd_power;
        } else {
            mk_pow_raw pb, $e;
            mk_pow = mk_pow_raw;
        }
    }
}

proc mk_pow_raw base, e {
    if $base == 0 or err != "" {
        mk_pow_raw = 0;
    } elif is_matrix($base) {
        mk_pow_raw = vm_alg_run(68, 13, $base, $e);
    } elif is_container($base) {
        ctb_begin nd_kind[$base];
        until ctb_idx[ctb_depth] > nd_den[$base] or err != "" {
            mk_pow ct_elems[nd_num[$base] + ctb_idx[ctb_depth] - 1], $e;
            if err == "" and mk_pow != 0 { ctb_add mk_pow; }
            ctb_idx[ctb_depth]++;
        }
        ctb_end;
        if err != "" { mk_pow_raw = 0; } else { mk_pow_raw = ctb_out; }
    } elif nd_kind[$base] == K.Inf {
        if $e > 0 {
            if nd_num[$base] < 0 and ($e % 2) == 0 {
                mk_inf 1;
                mk_pow_raw = mk_inf;
            } else {
                mk_pow_raw = $base;
            }
        } elif $e == 0 { mk_undef; mk_pow_raw = mk_undef; }
        else { mk_num 0, 1; mk_pow_raw = mk_num; }
    } elif nd_kind[$base] == K.UN {
        mk_undef;
        mk_pow_raw = mk_undef;
    } elif $e == 0 {
        if is_zero($base) {
            mk_undef;
            mk_pow_raw = mk_undef;
        } else {
            mk_num 1, 1;
            mk_pow_raw = mk_num;
        }
    } elif $e == 1 {
        mk_pow_raw = $base;
    } elif nd_kind[$base] == K.Num {
        num_pow_node nd_num[$base], nd_den[$base], $e;
        mk_pow_raw = num_pow_node;
    } elif nd_kind[$base] == K.Exp {
        mk_num $e, 1;
        local en = mk_num;
        mk_mul nd_a[$base], en;
        mk_func K.Exp, mk_mul;
        mk_pow_raw = mk_func;
    } elif nd_kind[$base] == K.PowE {
        local inn = nd_a[$base];
        mk_num $e, 1;
        local en = mk_num;
        mk_mul nd_b[$base], en;
        local ne = mk_mul;
        mk_pow_expr inn, ne;
        mk_pow_raw = mk_pow_expr;
    } elif nd_kind[$base] == K.Sqrt {
        local u = nd_a[$base];
        if $e % 2 == 0 {
            mk_pow u, $e / 2;
            mk_pow_raw = mk_pow;
        } elif $e > 1 {
            mk_pow u, ($e - 1) / 2;
            local p = mk_pow;
            mk_mul p, $base;
            mk_pow_raw = mk_mul;
        } else {
            # sqrt(u)^1 or sqrt(u)^-odd: keep the radical and its exponent.
            pow_node $base, $e;
            mk_pow_raw = pow_node;
        }
    } elif (nd_kind[$base] == K.E or nd_kind[$base] == K.Pi or nd_kind[$base] == K.EulerGamma) and abs($e) <= MAX_SYM_POW {
        local id = new_node(K.Pow, $base, 0, $e, 1, "");
        if id != 0 {
            nd_sig[id] = "P(" & nd_sig[$base] & "," & int_str($e) & ")";
            nd_deg[id] = 0;
        }
        mk_pow_raw = id;
    } elif nd_kind[$base] == K.RootOf and abs($e) <= MAX_SYM_POW {
        mk_pow_raw = ro_pow_eval($base, $e);
    } elif abs($e) > MAX_SYM_POW {
        set_err "指数过大";
        mk_pow_raw = 0;
    } elif nd_kind[$base] == K.BigFloat {
        mk_bf_pow $base, $e;
        mk_pow_raw = mk_bf_pow;
    } elif nd_kind[$base] == K.Float {
        local fv = float_pow_value(nd_num[$base], $e);
        if err == "" {
            mk_pow_raw = new_float(fv);
        } else {
            mk_pow_raw = 0;
        }
    } else {
        local b = $base;
        local ee = $e;
        until nd_kind[b] != K.Pow {
            local ne = ee * nd_num[b];
            if abs(ne) > MAX_SYM_POW {
                set_err "指数过大";
                ee = 0;
                b = 0;
            } else {
                ee = ne;
                b = nd_a[b];
            }
        }
        if b == 0 {
            mk_pow_raw = 0;
        } elif ee == 0 {
            mk_num 1, 1;
            mk_pow_raw = mk_num;
        } elif ee == 1 {
            mk_pow_raw = b;
        } elif nd_kind[b] == K.Num {
            num_pow_node nd_num[b], nd_den[b], ee;
            mk_pow_raw = num_pow_node;
        } elif nd_kind[b] == K.BigFloat {
            mk_bf_pow b, ee;
            mk_pow_raw = mk_bf_pow;
        } elif nd_kind[b] == K.Float {
            local fv = float_pow_value(nd_num[b], ee);
            if err == "" {
                mk_pow_raw = new_float(fv);
            } else {
                mk_pow_raw = 0;
            }
        } elif nd_kind[b] == K.RootOf {
            mk_pow_raw = ro_pow_eval(b, ee);
        } elif nd_kind[b] == K.Mul {
            delete fac_base;
            delete fac_exp;
            fac_count = 0;
            alg_br_init;
            delete pstk;
            psp = 0;
            push_p b;
            until psp == 0 or err != "" {
                local x = pstk[psp];
                psp--;
                local k = nd_kind[x];
                if k == K.Mul {
                    push_p nd_b[x];
                    push_p nd_a[x];
                } elif k == K.Num {
                    num_pow_node nd_num[x], nd_den[x], ee;
                    if err == "" { alg_br_mul_node num_pow_node; }
                } elif k == K.BigFloat {
                    mk_bf_pow x, ee;
                    if err == "" { add_factor mk_bf_pow, 1; }
                } elif k == K.Big {
                    if ee >= 1 and ee <= MAX_SYM_POW {
                        bi_pow_str nd_txt[x], ee;
                        if err == "" { alg_br_mul_str bi_pow_str, "1"; }
                    } elif ee < 0 and abs(ee) <= MAX_SYM_POW {
                        bi_pow_str nd_txt[x], 0 - ee;
                        if err == "" { alg_br_mul_str "1", bi_pow_str; }
                    } else {
                        add_factor x, ee;
                    }
                } elif k == K.Pow {
                    local bb = nd_a[x];
                    local e0 = nd_num[x];
                    local ne = e0 * ee;
                    if abs(ne) > MAX_SYM_POW {
                        set_err "指数过大";
                        psp = 0;
                    } elif nd_kind[bb] == K.Num {
                        num_pow_node nd_num[bb], nd_den[bb], ne;
                        if err == "" { alg_br_mul_node num_pow_node; }
                    } elif nd_kind[bb] == K.BigFloat {
                        mk_bf_pow bb, ne;
                        if err == "" { add_factor mk_bf_pow, 1; }
                    } elif nd_kind[bb] == K.Big {
                        if ne >= 1 and ne <= MAX_SYM_POW {
                            bi_pow_str nd_txt[bb], ne;
                            if err == "" { alg_br_mul_str bi_pow_str, "1"; }
                        } elif ne < 0 and abs(ne) <= MAX_SYM_POW {
                            bi_pow_str nd_txt[bb], 0 - ne;
                            if err == "" { alg_br_mul_str "1", bi_pow_str; }
                        } else {
                            add_factor bb, ne;
                        }
                    } else {
                        add_factor bb, ne;
                    }
                } else {
                    add_factor x, ee;
                }
            }
            if err != "" {
                mk_pow_raw = 0;
            } elif alg_br_big {
                rs_norm alg_br_ns, alg_br_ds;
                if err != "" {
                    mk_pow_raw = 0;
                } elif ("[" & rs_n) == "[0" {
                    mk_num 0, 1;
                    mk_pow_raw = mk_num;
                } elif is_safe_int_str(rs_n) and is_safe_int_str(rs_d) {
                    build_product rs_n + 0, rs_d + 0;
                    mk_pow_raw = build_product;
                } else {
                    local pcn = 1;
                    local pcd = 1;
                    if is_safe_int_str(rs_d) {
                        pcd = rs_d + 0;
                        if rs_n[1] == "-" and (fac_count > 0 or pcd > 1) {
                            pcn = -1;
                            mk_big substr(rs_n, 2, length(rs_n));
                        } else {
                            mk_big rs_n;
                        }
                        add_factor mk_big, 1;
                    } else {
                        mk_big rs_d;
                        add_factor mk_big, -1;
                        if is_safe_int_str(rs_n) {
                            pcn = rs_n + 0;
                        } elif rs_n[1] == "-" {
                            pcn = -1;
                            mk_big substr(rs_n, 2, length(rs_n));
                            add_factor mk_big, 1;
                        } else {
                            mk_big rs_n;
                            add_factor mk_big, 1;
                        }
                    }
                    build_product pcn, pcd;
                    mk_pow_raw = build_product;
                }
            } else {
                build_product alg_br_n, alg_br_d;
                mk_pow_raw = build_product;
            }
        } else {
            pow_node b, ee;
            mk_pow_raw = pow_node;
        }
    }
}

proc split_term x {
    if $x == 0 {
        sp_ns = "0";
        sp_ds = "1";
        sp_base = 0;
    } elif nd_kind[$x] == K.Num {
        sp_ns = "" & nd_num[$x];
        sp_ds = "" & nd_den[$x];
        sp_base = 0;
    } elif nd_kind[$x] == K.Big {
        sp_ns = bi_norm(nd_txt[$x]);
        sp_ds = "1";
        sp_base = 0;
    } elif nd_kind[$x] == K.Pow and nd_den[$x] == 1 and nd_num[$x] < 0 and nd_kind[nd_a[$x]] == K.Big {
        local btxt = bi_norm(nd_txt[nd_a[$x]]);
        if nd_num[$x] == -1 {
            rs_norm "1", btxt;
        } else {
            bi_pow_str btxt, 0 - nd_num[$x];
            rs_norm "1", bi_pow_str;
        }
        sp_ns = rs_n;
        sp_ds = rs_d;
        sp_base = 0;
    } elif nd_kind[$x] == K.Mul {
        local ns = "1";
        local ds = "1";
        local base = 0;
        delete sstk;
        ssp = 0;
        push_s $x;
        until ssp == 0 or err != "" {
            local y = sstk[ssp];
            ssp--;
            if nd_kind[y] == K.Mul {
                push_s nd_b[y];
                push_s nd_a[y];
            } elif nd_kind[y] == K.Num {
                if ("[" & ns) == "[1" and ("[" & ds) == "[1" {
                    ns = "" & nd_num[y];
                    ds = "" & nd_den[y];
                } else {
                    rs_mul ns, ds, ("" & nd_num[y]), ("" & nd_den[y]);
                    ns = rs_n;
                    ds = rs_d;
                }
            } elif nd_kind[y] == K.Big {
                rs_mul ns, ds, bi_norm(nd_txt[y]), "1";
                ns = rs_n;
                ds = rs_d;
            } elif nd_kind[y] == K.Pow and nd_den[y] == 1 and nd_num[y] < 0 and (nd_kind[nd_a[y]] == K.Big or (nd_kind[nd_a[y]] == K.Num and nd_den[nd_a[y]] == 1)) {
                local btxt = "";
                if nd_kind[nd_a[y]] == K.Big { btxt = bi_norm(nd_txt[nd_a[y]]); }
                else { btxt = "" & nd_num[nd_a[y]]; }
                if nd_num[y] == -1 {
                    rs_mul ns, ds, "1", btxt;
                } else {
                    bi_pow_str btxt, 0 - nd_num[y];
                    rs_mul ns, ds, "1", bi_pow_str;
                }
                ns = rs_n;
                ds = rs_d;
            } else {
                if base == 0 {
                    base = y;
                } else {
                    mk_mul base, y;
                    base = mk_mul;
                }
            }
        }
        sp_ns = ns;
        sp_ds = ds;
        if ("[" & ns) == "[0" { sp_base = 0; } else { sp_base = base; }
    } else {
        sp_ns = "1";
        sp_ds = "1";
        sp_base = $x;
    }
}

proc comb_add_const cn, cd {
    local k = 1;
    local found = 0;
    until k > comb_count {
        if comb_base[k] == 0 {
            found = k;
            k = comb_count + 1;
        } else {
            k++;
        }
    }
    if found > 0 {
        rs_add comb_ns[found], comb_ds[found], $cn, $cd;
        comb_ns[found] = rs_n;
        comb_ds[found] = rs_d;
    } else {
        comb_count++;
        add 0 to comb_base;
        add $cn to comb_ns;
        add $cd to comb_ds;
    }
}

proc try_pythagorean {
    local i = 1;
    until i > comb_count or err != "" {
        if ("[" & comb_ns[i]) != "[0" and comb_base[i] != 0 {
            local bp = comb_base[i];
            if nd_kind[bp] == K.Pow and nd_num[bp] == 2 and nd_kind[nd_a[bp]] == K.Sin {
                local u = nd_a[nd_a[bp]];
                local j = 1;
                local matched = 0;
                until j > comb_count or matched > 0 {
                    if j != i and ("[" & comb_ns[j]) != "[0" and comb_base[j] != 0 {
                        local cp = comb_base[j];
                        if nd_kind[cp] == K.Pow and nd_num[cp] == 2 and nd_kind[nd_a[cp]] == K.Cos {
                            local v = nd_a[nd_a[cp]];
                            if nd_sig[u] == nd_sig[v] and ("[" & comb_ns[i]) == ("[" & comb_ns[j]) and ("[" & comb_ds[i]) == ("[" & comb_ds[j]) {
                                local cn = comb_ns[i];
                                local cd = comb_ds[i];
                                comb_ns[i] = "0";
                                comb_ns[j] = "0";
                                comb_add_const cn, cd;
                                matched = 1;
                            }
                        }
                    }
                    j++;
                }
            } elif nd_kind[bp] == K.Pow and nd_num[bp] == 2 and nd_kind[nd_a[bp]] == K.Unknown and ("#" & nd_txt[nd_a[bp]]) == "#cosh" {
                local u = nd_a[nd_a[bp]];
                local j = 1;
                local matched = 0;
                until j > comb_count or matched > 0 {
                    if j != i and ("[" & comb_ns[j]) != "[0" and comb_base[j] != 0 {
                        local cp = comb_base[j];
                        if nd_kind[cp] == K.Pow and nd_num[cp] == 2 and nd_kind[nd_a[cp]] == K.Unknown and ("#" & nd_txt[nd_a[cp]]) == "#sinh" {
                            local v = nd_a[nd_a[cp]];
                            bi_neg_str comb_ns[j];
                            if nd_sig[u] == nd_sig[v] and ("[" & comb_ns[i]) == ("[" & bi_neg_str) and ("[" & comb_ds[i]) == ("[" & comb_ds[j]) {
                                local cn = comb_ns[i];
                                local cd = comb_ds[i];
                                comb_ns[i] = "0";
                                comb_ns[j] = "0";
                                comb_add_const cn, cd;
                                matched = 1;
                            }
                        }
                    }
                    j++;
                }
            } elif nd_kind[bp] == K.Pow and nd_num[bp] == 2 and nd_kind[nd_a[bp]] == K.Unknown and ("#" & nd_txt[nd_a[bp]]) == "#tanh" {
                local u = nd_a[nd_a[bp]];
                local j = 1;
                local matched = 0;
                until j > comb_count or matched > 0 {
                    if j != i and ("[" & comb_ns[j]) != "[0" and comb_base[j] != 0 {
                        local cp = comb_base[j];
                        if nd_kind[cp] == K.Pow and nd_num[cp] == -2 and nd_kind[nd_a[cp]] == K.Unknown and ("#" & nd_txt[nd_a[cp]]) == "#cosh" {
                            local v = nd_a[nd_a[cp]];
                            if nd_sig[u] == nd_sig[v] and ("[" & comb_ns[i]) == ("[" & comb_ns[j]) and ("[" & comb_ds[i]) == ("[" & comb_ds[j]) {
                                local cn = comb_ns[i];
                                local cd = comb_ds[i];
                                comb_ns[i] = "0";
                                comb_ns[j] = "0";
                                comb_add_const cn, cd;
                                matched = 1;
                            }
                        }
                    }
                    j++;
                }
            }
        }
        i++;
    }
}

list th_stk;

# Does this term contain the imaginary unit as a top-level factor?  Complex
# terms are kept after the real part when both have degree zero, which makes
# the canonical output read a + b*i instead of b*i + a.
func term_has_i_factor(id) {
    if not arena_has_i or $id == 0 { return false; }
    if nd_kind[$id] == K.I { return true; }
    if nd_kind[$id] != K.Mul { return false; }
    delete th_stk;
    local sp = 1;
    add $id to th_stk;
    until sp == 0 {
        local x = th_stk[sp];
        sp--;
        if nd_kind[x] == K.I { return true; }
        if nd_kind[x] == K.Mul {
            sp++;
            if sp > length(th_stk) { add nd_b[x] to th_stk; } else { th_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(th_stk) { add nd_a[x] to th_stk; } else { th_stk[sp] = nd_a[x]; }
        }
    }
    return false;
}

# Effective sort degree: the imaginary part should never jump in front of a
# real constant just because its coefficient contains x or y.
func term_sort_deg(id) {
    if term_has_i_factor($id) { return 0; }
    return nd_deg[$id];
}

func term_rootof_exp(id) {
    if $id == 0 { return 0; }
    local k = nd_kind[$id];
    if k == K.RootOf { return 1; }
    if k == K.Pow and nd_kind[nd_a[$id]] == K.RootOf and nd_num[$id] > 0 { return nd_num[$id]; }
    if k == K.Mul {
        local r = nd_b[$id];
        if nd_kind[r] == K.RootOf { return 1; }
        if nd_kind[r] == K.Pow and nd_kind[nd_a[r]] == K.RootOf and nd_num[r] > 0 { return nd_num[r]; }
    }
    return 0;
}

func term_order_rank(id) {
    if $id == 0 {
        return 3;
    }
    local k = nd_kind[$id];
    if k == K.I {
        return 4;
    }
    if k == K.Mul and term_has_i_factor($id) {
        return 4;
    }
    local rexp = term_rootof_exp($id);
    if rexp > 0 {
        return 0 - rexp;
    }
    if k == K.Num or k == K.Float or k == K.Big or k == K.BigFloat {
        return 3;
    } elif k == K.PowE {
        return 2;
    } elif k == K.Mul {
        return 1;
    } elif k == K.Var or k == K.Pi or k == K.E or k == K.EulerGamma {
        return 0;
    } elif k == K.Pow {
        local b = nd_a[$id];
        if nd_kind[b] == K.Var or nd_kind[b] == K.Pi or nd_kind[b] == K.E or nd_kind[b] == K.EulerGamma {
            return 0;
        }
        return 2;
    }
    return 2;
}

func ro_pow_eval(base, e) {
    if $e == 0 {
        mk_num 1, 1;
        return mk_num;
    }
    if $e == 1 {
        return $base;
    }
    local rdeg = nd_den[nd_a[$base]] - 1;
    if $e > 1 and $e < rdeg {
        local id = new_node(K.Pow, $base, 0, $e, 1, "");
        if id != 0 {
            nd_sig[id] = "P(" & nd_sig[$base] & "," & int_str($e) & ")";
            nd_deg[id] = 0;
        }
        return id;
    }
    return vm_alg_run(60, $base, $e, 0);
}

func ro_make_alpha_term(ns, ds, alpha_node, j) {
    if $j == 0 {
        frac_node $ns, $ds;
        return frac_node;
    }
    local pnode = $alpha_node;
    if $j >= 2 {
        pnode = new_node(K.Pow, $alpha_node, 0, $j, 1, "");
        if pnode != 0 {
            nd_sig[pnode] = "P(" & nd_sig[$alpha_node] & "," & int_str($j) & ")";
            nd_deg[pnode] = 0;
        }
    }
    if pnode == 0 { return 0; }
    if ("#" & $ns) == "#1" and ("#" & $ds) == "#1" {
        return pnode;
    }
    if is_safe_int_str($ns) and is_safe_int_str($ds) {
        mk_num ($ns + 0), ($ds + 0);
        local cid = mk_num;
        if cid == 0 { return 0; }
        local mid = new_node(K.Mul, cid, pnode, 0, 1, "");
        if mid != 0 {
            nd_sig[mid] = "M[" & nd_sig[cid] & ";" & nd_sig[pnode] & "]";
            nd_deg[mid] = 0;
        }
        return mid;
    }
    frac_node $ns, $ds;
    local cf = frac_node;
    if cf == 0 { return 0; }
    local mid2 = new_node(K.Mul, cf, pnode, 0, 1, "");
    if mid2 != 0 {
        if nd_kind[cf] == K.Mul {
            nd_sig[mid2] = substr(nd_sig[cf], 1, length(nd_sig[cf]) - 1) & ";" & nd_sig[pnode] & "]";
        } else {
            nd_sig[mid2] = "M[" & nd_sig[cf] & ";" & nd_sig[pnode] & "]";
        }
        nd_deg[mid2] = 0;
    }
    return mid2;
}

list ro_sc_raw;
list ro_sc_out;

func ro_scale_sum(ns, ds, sum_id) {
    delete ro_sc_raw;
    delete ro_sc_out;
    local cur = $sum_id;
    until nd_kind[cur] != K.Add {
        add nd_b[cur] to ro_sc_raw;
        cur = nd_a[cur];
    }
    add cur to ro_sc_raw;
    local idx = length(ro_sc_raw);
    until idx < 1 or err != "" {
        local t = ro_sc_raw[idx];
        local j = term_rootof_exp(t);
        local tn = "1";
        local td = "1";
        local alp = 0;
        if j == 0 {
            cmp_rat_extract t;
            tn = cmp_rn;
            td = cmp_rd;
        } elif nd_kind[t] == K.RootOf {
            alp = t;
        } elif nd_kind[t] == K.Pow {
            alp = nd_a[t];
        } else {
            local rb = nd_b[t];
            if nd_kind[rb] == K.RootOf { alp = rb; } else { alp = nd_a[rb]; }
            cmp_rat_extract nd_a[t];
            tn = cmp_rn;
            td = cmp_rd;
        }
        rs_mul $ns, $ds, tn, td;
        if ("#" & rs_n) != "#0" {
            local nt = ro_make_alpha_term(rs_n, rs_d, alp, j);
            if nt != 0 { add nt to ro_sc_out; }
        }
        idx--;
    }
    if err != "" { return 0; }
    if length(ro_sc_out) == 0 {
        mk_num 0, 1;
        return mk_num;
    }
    if length(ro_sc_out) == 1 {
        return ro_sc_out[1];
    }
    local acc = ro_sc_out[1];
    local sig = "A[" & nd_sig[acc];
    local k = 2;
    until k > length(ro_sc_out) {
        acc = new_node(K.Add, acc, ro_sc_out[k], 0, 1, "");
        sig &= ";" & nd_sig[ro_sc_out[k]];
        k++;
    }
    sig &= "]";
    if acc != 0 {
        nd_sig[acc] = sig;
        nd_deg[acc] = 0;
    }
    return acc;
}

func is_scalar_node(id) {
    return $id != 0 and not is_container($id) and nd_kind[$id] != K.Cmp and nd_kind[$id] != K.Nil;
}

func vec_is_rect_matrix(id) {
    if $id == 0 or nd_kind[$id] != K.Vec or nd_den[$id] == 0 { return false; }
    local first = ct_elems[nd_num[$id]];
    if nd_kind[first] != K.Vec or nd_den[first] == 0 { return false; }
    local cols = nd_den[first];
    local i = 1;
    until i > nd_den[$id] {
        local e = ct_elems[nd_num[$id] + i - 1];
        if nd_kind[e] != K.Vec or nd_den[e] != cols { return false; }
        i++;
    }
    return true;
}

func vec_has_nested_vec(id) {
    if $id == 0 or nd_kind[$id] != K.Vec { return false; }
    local i = 1;
    until i > nd_den[$id] {
        local e = ct_elems[nd_num[$id] + i - 1];
        if nd_kind[e] == K.Vec { return true; }
        i++;
    }
    return false;
}

var force_vec_scale = false;
list msv_stk;
list msv_facs;

func has_deferred_vec(id) {
    if $id == 0 or nd_kind[$id] != K.Mul { return false; }
    delete msv_stk;
    add $id to msv_stk;
    local sp = 1;
    until sp == 0 {
        local x = msv_stk[sp];
        sp--;
        if nd_kind[x] == K.Vec { return true; }
        if nd_kind[x] == K.Mul {
            sp++;
            if sp > length(msv_stk) { add nd_b[x] to msv_stk; } else { msv_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(msv_stk) { add nd_a[x] to msv_stk; } else { msv_stk[sp] = nd_a[x]; }
        }
    }
    return false;
}

func materialize_scaled_vec(id) {
    if not has_deferred_vec($id) { return $id; }
    delete msv_stk;
    delete msv_facs;
    add $id to msv_stk;
    local sp = 1;
    until sp == 0 {
        local x = msv_stk[sp];
        sp--;
        if nd_kind[x] == K.Mul {
            sp++;
            if sp > length(msv_stk) { add nd_b[x] to msv_stk; } else { msv_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(msv_stk) { add nd_a[x] to msv_stk; } else { msv_stk[sp] = nd_a[x]; }
        } else {
            add x to msv_facs;
        }
    }
    mk_num 1, 1;
    local sc = mk_num;
    local vc = 0;
    local i = 1;
    until i > length(msv_facs) or err != "" {
        local f = msv_facs[i];
        if nd_kind[f] == K.Vec {
            if vc == 0 {
                vc = f;
            } elif is_container(vc) {
                cont_mul vc, f;
                vc = cont_mul;
            } else {
                mk_mul sc, vc;
                sc = mk_mul;
                vc = f;
            }
        } else {
            mk_mul sc, f;
            sc = mk_mul;
        }
        i++;
    }
    if err != "" or vc == 0 { return 0; }
    if is_container(vc) {
        if is_one(sc) { return vc; }
        local prev_f = force_vec_scale;
        force_vec_scale = true;
        cont_scale sc, vc;
        force_vec_scale = prev_f;
        return cont_scale;
    }
    mk_mul sc, vc;
    return mk_mul;
}

proc cont_neg x {
    if err != "" { cont_neg = 0; } else { cont_neg = vm_alg_run(68, 1, $x, 0); }
}

proc cont_add a, b {
    if err != "" { cont_add = 0; } else { cont_add = vm_alg_run(68, 2, $a, $b); }
}

proc cont_scale c, x {
    if err != "" { cont_scale = 0; } else { cont_scale = vm_alg_run(68, 3, $c, $x); }
}

proc cont_cross a, b {
    if err != "" { cont_cross = 0; } else { cont_cross = vm_alg_run(68, 5, $a, $b); }
}

proc cont_transpose c {
    if err != "" { cont_transpose = 0; } else { cont_transpose = vm_alg_run(68, 6, $c, 0); }
}

# Coefficient arithmetic with cross-cancellation.  Plain mk_mul/mk_add
# multiply the two denominators (or take the product of denominators as a
# common one) before reducing, and that overflows MAX_SAFE once the series
# order grows; reducing first keeps the numbers small.
func ps_cmul(a, b) {
    if is_zero($a) or is_zero($b) { mk_num 0, 1; return mk_num; }
    if nd_kind[$a] != K.Num or nd_kind[$b] != K.Num {
        mk_mul $a, $b;
        return mk_mul;
    }
    local an = nd_num[$a];
    local ad = nd_den[$a];
    local bn = nd_num[$b];
    local bd = nd_den[$b];
    local g1 = gcd_i(an, bd);
    if g1 < 1 { g1 = 1; }
    local g2 = gcd_i(bn, ad);
    if g2 < 1 { g2 = 1; }
    local x1 = an / g1;
    local x2 = bn / g2;
    local y1 = ad / g2;
    local y2 = bd / g1;
    safe_mul x1, x2;
    local n = sa;
    local okn = sok;
    safe_mul y1, y2;
    local d = sa;
    local okd = sok;
    if okn == false or okd == false {
        err = "";
        mk_mul $a, $b;
        return mk_mul;
    }
    rat_norm n, d;
    if rok == false {
        err = "";
        mk_mul $a, $b;
        return mk_mul;
    }
    mk_num rn, rd;
    return mk_num;
}

func ps_cadd(a, b) {
    if is_zero($a) { return $b; }
    if is_zero($b) { return $a; }
    if nd_kind[$a] != K.Num or nd_kind[$b] != K.Num {
        mk_add $a, $b;
        return mk_add;
    }
    local an = nd_num[$a];
    local ad = nd_den[$a];
    local bn = nd_num[$b];
    local bd = nd_den[$b];
    local g = gcd_i(ad, bd);
    if g < 1 { g = 1; }
    local xa = bd / g;
    local xb = ad / g;
    safe_mul an, xa;
    local n1 = sa;
    local ok1 = sok;
    safe_mul bn, xb;
    local n2 = sa;
    local ok2 = sok;
    safe_mul ad, xa;
    local d = sa;
    local okd = sok;
    if ok1 == false or ok2 == false or okd == false {
        err = "";
        mk_add $a, $b;
        return mk_add;
    }
    local n = n1 + n2;
    if abs(n) > MAX_SAFE {
        err = "";
        mk_add $a, $b;
        return mk_add;
    }
    rat_norm n, d;
    if rok == false {
        err = "";
        mk_add $a, $b;
        return mk_add;
    }
    mk_num rn, rd;
    return mk_num;
}

proc cont_det c {
    if err != "" { cont_det = 0; } else { cont_det = vm_alg_run(68, 7, $c, 0); }
}

proc cont_cat a, b {
    if err != "" { cont_cat = 0; } else { cont_cat = vm_alg_run(68, 8, $a, $b); }
}

proc cont_dot a, b {
    if err != "" { cont_dot = 0; } else { cont_dot = vm_alg_run(68, 9, $a, $b); }
}

proc cont_mul a, b {
    if err != "" { cont_mul = 0; } else { cont_mul = vm_alg_run(68, 12, $a, $b); }
}


# ------------------------------------------------- big rational arithmetic
# Rationals with more than 15 digits per part live as Big integers (or as
# Big * Pow(Big,-1)).  mk_add_raw combines terms structurally and cannot see
# those, so a plain big-rational fast path runs first.

list fp_stk;
var fp_n = "1";
var fp_d = "1";
var fp_big = 0;

proc frac_scale n, d {
    bi_mul_str fp_n, $n;
    fp_n = bi_mul_str;
    bi_mul_str fp_d, $d;
    fp_d = bi_mul_str;
    if length(fp_n) > 15 or length(fp_d) > 15 { fp_big = 1; }
}

func frac_parts(id) {
    fp_n = "1";
    fp_d = "1";
    fp_big = 0;
    delete fp_stk;
    local sp = 1;
    add $id to fp_stk;
    local ok = 1;
    until sp == 0 or ok == 0 {
        local x = fp_stk[sp];
        sp--;
        local k = nd_kind[x];
        if k == K.Num {
            frac_scale nd_num[x], nd_den[x];
        } elif k == K.Big {
            frac_scale nd_txt[x], "1";
            fp_big = 1;
        } elif k == K.Mul {
            sp++;
            if sp > length(fp_stk) { add nd_b[x] to fp_stk; } else { fp_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(fp_stk) { add nd_a[x] to fp_stk; } else { fp_stk[sp] = nd_a[x]; }
        } elif k == K.Pow and nd_num[x] == -1 and nd_den[x] == 1 {
            local b = nd_a[x];
            if nd_kind[b] == K.Num and nd_den[b] == 1 {
                frac_scale "1", nd_num[b];
            } elif nd_kind[b] == K.Big {
                frac_scale "1", nd_txt[b];
                fp_big = 1;
            } else {
                ok = 0;
            }
        } else {
            ok = 0;
        }
    }
    if ok == 0 or fp_d == "0" { return 0; }
    return 1;
}

func frac_div_str(a, b) {
    local na = 1;
    local x = bi_norm($a);
    if length(x) > 0 and x[1] == "-" { na = 0 - 1; x = substr(x, 2, length(x)); }
    local nb = 1;
    local y = bi_norm($b);
    if length(y) > 0 and y[1] == "-" { nb = 0 - 1; y = substr(y, 2, length(y)); }
    if y == "0" { set_err "除数为零"; return ""; }
    local q = "0";
    if x == "0" {
        return "0";
    } elif y == "1" {
        q = x;
    } elif length(x) <= 15 and length(y) <= 15 {
        q = "" & floor((x + 0) / (y + 0));
    } elif length(y) <= 14 {
        local dv = y + 0;
        local rem = 0;
        q = "";
        local i = 1;
        local nx = length(x);
        until i > nx {
            local cur = rem * 10 + (x[i] + 0);
            local dgt = floor(cur / dv);
            rem = cur - dgt * dv;
            if length(q) > 0 or dgt > 0 { q = q & dgt; }
            i++;
        }
        if length(q) == 0 { q = "0"; }
    } else {
        bi_div_str x, y;
        q = bi_div_str;
    }
    if na * nb < 0 and q != "0" { return "-" & q; }
    return q;
}

proc frac_node n, d {
    if ("[" & $n) == "[1" and ("[" & $d) == "[1" {
        mk_num 1, 1;
        frac_node = mk_num;
    } elif length($n) > 0 and length($d) > 0 and length($n) <= 14 and length($d) <= 14 {
        mk_num ($n + 0), ($d + 0);
        frac_node = mk_num;
    } else {
        local nn = bi_norm($n);
        local dd = bi_norm($d);
        if ("[" & dd) == "[0" {
            set_err "除数为零";
            frac_node = 0;
        } else {
            if dd[1] == "-" {
                dd = substr(dd, 2, length(dd));
                bi_neg_str nn;
                nn = bi_neg_str;
            }
            if ("[" & dd) != "[1" and ("[" & nn) != "[0" {
                local g = bi_gcd_fast(nn, dd);
                if ("[" & g) != "[0" and ("[" & g) != "[1" {
                    nn = frac_div_str(nn, g);
                    dd = frac_div_str(dd, g);
                }
            }
            if ("[" & nn) == "[0" {
                mk_num 0, 1;
                frac_node = mk_num;
            } elif ("[" & dd) == "[1" {
                if is_safe_int_str(nn) {
                    mk_num nn + 0, 1;
                    frac_node = mk_num;
                } else {
                    mk_big nn;
                    frac_node = mk_big;
                }
            } elif is_safe_int_str(nn) and is_safe_int_str(dd) {
                mk_num nn + 0, dd + 0;
                frac_node = mk_num;
            } elif is_safe_int_str(dd) {
                local sgn_v = 1;
                local abs_nn = nn;
                if nn[1] == "-" {
                    sgn_v = -1;
                    abs_nn = substr(nn, 2, length(nn));
                }
                mk_num sgn_v, dd + 0;
                local cn_id = mk_num;
                mk_big abs_nn;
                local bn_id = mk_big;
                local mid = new_node(K.Mul, cn_id, bn_id, 0, 1, "");
                if mid != 0 {
                    nd_sig[mid] = "M[" & nd_sig[cn_id] & ";" & nd_sig[bn_id] & "]";
                    nd_deg[mid] = 0;
                }
                frac_node = mid;
            } else {
                mk_big dd;
                local bd = mk_big;
                local pid = new_node(K.Pow, bd, 0, -1, 1, "");
                if pid != 0 {
                    nd_sig[pid] = "P(" & nd_sig[bd] & ",-1)";
                    nd_deg[pid] = 0;
                }
                if ("[" & nn) == "[1" {
                    frac_node = pid;
                } elif is_safe_int_str(nn) {
                    mk_num nn + 0, 1;
                    local sn = mk_num;
                    local mid = new_node(K.Mul, sn, pid, 0, 1, "");
                    if mid != 0 {
                        nd_sig[mid] = "M[" & nd_sig[sn] & ";" & nd_sig[pid] & "]";
                        nd_deg[mid] = 0;
                    }
                    frac_node = mid;
                } elif nn[1] == "-" {
                    mk_num -1, 1;
                    local m1_id = mk_num;
                    mk_big substr(nn, 2, length(nn));
                    local bn = mk_big;
                    local mid1 = new_node(K.Mul, m1_id, bn, 0, 1, "");
                    local mid2 = new_node(K.Mul, mid1, pid, 0, 1, "");
                    if mid2 != 0 {
                        nd_sig[mid2] = "M[" & nd_sig[m1_id] & ";" & nd_sig[bn] & ";" & nd_sig[pid] & "]";
                        nd_deg[mid2] = 0;
                    }
                    frac_node = mid2;
                } else {
                    mk_big nn;
                    local bn = mk_big;
                    local mid = new_node(K.Mul, bn, pid, 0, 1, "");
                    if mid != 0 {
                        nd_sig[mid] = "M[" & nd_sig[bn] & ";" & nd_sig[pid] & "]";
                        nd_deg[mid] = 0;
                    }
                    frac_node = mid;
                }
            }
        }
    }
}

proc frac_add_nodes an, ad, bn, bd {
    bi_mul_str $an, $bd;
    local x1 = bi_mul_str;
    bi_mul_str $bn, $ad;
    local x2 = bi_mul_str;
    bi_add_str x1, x2;
    local num = bi_add_str;
    bi_mul_str $ad, $bd;
    local den = bi_mul_str;
    frac_node num, den;
    frac_add_nodes = frac_node;
}

proc mk_add a, b {
    local aa = num_coerce($a);
    local bb = num_coerce($b);
    # Big rationals only appear as products/reciprocals, so the fast path is
    # attempted only for those shapes; plain numbers and symbolic terms keep
    # the original, cheaper path.
    local ka = nd_kind[aa];
    local kb = nd_kind[bb];
    local go = false;
    if ka == K.Mul or ka == K.Pow or ka == K.Big { go = true; }
    if kb == K.Mul or kb == K.Pow or kb == K.Big { go = true; }
    local done = false;
    if arena_has_big and go {
        local fa = frac_parts(aa);
        local an = fp_n;
        local ad = fp_d;
        local abig = fp_big;
        local fb = 0;
        if fa == 1 { fb = frac_parts(bb); }
        if fa == 1 and fb == 1 and (abig == 1 or fp_big == 1) {
            frac_add_nodes an, ad, fp_n, fp_d;
            mk_add = frac_add_nodes;
            done = true;
        }
    }
    if done == false {
        mk_add_raw aa, bb;
        mk_add = mk_add_raw;
    }
}

proc mk_add_raw a, b {
    local aa = num_coerce($a);
    local bb = num_coerce($b);
    if is_container(aa) or is_container(bb) {
        local ca = aa;
        local cb = bb;
        if has_deferred_vec(ca) { ca = materialize_scaled_vec(ca); }
        if has_deferred_vec(cb) { cb = materialize_scaled_vec(cb); }
        if err != "" {
            mk_add_raw = 0;
        } elif is_container(ca) and is_container(cb) {
            cont_add ca, cb;
            mk_add_raw = cont_add;
        } else {
            set_err "容器与标量不能相加";
            mk_add_raw = 0;
        }
    } elif is_bigint_pair(aa, bb) {
        local asv = "";
        local bsv = "";
        if is_big(aa) { asv = nd_txt[aa]; } else { asv = int_str(nd_num[aa]); }
        if is_big(bb) { bsv = nd_txt[bb]; } else { bsv = int_str(nd_num[bb]); }
        bi_add_str asv, bsv;
        if ("[" & bi_add_str) == "[0" {
            mk_num 0, 1;
            mk_add_raw = mk_num;
        } elif is_safe_int_str(bi_add_str) {
            mk_num bi_add_str + 0, 1;
            mk_add_raw = mk_num;
        } else {
            mk_big bi_add_str;
            mk_add_raw = mk_big;
        }
    } elif is_bf_pair(aa, bb) {
        mk_bf_add aa, bb;
        mk_add_raw = mk_bf_add;
    } elif nd_kind[aa] == K.UN or nd_kind[bb] == K.UN {
        mk_undef;
        mk_add_raw = mk_undef;
    } elif nd_kind[aa] == K.Inf or nd_kind[bb] == K.Inf {
        if nd_kind[aa] == K.Inf and nd_kind[bb] == K.Inf {
            if nd_num[aa] == nd_num[bb] { mk_add_raw = aa; } else { mk_undef; mk_add_raw = mk_undef; }
        } else {
            local inf_n = aa;
            local other = bb;
            if nd_kind[bb] == K.Inf { inf_n = bb; other = aa; }
            if nd_kind[other] == K.Tan {
                tg_special K.Tan, nd_a[other];
                if tg_special != 0 and nd_kind[tg_special] == K.UN {
                    mk_undef;
                    mk_add_raw = mk_undef;
                    return 0;
                }
            }
            local keep = false;
            if cx_has_i(other) or arena_may_be_complex(other) {
                keep = true;
            } else {
                sign_of other;
                if sign_is_complex { keep = true; }
            }
            if keep {
                local left = inf_n;
                local right = other;
                if nd_sig[other] < nd_sig[inf_n] { left = other; right = inf_n; }
                local id = new_node(K.Add, left, right, 0, 1, "");
                if id != 0 {
                    nd_sig[id] = "A(" & nd_sig[left] & "," & nd_sig[right] & ")";
                    if nd_deg[left] > nd_deg[right] { nd_deg[id] = nd_deg[left]; } else { nd_deg[id] = nd_deg[right]; }
                }
                mk_add_raw = id;
            } else {
                mk_add_raw = inf_n;
            }
        }
    } elif aa == 0 or bb == 0 {
        mk_add_raw = 0;
    } elif err != "" {
        mk_add_raw = 0;
    } elif is_zero(aa) {
        mk_add_raw = bb;
    } elif is_zero(bb) {
        mk_add_raw = aa;
    } elif is_num_like(aa) and is_num_like(bb) {
        if nd_kind[aa] == K.Float or nd_kind[bb] == K.Float {
            mk_add_raw = new_float(num_value(aa) + num_value(bb));
        } else {
            local promote = false;
            if nd_kind[aa] == K.Num and nd_kind[bb] == K.Num and nd_den[aa] == 1 and nd_den[bb] == 1 {
                local an = abs(nd_num[aa]);
                local bn = abs(nd_num[bb]);
                local same_sign = (nd_num[aa] >= 0 and nd_num[bb] >= 0) or (nd_num[aa] <= 0 and nd_num[bb] <= 0);
                if same_sign and an > MAX_SAFE - bn {
                    promote = true;
                }
            }
            if promote {
                bi_add_str int_str(nd_num[aa]), int_str(nd_num[bb]);
                if ("[" & bi_add_str) == "[0" {
                    mk_num 0, 1;
                    mk_add_raw = mk_num;
                } elif is_safe_int_str(bi_add_str) {
                    mk_num bi_add_str + 0, 1;
                    mk_add_raw = mk_num;
                } else {
                    mk_big bi_add_str;
                    mk_add_raw = mk_big;
                }
            } else {
                local prev_err = err;
                rat_add nd_num[aa], nd_den[aa], nd_num[bb], nd_den[bb];
                if rok == false {
                    if prev_err == "" and (err == "数值乘法溢出" or err == "数值加法溢出" or err == "数值超出安全整数范围") {
                        err = "";
                        frac_add_nodes int_str(nd_num[aa]), int_str(nd_den[aa]), int_str(nd_num[bb]), int_str(nd_den[bb]);
                        mk_add_raw = frac_add_nodes;
                    } else {
                        mk_add_raw = 0;
                    }
                } else {
                    mk_num rn, rd;
                    mk_add_raw = mk_num;
                }
            }
        }
    } else {
        delete add_base;
        delete add_ns;
        delete add_ds;
        add_count = 0;
        delete astk;
        asp = 0;
        push_a aa;
        push_a bb;
        until asp == 0 {
            local x = astk[asp];
            asp--;
            if nd_kind[x] == K.Add {
                push_a nd_b[x];
                push_a nd_a[x];
            } else {
                split_term x;
                if err != "" {
                    asp = 0;
                } else {
                    add_count++;
                    add sp_base to add_base;
                    add sp_ns to add_ns;
                    add sp_ds to add_ds;
                }
            }
        }
        if err == "" {
            delete comb_base;
            delete comb_ns;
            delete comb_ds;
            comb_count = 0;
            local i = 1;
            until i > add_count or err != "" {
                local found = 0;
                local j = 1;
                until j > comb_count {
                    if comb_base[j] == 0 and add_base[i] == 0 {
                        found = j;
                        j = comb_count + 1;
                    } elif comb_base[j] != 0 and add_base[i] != 0 and nd_sig[comb_base[j]] == nd_sig[add_base[i]] {
                        found = j;
                        j = comb_count + 1;
                    } else {
                        j++;
                    }
                }
                if found > 0 {
                    rs_add comb_ns[found], comb_ds[found], add_ns[i], add_ds[i];
                    comb_ns[found] = rs_n;
                    comb_ds[found] = rs_d;
                } else {
                    comb_count++;
                    add add_base[i] to comb_base;
                    add add_ns[i] to comb_ns;
                    add add_ds[i] to comb_ds;
                }
                i++;
            }
            if err == "" {
                try_pythagorean;
                delete sum_nodes;
                local i = 1;
                until i > comb_count or err != "" {
                    if ("[" & comb_ns[i]) != "[0" {
                        if comb_base[i] != 0 and ("[" & comb_ns[i]) == "[1" and ("[" & comb_ds[i]) == "[1" {
                            add comb_base[i] to sum_nodes;
                        } else {
                            local node = 0;
                            frac_node comb_ns[i], comb_ds[i];
                            local c = frac_node;
                            if err == "" and c != 0 {
                                if comb_base[i] == 0 {
                                    node = c;
                                } elif is_one(c) {
                                    node = comb_base[i];
                                } else {
                                    mk_mul c, comb_base[i];
                                    node = mk_mul;
                                }
                                if err == "" and node != 0 {
                                    add node to sum_nodes;
                                }
                            }
                        }
                    }
                    i++;
                }
                if err != "" {
                    mk_add_raw = 0;
                } elif length(sum_nodes) == 0 {
                    mk_num 0, 1;
                    mk_add_raw = mk_num;
                } elif length(sum_nodes) == 1 {
                    mk_add_raw = sum_nodes[1];
                } else {
                    local i = 2;
                    until i > length(sum_nodes) {
                        local x = sum_nodes[i];
                        local j = i;
                        local placing = true;
                        until j <= 1 or placing == false {
                            local prev = sum_nodes[j - 1];
                            local keep = false;
                            local dp = term_sort_deg(prev);
                            local dx = term_sort_deg(x);
                            if dp > dx {
                                keep = true;
                            } elif dp == dx {
                                local rp = term_order_rank(prev);
                                local rx = term_order_rank(x);
                                if rp < rx {
                                    keep = true;
                                } elif rp == rx and nd_sig[prev] <= nd_sig[x] {
                                    keep = true;
                                }
                            }
                            if keep {
                                placing = false;
                            } else {
                                sum_nodes[j] = prev;
                                j--;
                            }
                        }
                        sum_nodes[j] = x;
                        i++;
                    }
                    local cur = sum_nodes[1];
                    local i = 2;
                    until i > length(sum_nodes) {
                        cur = new_node(K.Add, cur, sum_nodes[i], 0, 1, "");
                        i++;
                    }
                    local s = "A[";
                    local i = 1;
                    until i > length(sum_nodes) {
                        if i > 1 {
                            s &= ";";
                        }
                        s &= nd_sig[sum_nodes[i]];
                        i++;
                    }
                    s &= "]";
                    nd_sig[cur] = s;
                    local d = nd_deg[sum_nodes[1]];
                    local i = 2;
                    until i > length(sum_nodes) {
                        if nd_deg[sum_nodes[i]] > d {
                            d = nd_deg[sum_nodes[i]];
                        }
                        i++;
                    }
                    nd_deg[cur] = d;
                    mk_add_raw = cur;
                }
            } else {
                mk_add_raw = 0;
            }
        } else {
            mk_add_raw = 0;
        }
    }
}

# ------------------------------------------------- n x n determinant (Bareiss)
# Fraction-free elimination on exact AST nodes.  Each division by the previous
# pivot is exact, and the coefficient helpers above keep rational numerators
# and denominators small (plain mk_mul would overflow at 5x5).

# Strong zero predicate for elimination pivots and matrix determinants.
# Does not touch pv_name / poly arena when checking real constants via cx_real_sign.
func is_zero_strong(e) {
    if $e == 0 { return false; }
    if is_zero($e) { return true; }
    local esav = err;
    err = "";
    local s = $e;
    expand_expr s;
    if err == "" and expand_expr != 0 { s = expand_expr; } else { err = ""; }
    if rs_active == 0 {
        rules_simplify s;
        if err == "" and rules_simplify != 0 { s = rules_simplify; } else { err = ""; }
    }
    if is_zero(s) {
        err = esav;
        return true;
    }
    if rs_active == 0 {
        local hs = specfunc_try_hyp_exp_simp(s);
        if hs != 0 and is_zero(hs) {
            err = esav;
            return true;
        }
    }
    if as_cnt > 0 and rs_active == 0 {
        sign_of s;
        if err == "" and not sign_is_complex and sign_of == 0 {
            err = esav;
            return true;
        }
        err = "";
        local asz = vm_alg_run(74, 1, s, 0);
        err = "";
        if asz == 1 {
            err = esav;
            return true;
        }
    }
    if cx_is_const_real(s) {
        local sg = cx_real_sign(s);
        if sg == 0 {
            err = esav;
            return true;
        }
        if sg == 1 or sg == -1 {
            err = esav;
            return false;
        }
        if arena_has_float(s) {
            err = "";
            env_clear;
            eval_expr s;
            if err == "" and is_finite_num(eval_expr) and abs(eval_expr) <= 1e-12 {
                err = esav;
                return true;
            }
            err = "";
        }
    }
    err = esav;
    return false;
}

func det_nxn(mat) {
    return vm_alg_run(67, $mat, 0, 0);
}

# ------------------------------------------ big-integer determinant (numeric)
# Rational entries are handled with arbitrary-precision integer strings:
# each row is scaled to integers, Bareiss elimination stays integral, and the
# result is det_scaled / prod(row lcm).  This removes the MAX_SAFE limit that
# the AST path has (6x6 Hilbert works here).

list dn_num;

func det_num_all(mat, n) {
    local i = 1;
    until i > $n {
        local row = ct_elems[nd_num[$mat] + i - 1];
        local j = 1;
        until j > $n {
            local e = ct_elems[nd_num[row] + j - 1];
            local k = nd_kind[e];
            if k != K.Num and k != K.Big { return 0; }
            j++;
        }
        i++;
    }
    return 1;
}

func det_big(mat, n) {
    delete dn_num;
    return vm_alg_run(57, $mat, $n, 0);
}
