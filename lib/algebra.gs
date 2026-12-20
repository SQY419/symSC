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
list cd_stk_a;
list cd_stk_b;

func is_safe_int_str(s) {
    local n = length($s);
    if n == 0 { return false; }
    if $s[1] == "-" { return n <= 16; }
    return n <= 15;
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
                bi_gcd_str nn, dd;
                local g = bi_gcd_str;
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
            bi_gcd_str $ad, $bd;
            local g = bi_gcd_str;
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
        bi_gcd_str $ad, $bd;
        local g = bi_gcd_str;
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
            bi_gcd_str $an, $bd;
            local g1 = bi_gcd_str;
            bi_gcd_str $bn, $ad;
            local g2 = bi_gcd_str;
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
        bi_gcd_str $an, $bd;
        local g1 = bi_gcd_str;
        bi_gcd_str $bn, $ad;
        local g2 = bi_gcd_str;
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
    } elif abs($e) > 100000 {
        set_err "指数过大";
        num_pow_node = 0;
    } else {
        local can_fast = abs($e) <= MAX_EXP;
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
            if abs($exp) > MAX_EXP or abs(fac_exp[found]) > MAX_EXP or ($exp > 0 and fac_exp[found] > MAX_EXP - $exp) or ($exp < 0 and fac_exp[found] < -MAX_EXP - $exp) {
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
    } elif (nd_kind[$base] == K.E or nd_kind[$base] == K.Pi) and abs($e) <= 100000 {
        local id = new_node(K.Pow, $base, 0, $e, 1, "");
        if id != 0 {
            nd_sig[id] = "P(" & nd_sig[$base] & "," & int_str($e) & ")";
            nd_deg[id] = 0;
        }
        pow_node = id;
    } elif nd_kind[$base] == K.Num {
        num_pow_node nd_num[$base], nd_den[$base], $e;
        pow_node = num_pow_node;
    } elif abs($e) > MAX_EXP {
        set_err "指数过大";
        pow_node = 0;
    } elif nd_kind[$base] == K.Big {
        if $e >= 1 and $e <= MAX_EXP {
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
            if abs(ne) > MAX_EXP {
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
            if ee >= 1 and ee <= MAX_EXP {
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
        } elif nd_kind[b] == K.Float {
            local fv = float_pow_value(nd_num[b], ee);
            if err == "" {
                pow_node = new_float(fv);
            } else {
                pow_node = 0;
            }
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
        } else {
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
                    if ("[" & out_ns) == "[-1" {
                        mk_num -1, 1;
                        coef_id = mk_num;
                    } elif is_safe_int_str(out_ns) and ("[" & out_ns) != "[1" {
                        mk_num out_ns + 0, 1;
                        coef_id = mk_num;
                    } elif ("[" & out_ns) != "[1" {
                        mk_big out_ns;
                        add mk_big to fac_node;
                    }
                    if ("[" & out_ds) != "[1" {
                        mk_big out_ds;
                        local bd = mk_big;
                        local pid = new_node(K.Pow, bd, 0, -1, 1, "");
                        if pid != 0 {
                            nd_sig[pid] = "P(" & nd_sig[bd] & ",-1)";
                            nd_deg[pid] = 0;
                            add pid to fac_node;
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
var bf_m = 0;
var bf_e = 0;
var bf_es = "0";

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

proc bf_norm {
    if bf_m == "NaN" or bf_m == "Infinity" or bf_m == "-Infinity" or (bf_m != 0 and abs(bf_m) / 2 == abs(bf_m)) {
        set_err "数值不是有限数";
        bf_m = 0;
        bf_e = 0;
        bf_es = "0";
    } elif bf_m == 0 {
        bf_e = 0;
        bf_es = "0";
    } else {
        local de = 0;
        until abs(bf_m) < 10 { bf_m = bf_m / 10; de++; }
        until abs(bf_m) >= 1 { bf_m = bf_m * 10; de--; }
        if de != 0 {
            bf_e += de;
            bi_add_str bf_es, int_str(de);
            bf_es = bi_norm(bi_add_str);
        }
    }
}

proc mk_bf_mul a, b {
    bf_parts $a, 1;
    bf_parts $b, 2;
    bf_m = bf_m1 * bf_m2;
    bf_e = bf_e1 + bf_e2;
    bi_add_str bf_es1, bf_es2;
    bf_es = bi_norm(bi_add_str);
    bf_norm;
    if err != "" {
        mk_bf_mul = 0;
    } elif bf_m == 0 {
        mk_num 0, 1;
        mk_bf_mul = mk_num;
    } else {
        mk_bigfloat (fmt_dec(bf_m) & "e" & big_exp_str(bf_es));
        mk_bf_mul = mk_bigfloat;
    }
}

proc mk_bf_add a, b {
    bf_parts $a, 1;
    bf_parts $b, 2;
    bf_m = bf_m1; bf_e = bf_e1; bf_es = bf_es1; bf_norm;
    bf_m1 = bf_m; bf_e1 = bf_e; bf_es1 = bf_es;
    if err == "" {
        bf_m = bf_m2; bf_e = bf_e2; bf_es = bf_es2; bf_norm;
        bf_m2 = bf_m; bf_e2 = bf_e; bf_es2 = bf_es;
    }
    if err != "" {
        mk_bf_add = 0;
    } elif bf_m1 == 0 and bf_m2 == 0 {
        mk_num 0, 1;
        mk_bf_add = mk_num;
    } elif bf_m1 == 0 {
        mk_bigfloat (fmt_dec(bf_m2) & "e" & big_exp_str(bf_es2));
        mk_bf_add = mk_bigfloat;
    } elif bf_m2 == 0 {
        mk_bigfloat (fmt_dec(bf_m1) & "e" & big_exp_str(bf_es1));
        mk_bf_add = mk_bigfloat;
    } else {
        local ce = cmp_bi_signed(bf_es1, bf_es2);
        local e_max = bf_es1;
        if ce < 0 { e_max = bf_es2; }
        bi_sub_str bf_es1, bf_es2;
        local diff_s = bi_norm(bi_sub_str);
        local abs_d = diff_s;
        if length(abs_d) > 0 and abs_d[1] == "-" { abs_d = substr(abs_d, 2, length(abs_d)); }
        if length(abs_d) > 2 or (abs_d + 0) > 22 {
            if ce >= 0 {
                mk_bigfloat (fmt_dec(bf_m1) & "e" & big_exp_str(bf_es1));
            } else {
                mk_bigfloat (fmt_dec(bf_m2) & "e" & big_exp_str(bf_es2));
            }
            mk_bf_add = mk_bigfloat;
        } else {
            local d = diff_s + 0;
            local t1 = bf_m1;
            local t2 = bf_m2;
            if d < 0 { t1 = t1 / pow10_dec(0 - d); }
            elif d > 0 { t2 = t2 / pow10_dec(d); }
            local m = t1 + t2;
            bf_m = m;
            bf_e = e_max + 0;
            bf_es = e_max;
            bf_norm;
            if err != "" {
                mk_bf_add = 0;
            } elif bf_m == 0 {
                mk_num 0, 1;
                mk_bf_add = mk_num;
            } else {
                mk_bigfloat (fmt_dec(bf_m) & "e" & big_exp_str(bf_es));
                mk_bf_add = mk_bigfloat;
            }
        }
    }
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

proc mk_mul a, b {
    local aa = num_coerce($a);
    local bb = num_coerce($b);
    if is_container(aa) or is_container(bb) {
        if is_container(aa) and is_container(bb) {
            cont_mul aa, bb;
            mk_mul = cont_mul;
        } elif is_container(aa) and is_scalar_node(bb) {
            cont_scale bb, aa;
            mk_mul = cont_scale;
        } elif is_container(bb) and is_scalar_node(aa) {
            cont_scale aa, bb;
            mk_mul = cont_scale;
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
                } elif nd_kind[bb] == K.Big {
                    if ee >= 1 and ee <= MAX_EXP {
                        bi_pow_str nd_txt[bb], ee;
                        if err == "" { alg_br_mul_str bi_pow_str, "1"; }
                    } elif ee < 0 and abs(ee) <= MAX_EXP {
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
                if ("[" & rs_n) == "[-1" {
                    pcn = -1;
                } elif is_safe_int_str(rs_n) and ("[" & rs_n) != "[1" {
                    pcn = rs_n + 0;
                } elif ("[" & rs_n) != "[1" {
                    mk_big rs_n;
                    add_factor mk_big, 1;
                }
                if ("[" & rs_d) != "[1" {
                    mk_big rs_d;
                    add_factor mk_big, -1;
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
var surd_ok = false;
var surd_a = 0;
var surd_b = 0;
var surd_d = 0;
list surd_terms;
list surd_stk;

proc surd_add_term term, sign {
    if nd_kind[$term] == K.Num and nd_den[$term] == 1 {
        surd_a = surd_a + $sign * nd_num[$term];
    } else {
        local factors = 0;
        local coeff = $sign;
        local rad = 0;
        local sp = 0;
        delete surd_stk;
        sp++; add $term to surd_stk;
        until sp == 0 {
            local x = surd_stk[sp];
            sp--;
            if nd_kind[x] == K.Mul {
                sp++;
                if sp > length(surd_stk) { add nd_b[x] to surd_stk; } else { surd_stk[sp] = nd_b[x]; }
                sp++;
                if sp > length(surd_stk) { add nd_a[x] to surd_stk; } else { surd_stk[sp] = nd_a[x]; }
            } elif nd_kind[x] == K.Sqrt {
                if factors > 0 or nd_kind[nd_a[x]] != K.Num or nd_den[nd_a[x]] != 1 {
                    surd_ok = false;
                    sp = 0;
                } else {
                    rad = nd_a[x];
                    factors++;
                }
            } elif nd_kind[x] == K.Num and nd_den[x] == 1 {
                coeff = coeff * nd_num[x];
            } else {
                surd_ok = false;
                sp = 0;
            }
        }
        if factors != 1 or surd_ok == false {
            surd_ok = false;
        } else {
            if surd_b != 0 { surd_ok = false; }
            else {
                surd_b = coeff;
                surd_d = nd_num[rad];
            }
        }
    }
}

proc surd_power base, e {
    surd_power = 0;
    surd_big = false;
    if nd_kind[$base] != K.Add or $e < 32 or $e > MAX_SURD_POW { surd_power = 0; }
    else {
        local aa_s = "0";
        local bb_s = "0";
        local dd = 0;
        local ok = true;
        delete surd_terms;
        delete surd_stk;
        local sp = 0;
        sp++; add $base to surd_stk;
        until sp == 0 {
            local x = surd_stk[sp];
            sp--;
            if nd_kind[x] == K.Add {
                sp++;
                if sp > length(surd_stk) { add nd_b[x] to surd_stk; } else { surd_stk[sp] = nd_b[x]; }
                sp++;
                if sp > length(surd_stk) { add nd_a[x] to surd_stk; } else { surd_stk[sp] = nd_a[x]; }
            } else {
                add x to surd_terms;
            }
        }
        local i = 1;
        until i > length(surd_terms) or ok == false {
            local term = surd_terms[i];
            if nd_kind[term] == K.Num and nd_den[term] == 1 {
                bi_add_str aa_s, int_str(nd_num[term]);
                aa_s = bi_add_str;
            } else {
                local coeff_s = "1";
                local rad = 0;
                local factors = 0;
                local sp2 = 0;
                delete surd_stk;
                sp2++; add term to surd_stk;
                until sp2 == 0 {
                    local y = surd_stk[sp2];
                    sp2--;
                    if nd_kind[y] == K.Mul {
                        sp2++;
                        if sp2 > length(surd_stk) { add nd_b[y] to surd_stk; } else { surd_stk[sp2] = nd_b[y]; }
                        sp2++;
                        if sp2 > length(surd_stk) { add nd_a[y] to surd_stk; } else { surd_stk[sp2] = nd_a[y]; }
                    } elif nd_kind[y] == K.Sqrt and nd_kind[nd_a[y]] == K.Num and nd_den[nd_a[y]] == 1 and factors == 0 {
                        rad = nd_a[y];
                        factors++;
                    } elif nd_kind[y] == K.Num and nd_den[y] == 1 {
                        bi_mul_str coeff_s, int_str(nd_num[y]);
                        coeff_s = bi_mul_str;
                    } else {
                        ok = false;
                        sp2 = 0;
                    }
                }
                if factors != 1 or bb_s != "0" {
                    ok = false;
                } else {
                    bb_s = coeff_s;
                    dd = nd_num[rad];
                }
            }
            i++;
        }
        if ok == false or bb_s == "0" or dd <= 1 {
            surd_power = 0;
        } else {
            local astr = aa_s;
            local bstr = bb_s;
            local dstr = "" & dd;
            # Binary exponentiation: ~log2(e) pair multiplications instead of e
            # linear steps, which matters for (1+sqrt(d))^100 and larger.
            local ba = astr;
            local bbase = bstr;
            local an = "1";
            local bn = "0";
            local ee = $e;
            until ee <= 0 or err != "" {
                if ee % 2 == 1 {
                    bi_mul_str an, ba;
                    local t1 = bi_mul_str;
                    bi_mul_str bn, bbase;
                    local t2 = bi_mul_str;
                    bi_mul_str t2, dstr;
                    local t2d = bi_mul_str;
                    bi_add_str t1, t2d;
                    local na = bi_add_str;
                    bi_mul_str an, bbase;
                    local t3 = bi_mul_str;
                    bi_mul_str bn, ba;
                    local t4 = bi_mul_str;
                    bi_add_str t3, t4;
                    local nb = bi_add_str;
                    an = na;
                    bn = nb;
                }
                ee = floor(ee / 2);
                if ee > 0 {
                    bi_mul_str ba, ba;
                    local s1 = bi_mul_str;
                    bi_mul_str bbase, bbase;
                    local s2 = bi_mul_str;
                    bi_mul_str s2, dstr;
                    local s2d = bi_mul_str;
                    bi_add_str s1, s2d;
                    local nba = bi_add_str;
                    bi_mul_str ba, bbase;
                    local s3 = bi_mul_str;
                    bi_add_str s3, s3;
                    local nbb = bi_add_str;
                    ba = nba;
                    bbase = nbb;
                }
            }
            if err != "" {
                surd_power = 0;
            } elif an == "0" and bn == "0" {
                mk_num 0, 1;
                surd_power = mk_num;
                surd_big = true;
            } else {
                local result = 0;
                if an != "0" {
                    if is_safe_int_str(an) { mk_num an + 0, 1; result = mk_num; }
                    else { mk_big an; result = mk_big; }
                }
                if bn != "0" {
                    local bt = 0;
                    if is_safe_int_str(bn) { mk_num bn + 0, 1; bt = mk_num; }
                    else { mk_big bn; bt = mk_big; }
                    mk_num dd, 1;
                    mk_func K.Sqrt, mk_num;
                    local sv = mk_func;
                    mk_mul bt, sv;
                    local term = mk_mul;
                    if result == 0 { result = term; }
                    else { mk_add result, term; result = mk_add; }
                }
                surd_power = result;
                surd_big = true;
            }
        }
    }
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
    } elif (nd_kind[$base] == K.E or nd_kind[$base] == K.Pi) and abs($e) <= 100000 {
        local id = new_node(K.Pow, $base, 0, $e, 1, "");
        if id != 0 {
            nd_sig[id] = "P(" & nd_sig[$base] & "," & int_str($e) & ")";
            nd_deg[id] = 0;
        }
        mk_pow_raw = id;
    } elif abs($e) > MAX_EXP {
        set_err "指数过大";
        mk_pow_raw = 0;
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
            if abs(ne) > MAX_EXP {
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
        } elif nd_kind[b] == K.Float {
            local fv = float_pow_value(nd_num[b], ee);
            if err == "" {
                mk_pow_raw = new_float(fv);
            } else {
                mk_pow_raw = 0;
            }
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
                } elif k == K.Big {
                    if ee >= 1 and ee <= MAX_EXP {
                        bi_pow_str nd_txt[x], ee;
                        if err == "" { alg_br_mul_str bi_pow_str, "1"; }
                    } elif ee < 0 and abs(ee) <= MAX_EXP {
                        bi_pow_str nd_txt[x], 0 - ee;
                        if err == "" { alg_br_mul_str "1", bi_pow_str; }
                    } else {
                        add_factor x, ee;
                    }
                } elif k == K.Pow {
                    local bb = nd_a[x];
                    local e0 = nd_num[x];
                    local ne = e0 * ee;
                    if abs(ne) > MAX_EXP {
                        set_err "指数过大";
                        psp = 0;
                    } elif nd_kind[bb] == K.Num {
                        num_pow_node nd_num[bb], nd_den[bb], ne;
                        if err == "" { alg_br_mul_node num_pow_node; }
                    } elif nd_kind[bb] == K.Big {
                        if ne >= 1 and ne <= MAX_EXP {
                            bi_pow_str nd_txt[bb], ne;
                            if err == "" { alg_br_mul_str bi_pow_str, "1"; }
                        } elif ne < 0 and abs(ne) <= MAX_EXP {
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
                    if ("[" & rs_n) == "[-1" {
                        pcn = -1;
                    } elif is_safe_int_str(rs_n) and ("[" & rs_n) != "[1" {
                        pcn = rs_n + 0;
                    } elif ("[" & rs_n) != "[1" {
                        mk_big rs_n;
                        add_factor mk_big, 1;
                    }
                    if ("[" & rs_d) != "[1" {
                        mk_big rs_d;
                        add_factor mk_big, -1;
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
            } elif nd_kind[y] == K.Pow and nd_den[y] == 1 and nd_num[y] < 0 and nd_kind[nd_a[y]] == K.Big {
                local btxt = bi_norm(nd_txt[nd_a[y]]);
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

func term_order_rank(id) {
    if $id == 0 {
        return 3;
    }
    local k = nd_kind[$id];
    if k == K.Num or k == K.Float or k == K.Big or k == K.BigFloat {
        return 3;
    } elif k == K.I {
        return 4;
    } elif k == K.PowE {
        return 2;
    } elif k == K.Mul {
        if term_has_i_factor($id) {
            return 4;
        }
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

proc cont_neg x {
    ctb_begin nd_kind[$x];
    until ctb_idx[ctb_depth] > nd_den[$x] or err != "" {
        mk_neg ct_elems[nd_num[$x] + ctb_idx[ctb_depth] - 1];
        if err == "" and mk_neg != 0 { ctb_add mk_neg; }
        ctb_idx[ctb_depth]++;
    }
    ctb_end;
    if err != "" { cont_neg = 0; } else { cont_neg = ctb_out; }
}

proc cont_add a, b {
    if nd_kind[$a] != nd_kind[$b] or nd_den[$a] != nd_den[$b] {
        set_err "容器形状不匹配";
        cont_add = 0;
    } else {
        ctb_begin nd_kind[$a];
        until ctb_idx[ctb_depth] > nd_den[$a] or err != "" {
            mk_add ct_elems[nd_num[$a] + ctb_idx[ctb_depth] - 1], ct_elems[nd_num[$b] + ctb_idx[ctb_depth] - 1];
            if err == "" and mk_add != 0 { ctb_add mk_add; }
            ctb_idx[ctb_depth]++;
        }
        ctb_end;
        if err != "" { cont_add = 0; } else { cont_add = ctb_out; }
    }
}

proc cont_scale c, x {
    ctb_begin nd_kind[$x];
    until ctb_idx[ctb_depth] > nd_den[$x] or err != "" {
        mk_mul $c, ct_elems[nd_num[$x] + ctb_idx[ctb_depth] - 1];
        if err == "" and mk_mul != 0 { ctb_add mk_mul; }
        ctb_idx[ctb_depth]++;
    }
    ctb_end;
    if err != "" { cont_scale = 0; } else { cont_scale = ctb_out; }
}

proc cont_lmul a, b {
    if nd_kind[$a] != nd_kind[$b] or nd_den[$a] != nd_den[$b] {
        set_err "容器形状不匹配";
        cont_lmul = 0;
    } else {
        ctb_begin nd_kind[$a];
        until ctb_idx[ctb_depth] > nd_den[$a] or err != "" {
            mk_mul ct_elems[nd_num[$a] + ctb_idx[ctb_depth] - 1], ct_elems[nd_num[$b] + ctb_idx[ctb_depth] - 1];
            if err == "" and mk_mul != 0 { ctb_add mk_mul; }
            ctb_idx[ctb_depth]++;
        }
        ctb_end;
        if err != "" { cont_lmul = 0; } else { cont_lmul = ctb_out; }
    }
}

proc cont_cross a, b {
    if nd_kind[$a] != K.Vec or nd_kind[$b] != K.Vec or nd_den[$a] != 3 or nd_den[$b] != 3 {
        set_err "cross 需要两个三维向量";
        cont_cross = 0;
    } else {
        local a1 = ct_elems[nd_num[$a]];
        local a2 = ct_elems[nd_num[$a] + 1];
        local a3 = ct_elems[nd_num[$a] + 2];
        local b1 = ct_elems[nd_num[$b]];
        local b2 = ct_elems[nd_num[$b] + 1];
        local b3 = ct_elems[nd_num[$b] + 2];
        mk_mul a2, b3; local t1 = mk_mul;
        mk_mul a3, b2; local t2 = mk_mul;
        mk_neg t2; mk_add t1, mk_neg; local c1 = mk_add;
        mk_mul a3, b1; local t3 = mk_mul;
        mk_mul a1, b3; local t4 = mk_mul;
        mk_neg t4; mk_add t3, mk_neg; local c2 = mk_add;
        mk_mul a1, b2; local t5 = mk_mul;
        mk_mul a2, b1; local t6 = mk_mul;
        mk_neg t6; mk_add t5, mk_neg; local c3 = mk_add;
        ctb_begin K.Vec;
        ctb_add c1; ctb_add c2; ctb_add c3;
        ctb_end;
        cont_cross = ctb_out;
    }
}

proc cont_transpose c {
    if not is_matrix($c) {
        set_err "transpose 需要矩阵";
        cont_transpose = 0;
    } else {
        local rows = nd_den[$c];
        local first = ct_elems[nd_num[$c]];
        local cols = nd_den[first];
        ctb_begin K.Vec;
        local j = 1;
        until j > cols {
            ctb_begin K.Vec;
            local i = 1;
            until i > rows {
                local row = ct_elems[nd_num[$c] + i - 1];
                if nd_den[row] != cols { set_err "矩阵行长度不一致"; }
                else { ctb_add ct_elems[nd_num[row] + j - 1]; }
                i++;
            }
            ctb_end;
            ctb_add ctb_out;
            j++;
        }
        ctb_end;
        cont_transpose = ctb_out;
    }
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
    if okn == false or okd == false { return 0; }
    rat_norm n, d;
    if rok == false { return 0; }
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
    if ok1 == false or ok2 == false or okd == false { return 0; }
    local n = n1 + n2;
    if abs(n) > MAX_SAFE { return 0; }
    rat_norm n, d;
    if rok == false { return 0; }
    mk_num rn, rd;
    return mk_num;
}

proc cont_det c {
    cont_det = 0;
    if not is_matrix($c) {
        set_err "det 需要方阵";
    } else {
        # Square check: every row must have n entries (ragged input is not a
        # matrix for determinant purposes).
        local n = nd_den[$c];
        local ok = true;
        local i = 1;
        until i > n or ok == false {
            local row = ct_elems[nd_num[$c] + i - 1];
            if nd_den[row] != n { ok = false; }
            i++;
        }
        if ok == false {
            set_err "det 需要方阵";
        } else {
            local d = 0;
            if det_num_all($c, n) == 1 {
                d = det_big($c, n);
            } else {
                d = det_nxn($c);
            }
            if err != "" or d == 0 {
                if err == "" { set_err "det 需要方阵"; }
                cont_det = 0;
            } else {
                cont_det = d;
            }
        }
    }
}

proc cont_cat a, b {
    if not is_container($a) or not is_container($b) {
        set_err "cat 需要两个容器";
        cont_cat = 0;
    } else {
        local kd = K.List;
        if nd_kind[$a] == K.Vec and nd_kind[$b] == K.Vec { kd = K.Vec; }
        ctb_begin kd;
        local j = 1;
        until j > nd_den[$a] {
            ctb_add ct_elems[nd_num[$a] + j - 1];
            j++;
        }
        j = 1;
        until j > nd_den[$b] {
            ctb_add ct_elems[nd_num[$b] + j - 1];
            j++;
        }
        ctb_end;
        cont_cat = ctb_out;
    }
}

proc cont_dot a, b {
    if not is_container($a) or not is_container($b) or nd_kind[$a] != nd_kind[$b] {
        set_err "容器形状不匹配";
        cont_dot = 0;
    } elif nd_den[$a] != nd_den[$b] {
        set_err "向量长度不匹配";
        cont_dot = 0;
    } else {
        delete cd_stk_a;
        delete cd_stk_b;
        add $a to cd_stk_a;
        add $b to cd_stk_b;
        local sp = 1;
        mk_num 0, 1;
        local sum = mk_num;
        until sp == 0 or err != "" {
            local xa = cd_stk_a[sp];
            local xb = cd_stk_b[sp];
            sp--;
            if is_container(xa) and is_container(xb) {
                if nd_kind[xa] != nd_kind[xb] {
                    set_err "容器形状不匹配";
                } elif nd_den[xa] != nd_den[xb] {
                    set_err "向量长度不匹配";
                } else {
                    local j = nd_den[xa];
                    until j < 1 {
                        sp++;
                        if sp > length(cd_stk_a) {
                            add ct_elems[nd_num[xa] + j - 1] to cd_stk_a;
                            add ct_elems[nd_num[xb] + j - 1] to cd_stk_b;
                        } else {
                            cd_stk_a[sp] = ct_elems[nd_num[xa] + j - 1];
                            cd_stk_b[sp] = ct_elems[nd_num[xb] + j - 1];
                        }
                        j--;
                    }
                }
            } elif is_container(xa) or is_container(xb) {
                set_err "容器形状不匹配";
            } else {
                mk_mul xa, xb;
                local p = mk_mul;
                if err == "" {
                    mk_add sum, p;
                    sum = mk_add;
                }
            }
        }
        if err != "" { cont_dot = 0; } else { cont_dot = sum; }
    }
}

proc cont_matvec a, b {
    if not vec_is_rect_matrix($a) {
        set_err "矩阵行长度不一致";
        cont_matvec = 0;
    } else {
        local rows = nd_den[$a];
        local cols = nd_den[ct_elems[nd_num[$a]]];
        if cols != nd_den[$b] {
            set_err "矩阵与向量尺寸不匹配";
            cont_matvec = 0;
        } else {
            ctb_begin K.Vec;
            local i = 1;
            until i > rows or err != "" {
                local row = ct_elems[nd_num[$a] + i - 1];
                mk_num 0, 1;
                local sum = mk_num;
                local j = 1;
                until j > cols or err != "" {
                    mk_mul ct_elems[nd_num[row] + j - 1], ct_elems[nd_num[$b] + j - 1];
                    local p = mk_mul;
                    if err == "" {
                        mk_add sum, p;
                        sum = mk_add;
                    }
                    j++;
                }
                if err == "" and sum != 0 { ctb_add sum; }
                i++;
            }
            ctb_end;
            if err != "" { cont_matvec = 0; } else { cont_matvec = ctb_out; }
        }
    }
}

proc cont_matmul a, b {
    if not vec_is_rect_matrix($a) or not vec_is_rect_matrix($b) {
        set_err "矩阵行长度不一致";
        cont_matmul = 0;
    } else {
        local rows = nd_den[$a];
        local cols = nd_den[ct_elems[nd_num[$a]]];
        local brows = nd_den[$b];
        local bcols = nd_den[ct_elems[nd_num[$b]]];
        if cols != brows {
            set_err "矩阵尺寸不匹配";
            cont_matmul = 0;
        } else {
            ctb_begin K.Vec;
            local i = 1;
            until i > rows or err != "" {
                local row = ct_elems[nd_num[$a] + i - 1];
                ctb_begin K.Vec;
                local j = 1;
                until j > bcols or err != "" {
                    mk_num 0, 1;
                    local sum = mk_num;
                    local k = 1;
                    until k > cols or err != "" {
                        local brow = ct_elems[nd_num[$b] + k - 1];
                        mk_mul ct_elems[nd_num[row] + k - 1], ct_elems[nd_num[brow] + j - 1];
                        local p = mk_mul;
                        if err == "" {
                            mk_add sum, p;
                            sum = mk_add;
                        }
                        k++;
                    }
                    if err == "" and sum != 0 { ctb_add sum; }
                    j++;
                }
                ctb_end;
                if err == "" and ctb_out != 0 { ctb_add ctb_out; }
                i++;
            }
            ctb_end;
            if err != "" { cont_matmul = 0; } else { cont_matmul = ctb_out; }
        }
    }
}

proc cont_mul a, b {
    if nd_kind[$a] == K.Vec and nd_kind[$b] == K.Vec {
        local ra = vec_is_rect_matrix($a);
        local rb = vec_is_rect_matrix($b);
        if (vec_has_nested_vec($a) and not ra) or (vec_has_nested_vec($b) and not rb) {
            set_err "矩阵行长度不一致";
            cont_mul = 0;
        } elif ra and rb {
            cont_matmul $a, $b;
            cont_mul = cont_matmul;
        } elif ra {
            cont_matvec $a, $b;
            cont_mul = cont_matvec;
        } elif rb {
            set_err "不支持向量乘矩阵";
            cont_mul = 0;
        } else {
            cont_dot $a, $b;
            cont_mul = cont_dot;
        }
    } elif nd_kind[$a] == K.List and nd_kind[$b] == K.List {
        cont_lmul $a, $b;
        cont_mul = cont_lmul;
    } else {
        set_err "容器乘法不支持";
        cont_mul = 0;
    }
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
    local x = $a;
    if length(x) > 0 and x[1] == "-" { na = 0 - 1; x = substr(x, 2, length(x)); }
    local nb = 1;
    local y = $b;
    if length(y) > 0 and y[1] == "-" { nb = 0 - 1; y = substr(y, 2, length(y)); }
    if y == "0" { set_err "除数为零"; return ""; }
    bi_div_str x, y;
    local q = bi_div_str;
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
                bi_gcd_str nn, dd;
                local g = bi_gcd_str;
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
                } else {
                    local bn = 0;
                    if is_safe_int_str(nn) {
                        mk_num nn + 0, 1;
                        bn = mk_num;
                    } else {
                        mk_big nn;
                        bn = mk_big;
                    }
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
        if is_container(aa) and is_container(bb) {
            cont_add aa, bb;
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

list det_m;

func det_at(i, j, n) {
    local k = ($i - 1) * $n + $j;
    return det_m[k];
}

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
    rules_simplify s;
    if err == "" and rules_simplify != 0 { s = rules_simplify; } else { err = ""; }
    if is_zero(s) {
        err = esav;
        return true;
    }
    local hs = specfunc_try_hyp_exp_simp(s);
    if hs != 0 and is_zero(hs) {
        err = esav;
        return true;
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
        err = "";
        env_clear;
        eval_expr s;
        if err == "" and is_finite_num(eval_expr) and abs(eval_expr) <= 1e-12 {
            err = esav;
            return true;
        }
        err = "";
    }
    err = esav;
    return false;
}

func det_div(a, b) {
    if is_zero_strong($b) { return 0; }
    if is_one($b) {
        local s0 = solve_simp($a);
        if err == "" and s0 != 0 {
            if is_zero_strong(s0) { mk_num 0, 1; return mk_num; }
            return s0;
        }
        err = "";
        return $a;
    }
    mk_pow $b, -1;
    local inv = mk_pow;
    local q = ps_cmul($a, inv);
    local s = solve_simp(q);
    if err == "" and s != 0 {
        if is_zero_strong(s) { mk_num 0, 1; return mk_num; }
        return s;
    }
    err = "";
    return q;
}

func det_nxn(mat) {
    local n = nd_den[$mat];
    delete det_m;
    local i = 1;
    until i > n {
        local row = ct_elems[nd_num[$mat] + i - 1];
        local j = 1;
        until j > n {
            add ct_elems[nd_num[row] + j - 1] to det_m;
            j++;
        }
        i++;
    }
    if n == 1 { return det_m[1]; }
    mk_num 1, 1;
    local prev = mk_num;
    local sign = 1;
    local k = 1;
    until k >= n {
        local piv = det_at(k, k, n);
        if is_zero_strong(piv) {
            local p = k + 1;
            until p > n or is_zero_strong(det_at(p, k, n)) == false {
                p++;
            }
            if p > n {
                mk_num 0, 1;
                return mk_num;
            }
            local j = 1;
            until j > n {
                local ik = (k - 1) * n + j;
                local ip = (p - 1) * n + j;
                local t = det_m[ik];
                det_m[ik] = det_m[ip];
                det_m[ip] = t;
                j++;
            }
            sign = 0 - sign;
            piv = det_at(k, k, n);
        }
        local r = k + 1;
        until r > n {
            local c = k + 1;
            until c > n {
                local a = det_at(r, c, n);
                local b = det_at(r, k, n);
                local cc = det_at(k, c, n);
                local bc = ps_cmul(b, cc);
                mk_neg bc;
                local num = ps_cadd(ps_cmul(a, piv), mk_neg);
                local v = det_div(num, prev);
                if v == 0 { set_err "数值溢出"; return 0; }
                local idx = (r - 1) * n + c;
                det_m[idx] = v;
                c++;
            }
            local idx2 = (r - 1) * n + k;
            mk_num 0, 1;
            det_m[idx2] = mk_num;
            r++;
        }
        prev = piv;
        k++;
    }
    local d = det_at(n, n, n);
    if is_zero_strong(d) {
        mk_num 0, 1;
        return mk_num;
    }
    if sign < 0 {
        mk_neg d;
        d = mk_neg;
    }
    return d;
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

func det_iabs(s) {
    if length($s) > 0 and $s[1] == "-" { return substr($s, 2, length($s)); }
    return $s;
}

func det_ineg(s) {
    if $s == "0" { return "0"; }
    if length($s) > 0 and $s[1] == "-" { return substr($s, 2, length($s)); }
    return "-" & $s;
}

func det_idiv(a, b) {
    local na = 1;
    local x = $a;
    if length(x) > 0 and x[1] == "-" { na = 0 - 1; x = substr(x, 2, length(x)); }
    local nb = 1;
    local y = $b;
    if length(y) > 0 and y[1] == "-" { nb = 0 - 1; y = substr(y, 2, length(y)); }
    if y == "0" { set_err "除数为零"; return ""; }
    bi_div_str x, y;
    local q = bi_div_str;
    if na * nb < 0 and q != "0" { return "-" & q; }
    return q;
}

func det_big(mat, n) {
    delete dn_num;
    local n = $n;
    local lprod = "1";
    local i = 1;
    until i > n {
        local row = ct_elems[nd_num[$mat] + i - 1];
        local L = "1";
        local j = 1;
        until j > n {
            local e = ct_elems[nd_num[row] + j - 1];
            local dd = "1";
            if nd_kind[e] == K.Num { dd = nd_den[e] & ""; }
            bi_lcm_str L, dd;
            L = bi_lcm_str;
            j++;
        }
        j = 1;
        until j > n {
            local e2 = ct_elems[nd_num[row] + j - 1];
            local nm = "";
            local de = "1";
            if nd_kind[e2] == K.Num {
                nm = nd_num[e2] & "";
                de = nd_den[e2] & "";
            } else {
                nm = nd_txt[e2];
            }
            local f = det_idiv(L, de);
            bi_mul_str nm, f;
            add bi_mul_str to dn_num;
            j++;
        }
        bi_mul_str lprod, L;
        lprod = bi_mul_str;
        i++;
    }
    local prev = "1";
    local sign = 1;
    local k = 1;
    until k >= n {
        local kk = (k - 1) * n + k;
        local piv = dn_num[kk];
        if piv == "0" {
            local p = k + 1;
            local found = 0;
            until p > n or found == 1 {
                local pi = (p - 1) * n + k;
                if dn_num[pi] != "0" { found = 1; } else { p++; }
            }
            if found == 0 {
                mk_num 0, 1;
                return mk_num;
            }
            local jj = 1;
            until jj > n {
                local a1 = (k - 1) * n + jj;
                local a2 = (p - 1) * n + jj;
                local t = dn_num[a1];
                dn_num[a1] = dn_num[a2];
                dn_num[a2] = t;
                jj++;
            }
            sign = 0 - sign;
            piv = dn_num[kk];
        }
        local r = k + 1;
        until r > n {
            local rk = (r - 1) * n + k;
            local c = k + 1;
            until c > n {
                local rc = (r - 1) * n + c;
                local kc = (k - 1) * n + c;
                bi_mul_str dn_num[rc], piv;
                local t1 = bi_mul_str;
                bi_mul_str dn_num[rk], dn_num[kc];
                local t2 = bi_mul_str;
                bi_sub_str t1, t2;
                local num = bi_sub_str;
                dn_num[rc] = det_idiv(num, prev);
                c++;
            }
            dn_num[rk] = "0";
            r++;
        }
        prev = piv;
        k++;
    }
    local last = (n - 1) * n + n;
    local d = dn_num[last];
    if sign < 0 { d = det_ineg(d); }
    bi_gcd_str d, lprod;
    local g = bi_gcd_str;
    if g != "0" and g != "1" {
        d = det_idiv(d, g);
        lprod = det_idiv(lprod, g);
    }
    if length(d) <= 15 and length(lprod) <= 15 and lprod != "1" {
        mk_num d + 0, lprod + 0;
        return mk_num;
    }
    if lprod == "1" {
        if length(d) <= 15 {
            mk_num d + 0, 1;
            return mk_num;
        }
        mk_big d;
        return mk_big;
    }
    mk_big d;
    local bn = mk_big;
    mk_big lprod;
    local bd = mk_big;
    mk_pow bd, -1;
    mk_mul bn, mk_pow;
    return mk_mul;
}
