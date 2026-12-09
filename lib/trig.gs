# Exact special values and simple induction for sin/cos/tan.

var tg_n = 0;
var tg_d = 1;
var tg_ok = false;

func tg_match(num, den) {
    return tg_n * $den == $num * tg_d;
}

proc tg_pi_coeff arg {
    tg_ok = false;
    if nd_kind[$arg] == K.Pi {
        tg_n = 1; tg_d = 1; tg_ok = true;
    } elif nd_kind[$arg] == K.Num and nd_num[$arg] == 0 {
        tg_n = 0; tg_d = 1; tg_ok = true;
    } elif nd_kind[$arg] == K.Mul {
        local a = nd_a[$arg];
        local b = nd_b[$arg];
        if nd_kind[a] == K.Pi and nd_kind[b] == K.Num {
            tg_n = nd_num[b]; tg_d = nd_den[b]; tg_ok = true;
        } elif nd_kind[b] == K.Pi and nd_kind[a] == K.Num {
            tg_n = nd_num[a]; tg_d = nd_den[a]; tg_ok = true;
        }
    }
}

proc tg_num n, d {
    mk_num $n, $d;
    tg_num = mk_num;
}

proc tg_sqrt2_half {
    mk_num 2, 1;
    local n2 = mk_num;
    mk_func K.Sqrt, n2;
    local s = mk_func;
    mk_num 1, 2;
    mk_mul s, mk_num;
    tg_sqrt2_half = mk_mul;
}

proc tg_sqrt3_half {
    mk_num 3, 1;
    local n3 = mk_num;
    mk_func K.Sqrt, n3;
    local s = mk_func;
    mk_num 1, 2;
    mk_mul s, mk_num;
    tg_sqrt3_half = mk_mul;
}

proc tg_sqrt3 {
    mk_num 3, 1;
    local n3 = mk_num;
    mk_func K.Sqrt, n3;
    tg_sqrt3 = mk_func;
}

proc tg_sqrt3_third {
    mk_num 3, 1;
    local n3 = mk_num;
    mk_func K.Sqrt, n3;
    local s = mk_func;
    mk_num 1, 3;
    mk_mul s, mk_num;
    tg_sqrt3_third = mk_mul;
}

proc tg_sqrt2_val {
    mk_num 2, 1; mk_func K.Sqrt, mk_num; tg_sqrt2_val = mk_func;
}
proc tg_sqrt5_val {
    mk_num 5, 1; mk_func K.Sqrt, mk_num; tg_sqrt5_val = mk_func;
}
proc tg_sqrt6_val {
    mk_num 6, 1; mk_func K.Sqrt, mk_num; tg_sqrt6_val = mk_func;
}
proc tg_sin_pi8 {
    tg_sqrt2_val; local s = tg_sqrt2_val;
    mk_num 2, 1; local two = mk_num;
    mk_neg s; mk_add two, mk_neg; local inside = mk_add;
    mk_func K.Sqrt, inside; local root = mk_func;
    mk_num 1, 2; mk_mul mk_num, root; tg_sin_pi8 = mk_mul;
}
proc tg_cos_pi8 {
    tg_sqrt2_val; local s = tg_sqrt2_val;
    mk_num 2, 1; local two = mk_num;
    mk_add two, s; local inside = mk_add;
    mk_func K.Sqrt, inside; local root = mk_func;
    mk_num 1, 2; mk_mul mk_num, root; tg_cos_pi8 = mk_mul;
}
proc tg_sin_pi5 {
    tg_sqrt5_val; local s = tg_sqrt5_val;
    mk_num 2, 1; mk_mul mk_num, s; local two_s = mk_mul;
    mk_num 10, 1; local ten = mk_num;
    mk_neg two_s; mk_add ten, mk_neg; local inside = mk_add;
    mk_func K.Sqrt, inside; local root = mk_func;
    mk_num 1, 4; mk_mul mk_num, root; tg_sin_pi5 = mk_mul;
}
proc tg_cos_pi5 {
    tg_sqrt5_val; local s = tg_sqrt5_val;
    mk_num 1, 1; local one = mk_num;
    mk_add one, s; local inside = mk_add;
    mk_num 1, 4; mk_mul mk_num, inside; tg_cos_pi5 = mk_mul;
}
proc tg_sin_2pi5 {
    tg_sqrt5_val; local s = tg_sqrt5_val;
    mk_num 2, 1; mk_mul mk_num, s; local two_s = mk_mul;
    mk_num 10, 1; local ten = mk_num;
    mk_add ten, two_s; local inside = mk_add;
    mk_func K.Sqrt, inside; local root = mk_func;
    mk_num 1, 4; mk_mul mk_num, root; tg_sin_2pi5 = mk_mul;
}
proc tg_cos_2pi5 {
    tg_sqrt5_val; local s = tg_sqrt5_val;
    mk_num 1, 1; local one = mk_num;
    mk_neg one; mk_add s, mk_neg; local inside = mk_add;
    mk_num 1, 4; mk_mul mk_num, inside; tg_cos_2pi5 = mk_mul;
}
proc tg_sin_pi10 {
    tg_sqrt5_val; local s = tg_sqrt5_val;
    mk_num 1, 1; local one = mk_num;
    mk_neg one; mk_add s, mk_neg; local inside = mk_add;
    mk_num 1, 4; mk_mul mk_num, inside; tg_sin_pi10 = mk_mul;
}
proc tg_cos_pi10 {
    tg_sqrt5_val; local s = tg_sqrt5_val;
    mk_num 2, 1; mk_mul mk_num, s; local two_s = mk_mul;
    mk_num 10, 1; local ten = mk_num;
    mk_add ten, two_s; local inside = mk_add;
    mk_func K.Sqrt, inside; local root = mk_func;
    mk_num 1, 4; mk_mul mk_num, root; tg_cos_pi10 = mk_mul;
}
proc tg_sin_3pi10 {
    tg_sqrt5_val; local s = tg_sqrt5_val;
    mk_num 1, 1; local one = mk_num;
    mk_add one, s; local inside = mk_add;
    mk_num 1, 4; mk_mul mk_num, inside; tg_sin_3pi10 = mk_mul;
}
proc tg_cos_3pi10 {
    tg_sqrt5_val; local s = tg_sqrt5_val;
    mk_num 2, 1; mk_mul mk_num, s; local two_s = mk_mul;
    mk_num 10, 1; local ten = mk_num;
    mk_neg two_s; mk_add ten, mk_neg; local inside = mk_add;
    mk_func K.Sqrt, inside; local root = mk_func;
    mk_num 1, 4; mk_mul mk_num, root; tg_cos_3pi10 = mk_mul;
}
proc tg_sin_pi12 {
    tg_sqrt6_val; local s6 = tg_sqrt6_val;
    tg_sqrt2_val; local s2 = tg_sqrt2_val;
    mk_neg s2; mk_add s6, mk_neg; local inside = mk_add;
    mk_num 1, 4; mk_mul mk_num, inside; tg_sin_pi12 = mk_mul;
}
proc tg_cos_pi12 {
    tg_sqrt6_val; local s6 = tg_sqrt6_val;
    tg_sqrt2_val; local s2 = tg_sqrt2_val;
    mk_add s6, s2; local inside = mk_add;
    mk_num 1, 4; mk_mul mk_num, inside; tg_cos_pi12 = mk_mul;
}
proc tg_sin_5pi12 {
    tg_sqrt6_val; local s6 = tg_sqrt6_val;
    tg_sqrt2_val; local s2 = tg_sqrt2_val;
    mk_add s6, s2; local inside = mk_add;
    mk_num 1, 4; mk_mul mk_num, inside; tg_sin_5pi12 = mk_mul;
}
proc tg_cos_5pi12 {
    tg_sqrt6_val; local s6 = tg_sqrt6_val;
    tg_sqrt2_val; local s2 = tg_sqrt2_val;
    mk_neg s2; mk_add s6, mk_neg; local inside = mk_add;
    mk_num 1, 4; mk_mul mk_num, inside; tg_cos_5pi12 = mk_mul;
}
proc tg_sin_idx i {
    if $i == 0 { tg_num 0, 1; tg_sin_idx = tg_num; }
    elif $i == 1 { tg_num 1, 2; tg_sin_idx = tg_num; }
    elif $i == 2 { tg_sqrt2_half; tg_sin_idx = tg_sqrt2_half; }
    elif $i == 3 { tg_sqrt3_half; tg_sin_idx = tg_sqrt3_half; }
    elif $i == 4 { tg_num 1, 1; tg_sin_idx = tg_num; }
    elif $i == 5 { tg_sin_pi8; tg_sin_idx = tg_sin_pi8; }
    elif $i == 6 { tg_cos_pi8; tg_sin_idx = tg_cos_pi8; }
    elif $i == 7 { tg_sin_pi5; tg_sin_idx = tg_sin_pi5; }
    elif $i == 8 { tg_sin_2pi5; tg_sin_idx = tg_sin_2pi5; }
    elif $i == 9 { tg_sin_pi10; tg_sin_idx = tg_sin_pi10; }
    elif $i == 10 { tg_sin_3pi10; tg_sin_idx = tg_sin_3pi10; }
    elif $i == 11 { tg_sin_pi12; tg_sin_idx = tg_sin_pi12; }
    elif $i == 12 { tg_sin_5pi12; tg_sin_idx = tg_sin_5pi12; }
    elif $i == 13 { tg_sin_5pi12; tg_sin_idx = tg_sin_5pi12; }
    else { tg_num 1, 1; tg_sin_idx = tg_num; }
}

proc tg_cos_idx i {
    if $i == 0 { tg_num 1, 1; tg_cos_idx = tg_num; }
    elif $i == 1 { tg_sqrt3_half; tg_cos_idx = tg_sqrt3_half; }
    elif $i == 2 { tg_sqrt2_half; tg_cos_idx = tg_sqrt2_half; }
    elif $i == 3 { tg_num 1, 2; tg_cos_idx = tg_num; }
    elif $i == 4 { tg_num 0, 1; tg_cos_idx = tg_num; }
    elif $i == 5 { tg_cos_pi8; tg_cos_idx = tg_cos_pi8; }
    elif $i == 6 { tg_sin_pi8; tg_cos_idx = tg_sin_pi8; }
    elif $i == 7 { tg_cos_pi5; tg_cos_idx = tg_cos_pi5; }
    elif $i == 8 { tg_cos_2pi5; tg_cos_idx = tg_cos_2pi5; }
    elif $i == 9 { tg_cos_pi10; tg_cos_idx = tg_cos_pi10; }
    elif $i == 10 { tg_cos_3pi10; tg_cos_idx = tg_cos_3pi10; }
    elif $i == 11 { tg_cos_pi12; tg_cos_idx = tg_cos_pi12; }
    elif $i == 12 { tg_cos_5pi12; tg_cos_idx = tg_cos_5pi12; }
    elif $i == 13 { tg_cos_5pi12; mk_neg tg_cos_5pi12; tg_cos_idx = mk_neg; }
    else { tg_num 0, 1; tg_cos_idx = tg_num; }
}

proc tg_tan_idx i {
    if $i == 0 { tg_num 0, 1; tg_tan_idx = tg_num; }
    elif $i == 1 { tg_sqrt3_third; tg_tan_idx = tg_sqrt3_third; }
    elif $i == 2 { tg_num 1, 1; tg_tan_idx = tg_num; }
    elif $i == 3 { tg_sqrt3; tg_tan_idx = tg_sqrt3; }
    elif $i == 4 { mk_undef; tg_tan_idx = mk_undef; }
    elif $i == 5 {
        tg_sqrt2_val; local s2 = tg_sqrt2_val;
        mk_num 1, 1; mk_neg mk_num; mk_add s2, mk_neg; tg_tan_idx = mk_add;
    } elif $i == 6 {
        tg_sqrt2_val; local s2 = tg_sqrt2_val;
        mk_num 1, 1; mk_add s2, mk_num; tg_tan_idx = mk_add;
    } elif $i == 7 {
        tg_sqrt5_val; local s5 = tg_sqrt5_val;
        mk_num 2, 1; mk_mul mk_num, s5; local t = mk_mul;
        mk_num 5, 1; local five = mk_num;
        mk_neg t; mk_add five, mk_neg; local inside = mk_add;
        mk_func K.Sqrt, inside; tg_tan_idx = mk_func;
    } elif $i == 8 {
        tg_sqrt5_val; local s5 = tg_sqrt5_val;
        mk_num 2, 1; mk_mul mk_num, s5; local t = mk_mul;
        mk_num 5, 1; mk_add mk_num, t; local inside = mk_add;
        mk_func K.Sqrt, inside; tg_tan_idx = mk_func;
    } elif $i == 9 {
        tg_sqrt5_val; local s5 = tg_sqrt5_val;
        mk_num 10, 1; mk_mul mk_num, s5; local t = mk_mul;
        mk_num 25, 1; local twentyfive = mk_num;
        mk_neg t; mk_add twentyfive, mk_neg; local inside = mk_add;
        mk_func K.Sqrt, inside; local root = mk_func;
        mk_num 1, 5; mk_mul mk_num, root; tg_tan_idx = mk_mul;
    } elif $i == 10 {
        tg_sqrt5_val; local s5 = tg_sqrt5_val;
        mk_num 10, 1; mk_mul mk_num, s5; local t = mk_mul;
        mk_num 25, 1; mk_add mk_num, t; local inside = mk_add;
        mk_func K.Sqrt, inside; local root = mk_func;
        mk_num 1, 5; mk_mul mk_num, root; tg_tan_idx = mk_mul;
    } elif $i == 11 {
        tg_sqrt3; local s3 = tg_sqrt3;
        mk_num 2, 1; local two = mk_num;
        mk_neg s3; mk_add two, mk_neg; tg_tan_idx = mk_add;
    } elif $i == 12 {
        tg_sqrt3; local s3 = tg_sqrt3;
        mk_num 2, 1; mk_add mk_num, s3; tg_tan_idx = mk_add;
    } elif $i == 13 {
        tg_sqrt3; local s3 = tg_sqrt3;
        mk_num 2, 1; mk_add mk_num, s3; local sum = mk_add; mk_neg sum; tg_tan_idx = mk_neg;
    } else { mk_undef; tg_tan_idx = mk_undef; }
}

func tg_idx(n, d) {
    if $n == 0 { return 0; }
    if $n * 6 == $d { return 1; }
    if $n * 4 == $d { return 2; }
    if $n * 3 == $d { return 3; }
    if $n * 2 == $d { return 4; }
    if $d == 8 and $n == 1 { return 5; }
    if $d == 8 and $n == 3 { return 6; }
    if $d == 5 and $n == 1 { return 7; }
    if $d == 5 and $n == 2 { return 8; }
    if $d == 10 and $n == 1 { return 9; }
    if $d == 10 and $n == 3 { return 10; }
    if $d == 10 and $n == 2 { return 7; }
    if $d == 10 and $n == 4 { return 8; }
    if $d == 12 and $n == 1 { return 11; }
    if $d == 12 and $n == 5 { return 12; }
    if $d == 12 and $n == 7 { return 13; }
    return -1;
}

proc tg_special kind, arg {
    tg_special = 0;
    tg_pi_coeff $arg;
    if tg_ok {
        local n = tg_n;
        local d = tg_d;
        local period = 2 * d;
        n = n % period;
        if n < 0 { n += period; }
        # n/d in [0,2)
        local sign = 1;
        local nn = n;
        if $kind == K.Tan {
            local one = d;
            if n * 2 == d {
                mk_undef;
                tg_special = mk_undef;
            } else {
                if n * 2 > d {
                    sign = -1;
                    nn = 2 * d - n;
                }
                if nn == d {
                    tg_num 0, 1;
                    tg_special = tg_num;
                } else {
                    local idx = tg_idx(nn, d);
                    if idx < 0 {
                        tg_special = 0;
                    } else {
                        tg_tan_idx idx;
                        local v = tg_tan_idx;
                        if v == 0 { tg_num 0, 1; tg_special = tg_num; } elif sign < 0 {
                            mk_num -1, 1; mk_mul mk_num, v; tg_special = mk_mul;
                        } else { tg_special = v; }
                    }
                }
            }
        } else {
            if n * 2 <= d {
                nn = n;
            } elif n <= d {
                nn = d - n;
                if $kind == K.Cos { sign = -1; }
            } elif n * 2 <= 3 * d {
                nn = n - d;
                sign = -1;
            } else {
                nn = 2 * d - n;
                sign = -1;
                if $kind == K.Cos { sign = 1; }
            }
            local idx2 = tg_idx(nn, d);
            if idx2 < 0 {
                tg_special = 0;
            } else {
                if $kind == K.Sin { tg_sin_idx idx2; } else { tg_cos_idx idx2; }
                local vv = tg_sin_idx;
                if $kind == K.Cos { vv = tg_cos_idx; }
                if idx2 == 0 and $kind == K.Sin { tg_num 0, 1; tg_special = tg_num; }
                elif vv == 0 { tg_num 0, 1; tg_special = tg_num; }
                elif sign < 0 {
                    mk_num -1, 1; mk_mul mk_num, vv; tg_special = mk_mul;
                } else { tg_special = vv; }
            }
        }
    }
}

list tna_stk;
list tna_terms;

# Negate one additive term; 0 when the term has no explicit negative factor.
func tg_neg_term(t) {
    if nd_kind[$t] == K.Num and nd_num[$t] < 0 {
        mk_num -nd_num[$t], nd_den[$t];
        return mk_num;
    }
    if nd_kind[$t] == K.Mul {
        local a = nd_a[$t];
        local b = nd_b[$t];
        if nd_kind[a] == K.Num and nd_num[a] < 0 {
            mk_num -nd_num[a], nd_den[a];
            local cn = mk_num;
            mk_mul cn, b;
            return mk_mul;
        }
        if nd_kind[b] == K.Num and nd_num[b] < 0 {
            mk_num -nd_num[b], nd_den[b];
            local cn2 = mk_num;
            mk_mul cn2, a;
            return mk_mul;
        }
    }
    return 0;
}

proc tg_neg_arg arg {
    tg_neg_arg = 0;
    if nd_kind[$arg] == K.Num and nd_num[$arg] < 0 {
        mk_num -nd_num[$arg], nd_den[$arg];
        tg_neg_arg = mk_num;
    } elif nd_kind[$arg] == K.Mul {
        local a = nd_a[$arg];
        local b = nd_b[$arg];
        if nd_kind[a] == K.Num and nd_num[a] < 0 {
            mk_num -nd_num[a], nd_den[a];
            mk_mul mk_num, b;
            tg_neg_arg = mk_mul;
        } elif nd_kind[b] == K.Num and nd_num[b] < 0 {
            mk_num -nd_num[b], nd_den[b];
            mk_mul mk_num, a;
            tg_neg_arg = mk_mul;
        }
    } elif nd_kind[$arg] == K.Add {
        # -x-1 -> x+1: only when every additive term has a negative factor.
        delete tna_stk;
        delete tna_terms;
        local sp = 1;
        add $arg to tna_stk;
        until sp == 0 {
            local n = tna_stk[sp];
            sp--;
            if nd_kind[n] == K.Add {
                sp++;
                if sp > length(tna_stk) { add nd_b[n] to tna_stk; } else { tna_stk[sp] = nd_b[n]; }
                sp++;
                if sp > length(tna_stk) { add nd_a[n] to tna_stk; } else { tna_stk[sp] = nd_a[n]; }
            } else {
                add n to tna_terms;
            }
        }
        local acc = 0;
        local i = 1;
        until i > length(tna_terms) {
            local nv = tg_neg_term(tna_terms[i]);
            if nv == 0 { return 0; }
            if acc == 0 { acc = nv; } else { mk_add acc, nv; acc = mk_add; }
            i++;
        }
        if acc != 0 { tg_neg_arg = acc; }
    }
}

var tg_shift_sign = 1;
list tg_terms;
list tg_stk2;

proc tg_pi_shift arg {
    tg_pi_shift = 0;
    tg_shift_sign = 1;
    if nd_kind[$arg] != K.Add {
        tg_pi_shift = 0;
    } else {
        delete tg_terms;
        delete tg_stk2;
        local sp = 0;
        sp++; add $arg to tg_stk2;
        until sp == 0 {
            local x = tg_stk2[sp];
            sp--;
            if nd_kind[x] == K.Add {
                sp++;
                if sp > length(tg_stk2) { add nd_b[x] to tg_stk2; } else { tg_stk2[sp] = nd_b[x]; }
                sp++;
                if sp > length(tg_stk2) { add nd_a[x] to tg_stk2; } else { tg_stk2[sp] = nd_a[x]; }
            } else {
                add x to tg_terms;
            }
        }
        local found = 0;
        local k = 0;
        local i = 1;
        until i > length(tg_terms) or found != 0 {
            tg_pi_coeff tg_terms[i];
            if tg_ok and tg_d == 1 {
                found = i;
                k = tg_n;
            }
            i++;
        }
        if found > 0 {
            delete tg_rest;
            i = 1;
            until i > length(tg_terms) {
                if i != found { add tg_terms[i] to tg_rest; }
                i++;
            }
            if length(tg_rest) == 0 {
                tg_pi_shift = 0;
            } else {
                local rest = tg_rest[1];
                i = 2;
                until i > length(tg_rest) {
                    mk_add rest, tg_rest[i];
                    rest = mk_add;
                    i++;
                }
                if abs(k) % 2 == 1 { tg_shift_sign = -1; }
                tg_pi_shift = rest;
            }
        }
    }
}

list tg_rest;


proc tg_sqrt_1m u {
    mk_num 1, 1;
    local one = mk_num;
    mk_pow $u, 2;
    local sq = mk_pow;
    mk_neg sq;
    local nsq = mk_neg;
    mk_add one, nsq;
    local inside = mk_add;
    mk_func K.Sqrt, inside;
    tg_sqrt_1m = mk_func;
}

proc tg_sqrt_1p u {
    mk_num 1, 1;
    local one = mk_num;
    mk_pow $u, 2;
    local sq = mk_pow;
    mk_add one, sq;
    local inside = mk_add;
    mk_func K.Sqrt, inside;
    tg_sqrt_1p = mk_func;
}

proc tg_div num, den {
    mk_pow $den, -1;
    local inv = mk_pow;
    mk_mul $num, inv;
    tg_div = mk_mul;
}

proc tg_compose kind, arg {
    local u = nd_a[$arg];
    local t = nd_kind[$arg];
    if t == K.Asin or t == K.Acos {
        if cx_needs(u) {
            new_func_raw $kind, $arg;
            tg_compose = new_func_raw;
            return 0;
        }
        pc_has_var u;
        if pc_has_var == false {
            local saved_err = err;
            err = "";
            eval_expr u;
            local ok = (err == "") and is_finite_num(eval_expr);
            local uv = eval_expr;
            err = saved_err;
            if ok {
                if abs(uv) > 1 {
                    mk_undef;
                    tg_compose = mk_undef;
                    return 0;
                }
            } else {
                new_func_raw $kind, $arg;
                tg_compose = new_func_raw;
                return 0;
            }
        } else {
            local in_dom = false;
            mk_num 1, 1;
            local one = mk_num;
            mk_pow u, 2;
            local u2 = mk_pow;
            mk_neg u2;
            local nu2 = mk_neg;
            mk_add one, nu2;
            local diff = mk_add;
            sign_of diff;
            if sign_of == 1 or sign_of == 2 {
                in_dom = true;
            } elif (nd_kind[u] == K.Sin or nd_kind[u] == K.Cos) and not cx_needs(nd_a[u]) {
                in_dom = true;
            }
            if in_dom == false {
                new_func_raw $kind, $arg;
                tg_compose = new_func_raw;
                return 0;
            }
        }
    } elif t == K.Atan {
        if cx_needs(u) {
            new_func_raw $kind, $arg;
            tg_compose = new_func_raw;
            return 0;
        }
    }
    if $kind == K.Sin {
        if t == K.Asin { tg_compose = u; }
        elif t == K.Acos { tg_sqrt_1m u; tg_compose = tg_sqrt_1m; }
        else { tg_sqrt_1p u; local root = tg_sqrt_1p; tg_div u, root; tg_compose = tg_div; }
    } elif $kind == K.Cos {
        if t == K.Asin { tg_sqrt_1m u; tg_compose = tg_sqrt_1m; }
        elif t == K.Acos { tg_compose = u; }
        else { tg_sqrt_1p u; local root = tg_sqrt_1p; mk_num 1, 1; tg_div mk_num, root; tg_compose = tg_div; }
    } else {
        if t == K.Asin {
            tg_sqrt_1m u;
            local root = tg_sqrt_1m;
            tg_div u, root;
            tg_compose = tg_div;
        } elif t == K.Acos {
            tg_sqrt_1m u;
            local root = tg_sqrt_1m;
            tg_div root, u;
            tg_compose = tg_div;
        } else { tg_compose = u; }
    }
}

proc tg_func kind, arg {
    if nd_kind[$arg] >= K.Asin and nd_kind[$arg] <= K.Atan {
        tg_compose $kind, $arg;
        tg_func = tg_compose;
    } elif nd_kind[$arg] == K.Num and nd_num[$arg] == 0 {
        if $kind == K.Sin or $kind == K.Tan { tg_num 0, 1; tg_func = tg_num; }
        else { tg_num 1, 1; tg_func = tg_num; }
    } else {
        tg_special $kind, $arg;
        if tg_special != 0 {
            tg_func = tg_special;
        } else {
            tg_neg_arg $arg;
            if tg_neg_arg != 0 {
                tg_func $kind, tg_neg_arg;
                local v = tg_func;
                if $kind == K.Cos or v == 0 { tg_func = v; }
                else { mk_num -1, 1; mk_mul mk_num, v; tg_func = mk_mul; }
            } else {
                tg_pi_shift $arg;
                if tg_pi_shift != 0 {
                    local sgn = tg_shift_sign;
                    tg_func $kind, tg_pi_shift;
                    local sv = tg_func;
                    if $kind == K.Tan or sv == 0 { tg_func = sv; }
                    elif sgn < 0 {
                        mk_num -1, 1; mk_mul mk_num, sv; tg_func = mk_mul;
                    } else { tg_func = sv; }
                } else {
                    new_func_raw $kind, $arg;
                    tg_func = new_func_raw;
                }
            }
        }
    }
}

proc tg_inverse kind, arg {
    tg_inverse = 0;
    if nd_kind[$arg] == K.Num {
        local n = nd_num[$arg];
        local d = nd_den[$arg];
        if $kind == K.Asin {
            if n == 0 { tg_num 0, 1; tg_inverse = tg_num; }
            elif n * 2 == d { mk_var "pi"; mk_num 1, 6; mk_mul mk_var, mk_num; tg_inverse = mk_mul; }
            elif n == d { mk_var "pi"; mk_num 1, 2; mk_mul mk_var, mk_num; tg_inverse = mk_mul; }
            elif n * 2 == -d { mk_var "pi"; mk_num -1, 6; mk_mul mk_var, mk_num; tg_inverse = mk_mul; }
            elif n == -d { mk_var "pi"; mk_num -1, 2; mk_mul mk_var, mk_num; tg_inverse = mk_mul; }
        } elif $kind == K.Acos {
            if n == d { tg_num 0, 1; tg_inverse = tg_num; }
            elif n == 0 { mk_var "pi"; mk_num 1, 2; mk_mul mk_var, mk_num; tg_inverse = mk_mul; }
            elif n * 2 == d { mk_var "pi"; mk_num 1, 3; mk_mul mk_var, mk_num; tg_inverse = mk_mul; }
            elif n == -d { mk_var "pi"; tg_inverse = mk_var; }
        } elif $kind == K.Atan {
            if n == 0 { tg_num 0, 1; tg_inverse = tg_num; }
            elif n == d { mk_var "pi"; mk_num 1, 4; mk_mul mk_var, mk_num; tg_inverse = mk_mul; }
            elif n == -d { mk_var "pi"; mk_num -1, 4; mk_mul mk_var, mk_num; tg_inverse = mk_mul; }
        }
    }
    if tg_inverse == 0 {
        tg_inv_exact $kind, $arg;
        if tg_inv_exact != 0 { tg_inverse = tg_inv_exact; }
    }
}

# ---- inverse trig: special values and odd/even symmetry -------------------
# Numeric arguments such as sqrt(3)/3 or sqrt(2)/2 are matched against the
# standard values of asin/acos/atan; exact AST forms are not required.
proc tg_pi_frac n, d {
    if $n == 0 {
        tg_num 0, 1;
        tg_pi_frac = tg_num;
    } else {
        mk_var "pi";
        local p = mk_var;
        mk_num $n, $d;
        mk_mul p, mk_num;
        tg_pi_frac = mk_mul;
    }
}

# Exact recognition of the standard inverse-trig arguments.  The value is
# extracted as (n/d)*sqrt(r); this covers 1/2, sqrt(2)/2, sqrt(3)/2,
# sqrt(3)/3 (=1/sqrt(3)) and their negatives without any floating comparison.
var tg_ex_n = 0;
var tg_ex_d = 1;
var tg_ex_r = 1;
var tg_ex_ok = false;

func tg_exact_parts(arg) {
    tg_ex_ok = false;
    tg_ex_n = 0;
    tg_ex_d = 1;
    tg_ex_r = 1;
    local k = nd_kind[$arg];
    if k == K.Num {
        tg_ex_n = nd_num[$arg];
        tg_ex_d = nd_den[$arg];
        tg_ex_ok = true;
        return true;
    }
    if k == K.Sqrt {
        local sq = nd_a[$arg];
        if nd_kind[sq] == K.Num and nd_den[sq] == 1 {
            tg_ex_n = 1;
            tg_ex_d = 1;
            tg_ex_r = nd_num[sq];
            tg_ex_ok = true;
            return true;
        }
        return false;
    }
    if k == K.Pow {
        local pb = nd_a[$arg];
        if nd_kind[pb] == K.Sqrt and nd_num[$arg] == -1 and nd_den[$arg] == 1 {
            local r1 = nd_a[pb];
            if nd_kind[r1] == K.Num and nd_den[r1] == 1 {
                tg_ex_n = 1;
                tg_ex_d = nd_num[r1];
                tg_ex_r = nd_num[r1];
                tg_ex_ok = true;
                return true;
            }
        }
        if nd_kind[pb] == K.Num and nd_num[$arg] == -1 and nd_den[$arg] == 2 and nd_den[pb] == 1 {
            local r2 = nd_num[pb];
            tg_ex_n = 1;
            tg_ex_d = r2;
            tg_ex_r = r2;
            tg_ex_ok = true;
            return true;
        }
        return false;
    }
    if k == K.PowE {
        local eb = nd_a[$arg];
        local ee = nd_b[$arg];
        if nd_kind[eb] == K.Num and nd_den[eb] == 1 and nd_kind[ee] == K.Num and nd_num[ee] == -1 and nd_den[ee] == 2 {
            local r6 = nd_num[eb];
            tg_ex_n = 1;
            tg_ex_d = r6;
            tg_ex_r = r6;
            tg_ex_ok = true;
            return true;
        }
        return false;
    }
    if k == K.Mul {
        local a = nd_a[$arg];
        local b = nd_b[$arg];
        local cn = 1;
        local cd = 1;
        local core = 0;
        if nd_kind[a] == K.Num {
            cn = nd_num[a];
            cd = nd_den[a];
            core = b;
        } elif nd_kind[b] == K.Num {
            cn = nd_num[b];
            cd = nd_den[b];
            core = a;
        } else {
            return false;
        }
        local ck = nd_kind[core];
        if ck == K.Sqrt {
            local r3 = nd_a[core];
            if nd_kind[r3] == K.Num and nd_den[r3] == 1 {
                tg_ex_n = cn;
                tg_ex_d = cd;
                tg_ex_r = nd_num[r3];
                tg_ex_ok = true;
                return true;
            }
        } elif ck == K.PowE {
            local qb2 = nd_a[core];
            local qe2 = nd_b[core];
            if nd_kind[qb2] == K.Num and nd_den[qb2] == 1 and nd_kind[qe2] == K.Num and nd_num[qe2] == -1 and nd_den[qe2] == 2 {
                local r7 = nd_num[qb2];
                tg_ex_n = cn;
                tg_ex_d = cd * r7;
                tg_ex_r = r7;
                tg_ex_ok = true;
                return true;
            }
        } elif ck == K.Pow {
            local qb = nd_a[core];
            if nd_kind[qb] == K.Sqrt and nd_num[core] == -1 and nd_den[core] == 1 {
                local r4 = nd_a[qb];
                if nd_kind[r4] == K.Num and nd_den[r4] == 1 {
                    tg_ex_n = cn;
                    tg_ex_d = cd * nd_num[r4];
                    tg_ex_r = nd_num[r4];
                    tg_ex_ok = true;
                    return true;
                }
            } elif nd_kind[qb] == K.Num and nd_num[core] == -1 and nd_den[core] == 2 and nd_den[qb] == 1 {
                local r5 = nd_num[qb];
                tg_ex_n = cn;
                tg_ex_d = cd * r5;
                tg_ex_r = r5;
                tg_ex_ok = true;
                return true;
            }
        }
    }
    return false;
}

# Compare an argument with the exact form sqrt(r) + c.
func tg_ex_sqrt_add(arg, r, c) {
    mk_num $r, 1;
    mk_func K.Sqrt, mk_num;
    local sr = mk_func;
    mk_num $c, 1;
    local cn = mk_num;
    mk_add sr, cn;
    local t = mk_add;
    return nd_sig[$arg] == nd_sig[t];
}

func tg_ex_sqrt_sub(arg, r, c) {
    mk_num $r, 1;
    mk_func K.Sqrt, mk_num;
    local sr = mk_func;
    mk_num $c, 1;
    local cn = mk_num;
    mk_neg cn;
    local nn = mk_neg;
    mk_add sr, nn;
    local t = mk_add;
    return nd_sig[$arg] == nd_sig[t];
}

# Compare an argument with the exact form c - sqrt(r).
func tg_ex_c_sub_sqrt(arg, r, c) {
    mk_num $r, 1;
    mk_func K.Sqrt, mk_num;
    local sr = mk_func;
    mk_num $c, 1;
    local cn = mk_num;
    mk_neg sr;
    local nn = mk_neg;
    mk_add cn, nn;
    local t = mk_add;
    return nd_sig[$arg] == nd_sig[t];
}

func tg_ex_is(n, d, r) {
    if tg_ex_ok == false { return false; }
    if tg_ex_r != $r { return false; }
    return tg_ex_n * $d == $n * tg_ex_d;
}

proc tg_inv_exact kind, arg {
    tg_inv_exact = 0;
    local has = tg_exact_parts($arg);
    if has and tg_ex_n == 0 {
        if $kind == K.Acos {
            tg_pi_frac 1, 2;
            tg_inv_exact = tg_pi_frac;
        } else {
            tg_num 0, 1;
            tg_inv_exact = tg_num;
        }
        return 0;
    }
    local n = 0;
    local d = 1;
    local hit = false;
    if $kind == K.Atan {
        if has {
            if tg_ex_is(1, 3, 3) { hit = true; n = 1; d = 6; }
            elif tg_ex_is(1, 1, 1) { hit = true; n = 1; d = 4; }
            elif tg_ex_is(1, 1, 3) { hit = true; n = 1; d = 3; }
            elif tg_ex_is(-1, 3, 3) { hit = true; n = -1; d = 6; }
            elif tg_ex_is(-1, 1, 1) { hit = true; n = -1; d = 4; }
            elif tg_ex_is(-1, 1, 3) { hit = true; n = -1; d = 3; }
        }
        if hit == false and tg_ex_sqrt_sub($arg, 2, 1) { hit = true; n = 1; d = 8; }
        if hit == false and tg_ex_sqrt_add($arg, 2, 1) { hit = true; n = 3; d = 8; }
        if hit == false and tg_ex_c_sub_sqrt($arg, 3, 2) { hit = true; n = 1; d = 12; }
        if hit == false and tg_ex_sqrt_add($arg, 3, 2) { hit = true; n = 5; d = 12; }
    } elif $kind == K.Asin {
        if tg_ex_is(1, 2, 1) { hit = true; n = 1; d = 6; }
        elif tg_ex_is(1, 2, 2) { hit = true; n = 1; d = 4; }
        elif tg_ex_is(1, 2, 3) { hit = true; n = 1; d = 3; }
        elif tg_ex_is(1, 1, 1) { hit = true; n = 1; d = 2; }
        elif tg_ex_is(-1, 2, 1) { hit = true; n = -1; d = 6; }
        elif tg_ex_is(-1, 2, 2) { hit = true; n = -1; d = 4; }
        elif tg_ex_is(-1, 2, 3) { hit = true; n = -1; d = 3; }
        elif tg_ex_is(-1, 1, 1) { hit = true; n = -1; d = 2; }
    } elif $kind == K.Acos {
        if tg_ex_is(1, 1, 1) { hit = true; n = 0; d = 1; }
        elif tg_ex_is(1, 2, 3) { hit = true; n = 1; d = 6; }
        elif tg_ex_is(1, 2, 2) { hit = true; n = 1; d = 4; }
        elif tg_ex_is(1, 2, 1) { hit = true; n = 1; d = 3; }
        elif tg_ex_is(-1, 2, 1) { hit = true; n = 2; d = 3; }
        elif tg_ex_is(-1, 2, 2) { hit = true; n = 3; d = 4; }
        elif tg_ex_is(-1, 2, 3) { hit = true; n = 5; d = 6; }
        elif tg_ex_is(-1, 1, 1) { hit = true; n = 1; d = 1; }
    }
    if hit == false { return 0; }
    tg_pi_frac n, d;
    tg_inv_exact = tg_pi_frac;
}

# Reduce an exact rational multiple of pi to the principal range of the
# inverse function and return the corresponding angle.
# Reduce an exact rational multiple of pi to the principal range of an
# inverse function.  The result is stored as tg_rn/tg_rd (units of pi).
var tg_rn = 0;
var tg_rd = 1;

proc tg_comp_frac kind, p, q {
    local rn = 0;
    local rd = $q;
    local r = 0;
    if $kind == K.Atan {
        r = $p % $q;
        if r < 0 { r += $q; }
        if 2 * r <= $q { rn = r; } else { rn = r - $q; }
    } elif $kind == K.Acos {
        r = $p % (2 * $q);
        if r < 0 { r += 2 * $q; }
        if r <= $q { rn = r; } else { rn = 2 * $q - r; }
    } else {
        r = $p % (2 * $q);
        if r < 0 { r += 2 * $q; }
        if 2 * r <= $q { rn = r; }
        elif 2 * r <= 3 * $q { rn = $q - r; }
        else { rn = r - 2 * $q; }
    }
    tg_rn = rn;
    tg_rd = rd;
}

# Inverse trig of a trig function whose argument is an exact multiple of pi.
# Besides f(g(u)) with f and g matching, the complementary pairs are reduced
# through sin(pi/2 - u) / cos(pi/2 - u):
#   asin(cos(u)) = asin(sin(pi/2 - u))
#   acos(sin(u)) = pi/2 - asin(sin(u))
func tg_inv_compose(kind, child, child_val) {
    local ch = $child;
    local neg = false;
    if nd_kind[ch] == K.Mul {
        local ma = nd_a[ch];
        local mb = nd_b[ch];
        if nd_kind[ma] == K.Num and nd_num[ma] == -1 and nd_den[ma] == 1 {
            ch = mb;
            neg = true;
        } elif nd_kind[mb] == K.Num and nd_num[mb] == -1 and nd_den[mb] == 1 {
            ch = ma;
            neg = true;
        }
    }
    local ck = nd_kind[ch];
    local okpair = false;
    if $kind == K.Asin and (ck == K.Sin or ck == K.Cos) {
        okpair = true;
    } elif $kind == K.Acos and (ck == K.Cos or ck == K.Sin) {
        okpair = true;
    } elif $kind == K.Atan and ck == K.Tan {
        okpair = true;
    }
    if okpair == false { return 0; }
    if $child_val == 0 or nd_kind[$child_val] == K.UN {
        return 0;
    }
    tg_pi_coeff nd_a[ch];
    if tg_ok == false { return 0; }
    local p = tg_n;
    local q = tg_d;
    if $kind == K.Asin {
        if ck == K.Sin {
            tg_comp_frac K.Asin, p, q;
        } else {
            tg_comp_frac K.Asin, q - 2 * p, 2 * q;
        }
    } elif $kind == K.Acos {
        if ck == K.Cos {
            tg_comp_frac K.Acos, p, q;
        } else {
            tg_comp_frac K.Asin, p, q;
            local r1 = tg_rn;
            local d1 = tg_rd;
            tg_rn = d1 - 2 * r1;
            tg_rd = 2 * d1;
        }
    } else {
        tg_comp_frac K.Atan, p, q;
    }
    if neg {
        if $kind == K.Acos {
            tg_pi_frac tg_rd - tg_rn, tg_rd;
        } else {
            tg_pi_frac 0 - tg_rn, tg_rd;
        }
        return tg_pi_frac;
    }
    tg_pi_frac tg_rn, tg_rd;
    return tg_pi_frac;
}

proc tg_rebuild n {
    local k = nd_kind[$n];
    if k == K.Add {
        mk_add tg_val[nd_a[$n]], tg_val[nd_b[$n]];
        tg_rebuild = mk_add;
    } elif k == K.Mul {
        mk_mul tg_val[nd_a[$n]], tg_val[nd_b[$n]];
        tg_rebuild = mk_mul;
    } elif k == K.Pow {
        mk_pow tg_val[nd_a[$n]], nd_num[$n];
        tg_rebuild = mk_pow;
    } elif k == K.PowE {
        mk_pow_expr tg_val[nd_a[$n]], tg_val[nd_b[$n]];
        tg_rebuild = mk_pow_expr;
    } elif k == K.Cmp {
        if tg_val[nd_a[$n]] == nd_a[$n] and tg_val[nd_b[$n]] == nd_b[$n] {
            tg_rebuild = $n;
        } else {
            mk_cmp_node tg_val[nd_a[$n]], tg_val[nd_b[$n]], nd_num[$n];
            tg_rebuild = mk_cmp_node;
        }
    } elif k == K.Sin or k == K.Cos or k == K.Tan {
        tg_func k, tg_val[nd_a[$n]];
        tg_rebuild = tg_func;
    } elif k == K.Asin or k == K.Acos or k == K.Atan {
        local a = tg_val[nd_a[$n]];
        local comp = tg_inv_compose(k, nd_a[$n], a);
        if comp != 0 {
            tg_rebuild = comp;
        } else {
        tg_inverse k, a;
        if tg_inverse != 0 {
            tg_rebuild = tg_inverse;
        } else {
            tg_neg_arg a;
            if tg_neg_arg != 0 {
                local pos = tg_neg_arg;
                tg_inverse k, pos;
                local inner = 0;
                if tg_inverse != 0 { inner = tg_inverse; }
                else { new_func_raw k, pos; inner = new_func_raw; }
                if k == K.Acos {
                    mk_var "pi";
                    local pv = mk_var;
                    mk_neg inner;
                    local ni = mk_neg;
                    mk_add pv, ni;
                    tg_rebuild = mk_add;
                } else {
                    mk_neg inner;
                    tg_rebuild = mk_neg;
                }
            } else {
                new_func_raw k, a;
                tg_rebuild = new_func_raw;
            }
        }
        }
    } elif k >= K.Sin and k <= K.Atan {
        new_func_raw k, tg_val[nd_a[$n]];
        tg_rebuild = new_func_raw;
    } elif k == K.Unknown {
        mk_genfunc nd_txt[$n], tg_val[nd_a[$n]];
        tg_rebuild = mk_genfunc;
    } else {
        tg_rebuild = $n;
    }
}

list tg_val;
list tg_stk_node;
list tg_stk_state;

proc trig_simplify root {
    if $root == 0 or err != "" {
        trig_simplify = 0;
        return 0;
    }
    delete tg_val;
    local i = 1;
    until i > node_count { add 0 to tg_val; i++; }
    delete tg_stk_node;
    delete tg_stk_state;
    local sp = 0;
    sp++;
    add $root to tg_stk_node;
    add 0 to tg_stk_state;
    until sp == 0 or err != "" {
        local n = tg_stk_node[sp];
        local st = tg_stk_state[sp];
        sp--;
        if st == 0 {
            sp++;
            if sp > length(tg_stk_node) { add n to tg_stk_node; add 1 to tg_stk_state; }
            else { tg_stk_node[sp] = n; tg_stk_state[sp] = 1; }
            local k = nd_kind[n];
            if k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp {
                sp++;
                if sp > length(tg_stk_node) { add nd_b[n] to tg_stk_node; add 0 to tg_stk_state; }
                else { tg_stk_node[sp] = nd_b[n]; tg_stk_state[sp] = 0; }
                sp++;
                if sp > length(tg_stk_node) { add nd_a[n] to tg_stk_node; add 0 to tg_stk_state; }
                else { tg_stk_node[sp] = nd_a[n]; tg_stk_state[sp] = 0; }
            } elif k == K.Pow {
                sp++;
                if sp > length(tg_stk_node) { add nd_a[n] to tg_stk_node; add 0 to tg_stk_state; }
                else { tg_stk_node[sp] = nd_a[n]; tg_stk_state[sp] = 0; }
            } elif (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
                sp++;
                if sp > length(tg_stk_node) { add nd_a[n] to tg_stk_node; add 0 to tg_stk_state; }
                else { tg_stk_node[sp] = nd_a[n]; tg_stk_state[sp] = 0; }
            }
        } else {
            tg_rebuild n;
            if err == "" { tg_val[n] = tg_rebuild; }
        }
    }
    if err != "" { trig_simplify = 0; } else { trig_simplify = tg_val[$root]; }
}
