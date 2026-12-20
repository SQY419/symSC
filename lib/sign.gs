# Exact sign analysis via explicit iterative 3-stack post-order state machine:
# 1 positive, 0 zero, 2 nonnegative, 3 nonpositive, -1 negative, 4 unknown.
# Internal state 5 denotes "may be complex" and is mapped to 4 at exit.

list sg_stk_node;
list sg_stk_state;
list sg_res_stk;
var sg_sp = 0;
var sg_rp = 0;

proc sg_reset {
    sg_sp = 0;
    sg_rp = 0;
    delete sg_stk_node;
    delete sg_stk_state;
    delete sg_res_stk;
}

proc sg_push id, st {
    sg_sp++;
    if sg_sp > length(sg_stk_node) {
        add $id to sg_stk_node;
        add $st to sg_stk_state;
    } else {
        sg_stk_node[sg_sp] = $id;
        sg_stk_state[sg_sp] = $st;
    }
}

proc sg_push_res v {
    sg_rp++;
    if sg_rp > length(sg_res_stk) {
        add $v to sg_res_stk;
    } else {
        sg_res_stk[sg_rp] = $v;
    }
}

func sg_arity(id) {
    if $id == 0 { return 0; }
    local k = nd_kind[$id];
    if (k == K.Add or k == K.Mul or k == K.PowE) and nd_a[$id] != 0 and nd_b[$id] != 0 {
        return 2;
    }
    if (k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Sgn or k == K.Unknown or k == K.Approx) and nd_a[$id] != 0 {
        return 1;
    }
    if k == K.Psi and nd_a[$id] != 0 and nd_b[$id] != 0 {
        return 2;
    }
    return 0;
}

func sg_bad_num(x) {
    return $x == "NaN" or $x == "Infinity" or $x == "-Infinity" or ($x != 0 and abs($x) / 10 == abs($x));
}

func sg_big_sign(id) {
    local t = bi_norm(nd_txt[$id]);
    if t == "" { return 4; }
    if t == "0" { return 0; }
    if t[1] == "-" { return -1; }
    return 1;
}

func sg_add_sign(sa, sb) {
    if $sa == 5 or $sb == 5 { return 5; }
    if $sa == 4 or $sb == 4 { return 4; }
    if $sa == 0 { return $sb; }
    if $sb == 0 { return $sa; }
    if $sa == 1 {
        if $sb == 1 or $sb == 2 { return 1; }
        return 4;
    }
    if $sa == -1 {
        if $sb == -1 or $sb == 3 { return -1; }
        return 4;
    }
    if $sa == 2 {
        if $sb == 1 { return 1; }
        if $sb == 2 { return 2; }
        return 4;
    }
    if $sa == 3 {
        if $sb == -1 { return -1; }
        if $sb == 3 { return 3; }
        return 4;
    }
    return 4;
}

func sg_mul_sign(sa, sb) {
    if $sa == 5 or $sb == 5 { return 5; }
    if $sa == 0 or $sb == 0 { return 0; }
    if $sa == 4 or $sb == 4 { return 4; }
    local na = ($sa == -1 or $sa == 3);
    local nb = ($sb == -1 or $sb == 3);
    local wa = ($sa == 2 or $sa == 3);
    local wb = ($sb == 2 or $sb == 3);
    if wa or wb {
        if na != nb { return 3; }
        return 2;
    }
    if na != nb { return -1; }
    return 1;
}

func sg_trig_offset_sign(c_node) {
    if $c_node == 0 { return 4; }
    local ck = nd_kind[$c_node];
    if ck == K.Num {
        local c = nd_num[$c_node] / nd_den[$c_node];
        if c > 1 { return 1; }
        if c == 1 { return 2; }
        if c < -1 { return -1; }
        if c == -1 { return 3; }
        return 4;
    }
    if ck == K.Float {
        local c = nd_num[$c_node];
        if sg_bad_num(c) { return 4; }
        if c > 1 { return 1; }
        if c == 1 { return 2; }
        if c < -1 { return -1; }
        if c == -1 { return 3; }
        return 4;
    }
    if ck == K.Pi or ck == K.E or ck == K.EulerGamma {
        return 1;
    }
    if ck == K.Inf {
        if nd_num[$c_node] < 0 { return -1; }
        return 1;
    }
    if ck == K.Big or (ck == K.Var and is_big($c_node)) {
        local t = bi_norm(nd_txt[$c_node]);
        if t == "" or t == "0" or t == "1" or t == "-1" { return 4; }
        if t[1] == "-" { return -1; }
        return 1;
    }
    if ck == K.BigFloat {
        local m = nd_num[$c_node];
        if sg_bad_num(m) or m == 0 { return 4; }
        if nd_den[$c_node] > 0 {
            if m > 0 { return 1; }
            return -1;
        }
        if nd_den[$c_node] == 0 {
            if m > 1 { return 1; }
            if m == 1 { return 2; }
            if m < -1 { return -1; }
            if m == -1 { return 3; }
        }
        return 4;
    }
    return 4;
}

func sg_is_out_of_unit(c) {
    if $c == 0 { return false; }
    local ck = nd_kind[$c];
    if ck == K.Num {
        return abs(nd_num[$c]) > nd_den[$c];
    }
    if ck == K.Float {
        local v = nd_num[$c];
        if sg_bad_num(v) { return true; }
        return abs(v) > 1;
    }
    if ck == K.Pi or ck == K.E or ck == K.EulerGamma or ck == K.Inf {
        return true;
    }
    if ck == K.Big or (ck == K.Var and is_big($c)) {
        local t = bi_norm(nd_txt[$c]);
        return t != "0" and t != "1" and t != "-1";
    }
    if ck == K.BigFloat {
        local m = nd_num[$c];
        if sg_bad_num(m) { return true; }
        if nd_den[$c] > 0 and m != 0 { return true; }
        if nd_den[$c] == 0 and abs(m) > 1 { return true; }
        return false;
    }
    return false;
}

func sg_pow_int_sign(cs, e) {
    if $cs == 5 { return 5; }
    if $e == 0 {
        if $cs == 0 or $cs == 4 { return 4; }
        return 1;
    }
    if $e % 2 == 0 {
        if $cs == 0 {
            if $e > 0 { return 0; }
            return 4;
        }
        if $cs == 1 or $cs == -1 { return 1; }
        return 2;
    }
    if $cs == 0 and $e < 0 { return 4; }
    return $cs;
}

func sg_in_unit_real(c) {
    if $c == 0 { return false; }
    local ck = nd_kind[$c];
    if ck == K.Num { return abs(nd_num[$c]) <= nd_den[$c]; }
    if ck == K.Float {
        local v = nd_num[$c];
        return not sg_bad_num(v) and abs(v) <= 1;
    }
    if ck == K.BigFloat {
        local m = nd_num[$c];
        if sg_bad_num(m) { return false; }
        if nd_den[$c] < 0 or m == 0 { return true; }
        if nd_den[$c] == 0 and abs(m) <= 1 { return true; }
        return false;
    }
    if ck == K.Sin or ck == K.Cos {
        return true;
    }
    return false;
}

var sign_is_complex = false;

proc sign_of n {
    sg_reset;
    sign_is_complex = false;
    if $n == 0 {
        sign_of = 4;
    } else {
        local had_err = (err != "");
        local abort = false;
        sg_push $n, 0;
        until sg_sp == 0 or abort or (not had_err and err != "") {
            local cur = sg_stk_node[sg_sp];
            local st = sg_stk_state[sg_sp];
            sg_sp--;
            if cur == 0 {
                sg_push_res 4;
            } elif st == 0 {
                local ar = sg_arity(cur);
                sg_push cur, 1;
                if ar == 2 {
                    sg_push nd_b[cur], 0;
                    sg_push nd_a[cur], 0;
                } elif ar == 1 {
                    sg_push nd_a[cur], 0;
                }
            } else {
                local k = nd_kind[cur];
                local ar = sg_arity(cur);
                local res = 4;
                if sg_rp < ar {
                    abort = true;
                } elif ar == 2 {
                    local sb = sg_res_stk[sg_rp];
                    sg_rp--;
                    local sa = sg_res_stk[sg_rp];
                    sg_rp--;
                    if k == K.Add {
                        if sa == 5 or sb == 5 {
                            res = 5;
                        } elif sa != 4 and sb != 4 {
                            res = sg_add_sign(sa, sb);
                        } elif (nd_kind[nd_a[cur]] == K.Sin or nd_kind[nd_a[cur]] == K.Cos) and sa == 4 {
                            res = sg_trig_offset_sign(nd_b[cur]);
                        } elif (nd_kind[nd_b[cur]] == K.Sin or nd_kind[nd_b[cur]] == K.Cos) and sb == 4 {
                            res = sg_trig_offset_sign(nd_a[cur]);
                        } else {
                            res = 4;
                        }
                        if res == 4 and as_cnt > 0 {
                            res = as_linear_sign(cur);
                        }
                    } elif k == K.Mul {
                        res = sg_mul_sign(sa, sb);
                    } elif k == K.PowE {
                        local bn = nd_a[cur];
                        local en = nd_b[cur];
                        if sa == 5 or sb == 5 {
                            res = 5;
                        } elif nd_kind[en] == K.Num and nd_den[en] == 1 {
                            res = sg_pow_int_sign(sa, nd_num[en]);
                        } elif as_cnt > 0 and as_int_parity(en) >= 2 {
                            local ep = as_int_parity(en);
                            if ep == 2 {
                                res = sg_pow_int_sign(sa, 2);
                            } else {
                                res = sg_pow_int_sign(sa, 3);
                            }
                        } elif sa == 1 {
                            res = 1;
                        } elif sa == 2 {
                            if sb == 1 { res = 2; } else { res = 4; }
                        } elif sa == 0 {
                            if sb == 1 { res = 0; } else { res = 4; }
                        } elif sa == -1 or sa == 3 {
                            res = 5;
                        } else {
                            res = 4;
                        }
                    }
                } elif ar == 1 {
                    local cs = sg_res_stk[sg_rp];
                    sg_rp--;
                    if k == K.Sqrt {
                        if cs == 5 or cs == -1 or cs == 3 or cs == 4 {
                            res = 5;
                        } elif cs == 0 {
                            res = 0;
                        } elif cs == 1 {
                            res = 1;
                        } else {
                            res = 2;
                        }
                    } elif k == K.Abs {
                        if nd_kind[nd_a[cur]] == K.UN {
                            res = 4;
                        } elif cs == 0 {
                            res = 0;
                        } else {
                            res = 2;
                        }
                    } elif k == K.Exp {
                        if cs == 5 { res = 5; } else { res = 1; }
                    } elif k == K.Ln or k == K.Log {
                        if cs != 1 {
                            res = 5;
                        } else {
                            local la = nd_a[cur];
                            local lak = nd_kind[la];
                            if lak == K.Num {
                                if nd_num[la] > nd_den[la] { res = 1; }
                                elif nd_num[la] < nd_den[la] { res = -1; }
                                else { res = 0; }
                            } elif lak == K.Float and not sg_bad_num(nd_num[la]) {
                                if nd_num[la] > 1 { res = 1; }
                                elif nd_num[la] < 1 { res = -1; }
                                else { res = 0; }
                            } elif lak == K.Pi or lak == K.E or lak == K.EulerGamma {
                                res = 1;
                            } elif as_cnt > 0 {
                                res = as_cmp_one_sign(la);
                            } else {
                                res = 4;
                            }
                        }
                    } elif k == K.Asin or k == K.Acos {
                        if cs == 5 {
                            res = 5;
                        } elif cs == 0 or sg_in_unit_real(nd_a[cur]) {
                            res = 4;
                        } else {
                            res = 5;
                        }
                    } elif k == K.Atan {
                        if cs == 5 { res = 5; }
                        elif cs == 1 or cs == -1 or cs == 0 { res = cs; }
                        else { res = 4; }
                    } elif k == K.Sin or k == K.Cos or k == K.Tan {
                        if cs == 5 { res = 5; } else { res = 4; }
                    } elif k == K.Sgn {
                        if cs == 5 { res = 5; } else { res = cs; }
                    } elif k == K.Approx {
                        res = cs;
                    } elif k == K.Unknown {
                        local nm = nd_txt[cur];
                        if nm != "re" and nm != "im" and nm != "arg" and cs == 5 {
                            res = 5;
                        } elif nm == "cosh" {
                            res = 1;
                        } elif nm == "sinh" or nm == "tanh" or nm == "asinh" {
                            res = cs;
                        } elif nm == "acosh" {
                            if as_cnt > 0 {
                                local acs = as_cmp_one_sign(nd_a[cur]);
                                if acs == 1 { res = 1; }
                                elif acs == 2 or acs == 0 { res = 2; }
                                else { res = 5; }
                            } else {
                                res = 5;
                            }
                        } elif nm == "atanh" {
                            if cs == 0 { res = 0; }
                            elif sg_in_unit_real(nd_a[cur]) and not sg_is_out_of_unit(nd_a[cur]) and nd_sig[nd_a[cur]] != "N1/1" and nd_sig[nd_a[cur]] != "N-1/1" {
                                res = cs;
                            } elif as_cnt > 0 and as_in_open_unit(nd_a[cur]) {
                                res = cs;
                            } else {
                                res = 5;
                            }
                        } elif nm == "factorial" and as_cnt > 0 and as_int_nonneg(nd_a[cur]) {
                            res = 1;
                        } else {
                            res = 4;
                        }
                    } elif k == K.Pow {
                        if cs == 5 {
                            res = 5;
                        } elif nd_den[cur] == 1 {
                            res = sg_pow_int_sign(cs, nd_num[cur]);
                        } elif cs == 1 {
                            res = 1;
                        } elif cs == 2 {
                            if nd_num[cur] > 0 { res = 2; } else { res = 4; }
                        } elif cs == 0 {
                            if nd_num[cur] > 0 { res = 0; } else { res = 4; }
                        } else {
                            res = 5;
                        }
                    }
                } else {
                    if k == K.Num {
                        if nd_num[cur] > 0 { res = 1; }
                        elif nd_num[cur] < 0 { res = -1; }
                        else { res = 0; }
                    } elif k == K.Float {
                        local fv = nd_num[cur];
                        if sg_bad_num(fv) { res = 4; }
                        elif fv > 0 { res = 1; }
                        elif fv < 0 { res = -1; }
                        else { res = 0; }
                    } elif k == K.Big {
                        res = sg_big_sign(cur);
                    } elif k == K.BigFloat {
                        local m = nd_num[cur];
                        if sg_bad_num(m) { res = 4; }
                        elif m > 0 { res = 1; }
                        elif m < 0 { res = -1; }
                        else { res = 0; }
                    } elif k == K.Pi or k == K.E or k == K.EulerGamma {
                        res = 1;
                    } elif k == K.Inf {
                        if nd_num[cur] < 0 { res = -1; } else { res = 1; }
                    } elif k == K.I {
                        res = 5;
                    } elif k == K.Var {
                        if is_big(cur) {
                            res = sg_big_sign(cur);
                        } elif as_cnt > 0 {
                            res = as_var_sign(nd_txt[cur]);
                        } else {
                            res = 4;
                        }
                    } else {
                        res = 4;
                    }
                }
                if not abort {
                    sg_push_res res;
                }
            }
        }
        if abort or (not had_err and err != "") or sg_rp != 1 {
            sign_of = 4;
        } else {
            local out = sg_res_stk[1];
            sign_is_complex = (out == 5);
            if out == 5 { out = 4; }
            sign_of = out;
        }
        sg_reset;
    }
}
