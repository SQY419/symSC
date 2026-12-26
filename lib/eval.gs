list ev_done;
list ev_val;
var ev_gen = 0;
var ev_arena_gen = -1;
list ev_stk_node;
list ev_stk_state;
var ev_sp = 0;
var ev_strict_underflow = false;

list env_name;
list env_val;
var env_count = 0;

var env_v = 0;
var env_ok = false;

proc env_clear {
    delete env_name;
    delete env_val;
    env_count = 0;
}

proc env_set name, value {
    local nm = norm_ident($name);
    local i = 1;
    local found = 0;
    until i > env_count {
        if env_name[i] == nm {
            found = i;
            i = env_count + 1;
        } else {
            i++;
        }
    }
    if found > 0 {
        env_val[found] = $value;
    } else {
        env_count++;
        add nm to env_name;
        add $value to env_val;
    }
}

proc env_lookup name {
    env_ok = false;
    env_v = 0;
    local i = 1;
    until i > env_count or env_ok {
        if env_name[i] == $name {
            env_v = env_val[i];
            env_ok = true;
        } else {
            i++;
        }
    }
    if env_ok == false {
        set_err "未赋值变量 " & $name;
    }
}

proc ev_push id, state {
    ev_sp++;
    if ev_sp > length(ev_stk_node) {
        add $id to ev_stk_node;
        add $state to ev_stk_state;
    } else {
        ev_stk_node[ev_sp] = $id;
        ev_stk_state[ev_sp] = $state;
    }
}

proc pow_value x, e {
    if not is_finite_num($x) {
        set_err "数值结果不是有限数";
        pow_value = 0;
    } elif not is_finite_num($e) {
        set_err "指数不是有限数";
        pow_value = 0;
    } elif $e < 0 and $x == 0 {
        set_err "零的负次幂无定义";
        pow_value = 0;
    } elif $e == 0 {
        pow_value = 1;
    } elif $x == 0 {
        pow_value = 0;
    } elif $x == 1 {
        pow_value = 1;
    } elif $x == -1 {
        if abs($e) % 2 == 0 { pow_value = 1; } else { pow_value = -1; }
    } else {
        local base = $x;
        if $e < 0 {
            base = 1 / $x;
            if not is_finite_num(base) or (ev_strict_underflow and base == 0) {
                set_err "数值结果不是有限数";
                pow_value = 0;
                return 0;
            }
        }
        local k = abs($e);
        local acc = 1;
        until k <= 0 or err != "" {
            if k % 2 == 1 {
                acc *= base;
                if not is_finite_num(acc) or (ev_strict_underflow and base != 0 and acc == 0) {
                    set_err "数值结果不是有限数";
                    acc = 0;
                }
            }
            k = floor(k / 2);
            if k > 0 and err == "" {
                base *= base;
                if not is_finite_num(base) or (ev_strict_underflow and base == 0) {
                    set_err "数值结果不是有限数";
                    acc = 0;
                } elif base == 1 {
                    k = 0;
                }
            }
        }
        if err != "" {
            pow_value = 0;
        } else {
            pow_value = acc;
        }
    }
}
proc pow_real_value x, e {
    if not is_finite_num($x) {
        set_err "数值结果不是有限数";
        pow_real_value = 0;
    } elif not is_finite_num($e) {
        set_err "指数不是有限数";
        pow_real_value = 0;
    } elif $e == round($e) {
        pow_value $x, $e;
        pow_real_value = pow_value;
    } elif $x > 0 {
        local v = antiln(ln($x) * $e);
        if not is_finite_num(v) or (ev_strict_underflow and v == 0) {
            set_err "数值结果不是有限数";
            pow_real_value = 0;
        } else {
            pow_real_value = v;
        }
    } elif $x == 0 {
        if $e > 0 {
            pow_real_value = 0;
        } else {
            set_err "零的负次幂无定义";
            pow_real_value = 0;
        }
    } else {
        set_err "负数的非整数次幂需要复数";
        pow_real_value = 0;
    }
}

proc eval_func kind, x {
    local v = 0;
    local sx = $x & "";
    if sx == "NaN" or sx == "" {
        set_err "数值结果不是有限数";
        eval_func = 0;
        return 0;
    }
    local inf = ($x == "Infinity" or $x == "-Infinity");
    if inf {
        if $kind == K.Asin {
            set_err "asin 的定义域错误";
        } elif $kind == K.Acos {
            set_err "acos 的定义域错误";
        } elif ($kind == K.Ln or $kind == K.Log) and $x == "-Infinity" {
            if $kind == K.Ln { set_err "ln 的定义域错误"; } else { set_err "log 的定义域错误"; }
        } elif $kind == K.Sqrt and $x == "-Infinity" {
            set_err "sqrt 的定义域错误";
        } else {
            set_err "数值结果不是有限数";
        }
        eval_func = 0;
        return 0;
    }
    if $kind == K.Sin {
        v = sin($x * 57.29577951308232);
    } elif $kind == K.Cos {
        v = cos($x * 57.29577951308232);
    } elif $kind == K.Tan {
        v = tan($x * 57.29577951308232);
    } elif $kind == K.Exp {
        v = antiln($x);
    } elif $kind == K.Ln {
        if $x <= 0 {
            set_err "ln 的定义域错误";
        } else {
            v = ln($x);
        }
    } elif $kind == K.Log {
        if $x <= 0 {
            set_err "log 的定义域错误";
        } else {
            v = log($x);
        }
    } elif $kind == K.Sqrt {
        if $x < 0 {
            set_err "sqrt 的定义域错误";
        } else {
            v = sqrt($x);
        }
    } elif $kind == K.Abs {
        v = abs($x);
    } elif $kind == K.Asin {
        if abs($x) > 1 {
            set_err "asin 的定义域错误";
        } else {
            v = asin($x) / 57.29577951308232;
        }
    } elif $kind == K.Acos {
        if abs($x) > 1 {
            set_err "acos 的定义域错误";
        } else {
            v = acos($x) / 57.29577951308232;
        }
    } elif $kind == K.Atan {
        v = atan($x) / 57.29577951308232;
    }
    if err != "" {
        eval_func = 0;
    } elif not is_finite_num(v) or (ev_strict_underflow and $kind == K.Exp and v == 0) {
        if $kind == K.Tan {
            set_err "数值不是有限数";
        } else {
            set_err "数值结果不是有限数";
        }
        eval_func = 0;
    } else {
        eval_func = v;
    }
}

proc eval_expr root {
    if $root == 0 or err != "" {
        eval_expr = 0;
    } else {
        if ev_arena_gen != arena_gen or ev_gen >= 1000000000 {
            delete ev_done;
            delete ev_val;
            ev_gen = 0;
            ev_arena_gen = arena_gen;
        }
        ev_gen++;
        until length(ev_done) >= node_count {
            add 0 to ev_done;
            add 0 to ev_val;
        }
        ev_sp = 0;
        ev_push $root, 0;
        until ev_sp == 0 or err != "" {
            local n = ev_stk_node[ev_sp];
            local st = ev_stk_state[ev_sp];
            ev_sp--;
            if st == 0 {
                if ev_done[n] != ev_gen {
                    ev_push n, 1;
                    if nd_kind[n] == K.Add or nd_kind[n] == K.Mul {
                        ev_push nd_b[n], 0;
                        ev_push nd_a[n], 0;
                    } elif nd_kind[n] == K.Pow {
                        ev_push nd_a[n], 0;
                    } elif nd_kind[n] == K.PowE {
                        ev_push nd_b[n], 0;
                        ev_push nd_a[n], 0;
                    } elif (nd_kind[n] >= K.Sin and nd_kind[n] <= K.Atan) or nd_kind[n] == K.Sgn or (nd_kind[n] == K.Unknown and is_known_specfunc(nd_txt[n])) {
                        ev_push nd_a[n], 0;
                    } elif nd_kind[n] == K.Psi {
                        ev_push nd_b[n], 0;
                        ev_push nd_a[n], 0;
                    }
                }
            } else {
                if ev_done[n] != ev_gen {
                    local k = nd_kind[n];
                    local v = 0;
                    if k == K.Num {
                        v = nd_num[n] / nd_den[n];
                    } elif k == K.Float {
                        v = nd_num[n];
                        if not is_finite_num(v) { set_err "数值不是有限数"; v = 0; }
                    } elif k == K.Big {
                        v = nd_txt[n] + 0;
                        if not is_finite_num(v) { set_err "数值结果不是有限数"; v = 0; }
                    } elif k == K.BigFloat {
                        v = nd_num[n] * antiln(nd_den[n] * ln(10));
                        if not is_finite_num(v) or (ev_strict_underflow and nd_num[n] != 0 and v == 0) { set_err "数值结果不是有限数"; v = 0; }
                    } elif k == K.Inf {
                        v = nd_num[n] * 1000000000000000000;
                    } elif k == K.Var {
                        if is_big(n) {
                            v = nd_txt[n] + 0;
                            if not is_finite_num(v) { set_err "数值结果不是有限数"; v = 0; }
                        } else {
                            env_lookup nd_txt[n];
                            if env_ok {
                                v = env_v;
                                if not is_finite_num(v) { set_err "数值不是有限数"; v = 0; }
                            }
                        }
                    } elif k == K.Bool {
                        v = nd_num[n];
                    } elif k == K.Nil {
                        v = 0;
                    } elif k == K.UN {
                        set_err "数值不是有限数";
                    } elif k == K.I {
                        set_err "无法对复数直接求值";
                    } elif k == K.Pi {
                        v = 3.141592653589793;
                    } elif k == K.E {
                        v = 2.718281828459045;
                    } elif k == K.EulerGamma {
                        v = 0.5772156649015329;
                    } elif k == K.RootOf {
                        if nd_num[n] > nd_den[n] {
                            set_err "无法对复数直接求值";
                        } else {
                            v = ro_eval_real_float(n);
                            if err == "" and not is_finite_num(v) { set_err "数值结果不是有限数"; v = 0; }
                        }
                    } elif k == K.Add {
                        v = ev_val[nd_a[n]] + ev_val[nd_b[n]];
                        if not is_finite_num(v) { set_err "数值结果不是有限数"; v = 0; }
                    } elif k == K.Mul {
                        v = ev_val[nd_a[n]] * ev_val[nd_b[n]];
                        if not is_finite_num(v) or (ev_strict_underflow and ev_val[nd_a[n]] != 0 and ev_val[nd_b[n]] != 0 and v == 0) { set_err "数值结果不是有限数"; v = 0; }
                    } elif k == K.Pow {
                        pow_value ev_val[nd_a[n]], nd_num[n];
                        v = pow_value;
                    } elif k == K.PowE {
                        pow_real_value ev_val[nd_a[n]], ev_val[nd_b[n]];
                        v = pow_real_value;
                    } elif k == K.Sgn {
                        local xv = ev_val[nd_a[n]];
                        if xv > 0 { v = 1; } elif xv < 0 { v = -1; } else { v = 0; }
                    } elif k == K.Psi {
                        psi_domain_undef = false;
                        v = specfunc_psi_float(ev_val[nd_a[n]], ev_val[nd_b[n]]);
                        if psi_domain_undef {
                            set_err "Psi 的定义域错误";
                        }
                    } elif k == K.Unknown {
                        if is_known_specfunc(nd_txt[n]) {
                            v = specfunc_eval_float(nd_txt[n], ev_val[nd_a[n]]);
                        } else {
                            set_err "未知函数 " & nd_txt[n];
                        }
                    } else {
                        eval_func k, ev_val[nd_a[n]];
                        v = eval_func;
                    }
                    if err == "" {
                        ev_val[n] = v;
                        ev_done[n] = ev_gen;
                    }
                }
            }
        }
        if err != "" {
            eval_expr = 0;
        } else {
            eval_expr = ev_val[$root];
        }
    }
}
