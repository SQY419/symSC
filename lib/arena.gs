func new_node(kind, a, b, num, den, txt) {
    if node_count >= MAX_NODES {
        set_err "表达式过大";
        return 0;
    }
    node_count++;
    if $kind == K.Big { arena_has_big = true; }
    elif $kind == K.BigFloat { arena_has_bf = true; }
    elif $kind == K.Float { arena_has_flt = true; }
    elif $kind == K.I { arena_has_i = true; }
    elif ($kind >= K.Sin and $kind <= K.Tan) or ($kind >= K.Asin and $kind <= K.Atan) { arena_has_trig = true; }
    add $kind to nd_kind;
    add $a to nd_a;
    add $b to nd_b;
    add $num to nd_num;
    add $den to nd_den;
    add $txt to nd_txt;
    add "" to nd_sig;
    add 0 to nd_deg;
    return node_count;
}

list bound_vars;
list ahf_stk;

proc bound_push name {
    add norm_ident($name) to bound_vars;
}

proc bound_pop {
    if length(bound_vars) > 0 {
        delete bound_vars[length(bound_vars)];
    }
}

func is_bound_var(name) {
    local nm = norm_ident($name);
    local i = length(bound_vars);
    until i < 1 {
        if bound_vars[i] == nm { return true; }
        i--;
    }
    return false;
}

var arena_gen = 0;
var arena_has_big = false;
var arena_has_bf = false;
var arena_has_flt = false;
var arena_has_i = false;
var arena_has_trig = false;

proc reset_nodes {
    arena_gen++;
    arena_has_big = false;
    arena_has_bf = false;
    arena_has_flt = false;
    arena_has_i = false;
    arena_has_trig = false;
    delete bound_vars;
    delete ro_pn;
    delete ro_pd;
    delete ro_pbase;
    delete ro_plen;
    delete ro_arg_stk;
    delete ct_elems;
    delete nd_kind;
    delete nd_a;
    delete nd_b;
    delete nd_num;
    delete nd_den;
    delete nd_txt;
    delete nd_sig;
    delete nd_deg;
    add 0 to nd_kind;
    add 0 to nd_a;
    add 0 to nd_b;
    add 0 to nd_num;
    add 1 to nd_den;
    add "" to nd_txt;
    add "" to nd_sig;
    add 0 to nd_deg;
    node_count = 1;
}

proc mk_bigfloat text {
    local s = $text;
    local slen = length(s);
    if slen == 0 {
        set_err "数值格式错误";
        mk_bigfloat = 0;
    } else {
        local ep = 0;
        local i = 1;
        until i > slen {
            if s[i] == "e" or s[i] == "E" { ep = i; i = slen + 1; }
            else { i++; }
        }
        local mant = s;
        local ex_str = "0";
        local ex = 0;
        local ok = true;
        if ep > 0 {
            mant = substr(s, 1, ep - 1);
            local es = substr(s, ep + 1, slen);
            local elen = length(es);
            local sg = 1;
            local p = 1;
            if elen > 0 and (es[1] == "+" or es[1] == "-") {
                if es[1] == "-" { sg = 0 - 1; }
                p = 2;
            }
            if p > elen {
                set_err "数值指数格式错误";
                ok = false;
            } else {
                local pi = p;
                until pi > elen or ok == false {
                    if not is_digit_char(es[pi]) {
                        set_err "数值指数格式错误";
                        ok = false;
                    }
                    pi++;
                }
                if ok {
                    local es_norm = bi_norm(substr(es, p, elen));
                    if not unlimited_mode and length(es_norm) > MAX_OUTPUT {
                        set_err "数值指数溢出";
                        ok = false;
                    } else {
                        if es_norm == "0" {
                            ex_str = "0";
                        } elif sg < 0 {
                            ex_str = "-" & es_norm;
                        } else {
                            ex_str = es_norm;
                        }
                        ex = ex_str + 0;
                    }
                }
            }
        }
        if ok {
            local neg = false;
            local p = 1;
            local mlen = length(mant);
            if mlen > 0 and mant[1] == "-" { neg = true; p = 2; }
            elif mlen > 0 and mant[1] == "+" { p = 2; }
            local m = 0;
            local sig = 0;
            local ex_adj = 0;
            local dot = false;
            local has_dig = false;
            until p > mlen or ok == false {
                local c = mant[p];
                if c == "." {
                    if dot {
                        set_err "数值格式错误";
                        ok = false;
                    } else {
                        dot = true;
                    }
                } elif is_digit_char(c) {
                    has_dig = true;
                    local d = digit_value(c);
                    if sig == 0 {
                        if d == 0 {
                            if dot { ex_adj--; }
                        } else {
                            m = d;
                            sig = 1;
                            if dot { ex_adj--; }
                        }
                    } else {
                        if not dot { ex_adj++; }
                        if sig < 17 {
                            m = m * 10 + d;
                            sig++;
                        }
                    }
                } else {
                    set_err "数值格式错误";
                    ok = false;
                }
                p++;
            }
            if ok and not has_dig {
                set_err "数值格式错误";
                ok = false;
            }
            if ok {
                if m == 0 {
                    ex = 0;
                } else {
                    local k = 1;
                    until k >= sig {
                        m = m / 10;
                        k++;
                    }
                    if neg { m = 0 - m; }
                    local dex = ex_adj;
                    local guard = 0;
                    until abs(m) < 10 or not is_finite_num(m) or guard > 32 {
                        m = m / 10;
                        dex++;
                        guard++;
                    }
                    guard = 0;
                    until abs(m) >= 1 or m == 0 or not is_finite_num(m) or guard > 32 {
                        m = m * 10;
                        dex--;
                        guard++;
                    }
                    if dex != 0 {
                        bi_add_str ex_str, int_str(dex);
                        ex_str = bi_norm(bi_add_str);
                    }
                    ex = ex_str + 0;
                    if not is_finite_num(m) {
                        set_err "数值超出表示范围";
                        ok = false;
                    }
                }
            }
        }
        if ok == false {
            mk_bigfloat = 0;
        } else {
            local txt = "";
            if m == 0 {
                txt = "0";
            } else {
                txt = fmt_dec(m) & "e" & big_exp_str(ex_str);
            }
            mk_bigfloat = new_node(K.BigFloat, 0, 0, m, ex, txt);
            if mk_bigfloat != 0 {
                nd_sig[mk_bigfloat] = "BF" & txt;
                nd_deg[mk_bigfloat] = 0;
            }
        }
    }
}

proc mk_num n, d {
    rat_norm $n, $d;
    if rok == false {
        mk_num = 0;
    } elif rn == 0 {
        mk_num = new_node(K.Num, 0, 0, 0, 1, "");
        if mk_num != 0 {
            nd_sig[mk_num] = "N0/1";
            nd_deg[mk_num] = 0;
        }
    } else {
        mk_num = new_node(K.Num, 0, 0, rn, rd, "");
        if mk_num != 0 {
            nd_sig[mk_num] = "N" & rat_str(rn, rd);
            nd_deg[mk_num] = 0;
        }
    }
}

proc mk_big text {
    local t = bi_norm($text);
    if is_safe_int_str(t) {
        mk_num (t + 0), 1;
        mk_big = mk_num;
        return 0;
    }
    mk_big = new_node(K.Big, 0, 0, 0, 1, t);
    if mk_big != 0 {
        nd_sig[mk_big] = "B" & nd_txt[mk_big];
        nd_deg[mk_big] = 0;
    }
}

proc mk_nil {
    mk_nil = new_node(K.Nil, 0, 0, 0, 1, "");
    if mk_nil != 0 {
        nd_sig[mk_nil] = "NIL";
        nd_deg[mk_nil] = 0;
    }
}

proc mk_bool v {
    local btxt = "False";
    local bnum = 0;
    if $v != 0 { btxt = "True"; bnum = 1; }
    local id = new_node(K.Bool, 0, 0, bnum, 1, btxt);
    if id != 0 {
        nd_sig[id] = "L" & bnum;
        nd_deg[id] = 0;
    }
    mk_bool = id;
}

# Booleans and nil take part in arithmetic as 1 / 0 / 0; outside arithmetic
# they keep their own identity (True / False / nil).
func num_coerce(id) {
    if $id == 0 { return $id; }
    local k = nd_kind[$id];
    if k == K.Bool { mk_num nd_num[$id], 1; return mk_num; }
    if k == K.Nil { mk_num 0, 1; return mk_num; }
    return $id;
}

func cmp_bi_signed(a, b) {
    local sa = bi_norm($a);
    local sb = bi_norm($b);
    if ("#" & sa) == ("#" & sb) { return 0; }
    local na = length(sa) > 0 and sa[1] == "-";
    local nb = length(sb) > 0 and sb[1] == "-";
    if na and not nb { return -1; }
    if not na and nb { return 1; }
    if na and nb {
        bi_cmp_abs_str substr(sa, 2, length(sa)), substr(sb, 2, length(sb));
        return 0 - bi_cmp_abs_str;
    }
    bi_cmp_abs_str sa, sb;
    return bi_cmp_abs_str;
}

var cmp_rn = "0";
var cmp_rd = "1";
var cmp_rok = false;

proc cmp_rat_extract id {
    cmp_rok = false;
    cmp_rn = "0";
    cmp_rd = "1";
    if $id != 0 {
        local k = nd_kind[$id];
        if k == K.Num {
            cmp_rn = "" & nd_num[$id];
            cmp_rd = "" & nd_den[$id];
            cmp_rok = true;
        } elif is_big($id) {
            cmp_rn = bi_norm(nd_txt[$id]);
            cmp_rd = "1";
            cmp_rok = true;
        } elif k == K.Pow and is_big(nd_a[$id]) {
            local e = nd_num[$id];
            if e >= 0 {
                bi_pow_str nd_txt[nd_a[$id]], e;
                cmp_rn = bi_pow_str;
                cmp_rd = "1";
                cmp_rok = true;
            } else {
                bi_pow_str nd_txt[nd_a[$id]], 0 - e;
                if bi_pow_str != "0" {
                    cmp_rn = "1";
                    cmp_rd = bi_pow_str;
                    cmp_rok = true;
                }
            }
        } elif is_bigfrac($id) {
            bigfrac_text $id;
            local bf = bigfrac_text;
            local sl = find_char(bf, "/");
            if sl > 0 {
                cmp_rn = substr(bf, 1, sl - 1);
                cmp_rd = substr(bf, sl + 1, length(bf));
            } else {
                cmp_rn = bf;
                cmp_rd = "1";
            }
            cmp_rn = bi_norm(cmp_rn);
            cmp_rd = bi_norm(cmp_rd);
            if cmp_rd != "0" {
                cmp_rok = true;
            }
        }
        if cmp_rok and length(cmp_rd) > 0 and cmp_rd[1] == "-" {
            bi_neg_str cmp_rn;
            cmp_rn = bi_neg_str;
            cmp_rd = substr(cmp_rd, 2, length(cmp_rd));
        }
    }
}

func arena_has_float(root) {
    if $root == 0 or (not arena_has_flt and not arena_has_bf) { return false; }
    local k = nd_kind[$root];
    if k == K.Float or k == K.BigFloat { return true; }
    if k == K.Num or k == K.Var or k == K.Big or k == K.Pi or k == K.E or k == K.EulerGamma or k == K.RootOf or k == K.I or k == K.Inf or k == K.Bool or k == K.Nil { return false; }
    local se = err;
    local r = vm_ineq(29, $root, 0);
    err = se;
    return r == 1;
}

func arena_may_be_complex(root) {
    if $root == 0 { return false; }
    local k = nd_kind[$root];
    if k == K.I { return true; }
    if k == K.RootOf { return nd_num[$root] > nd_den[$root]; }
    if k == K.Num or k == K.Var or k == K.Big or k == K.Float or k == K.BigFloat or k == K.Pi or k == K.E or k == K.EulerGamma or k == K.Inf or k == K.Bool or k == K.Nil { return false; }
    local sg_amc = nd_sig[$root];
    if not arena_has_i and not ("F" in sg_amc) and not ("G" in sg_amc) and not ("Q" in sg_amc) and not ("R" in sg_amc) { return false; }
    local se = err;
    local r = vm_ineq(29, $root, 1);
    if r == 0 and k == K.Unknown {
        local ut = "#" & nd_txt[$root];
        if ut == "#acosh" or ut == "#atanh" {
            r = vm_alg_run(74, 5, $root, 0);
        }
    }
    err = se;
    return r == 1;
}

list ro_err_stk;

func mk_rootof_raw(vec_id, k, r_real) {
    mk_num $k, 1;
    local kn = mk_num;
    if kn == 0 { return 0; }
    local id = new_node(K.RootOf, $vec_id, kn, $k, $r_real, "");
    if id != 0 {
        nd_sig[id] = "R(" & nd_sig[$vec_id] & "," & int_str($k) & ")";
        nd_deg[id] = 0;
    }
    return id;
}

func ro_has_bound_var(root) {
    if $root == 0 or length(bound_vars) == 0 { return false; }
    delete ahf_stk;
    add $root to ahf_stk;
    local sp = 1;
    until sp == 0 {
        local x = ahf_stk[sp];
        sp--;
        if x != 0 {
            local k = nd_kind[x];
            if k == K.Var and not is_big(x) and is_bound_var(nd_txt[x]) { return true; }
            if k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp or k == K.Psi {
                sp++; if sp > length(ahf_stk) { add nd_b[x] to ahf_stk; } else { ahf_stk[sp] = nd_b[x]; }
                sp++; if sp > length(ahf_stk) { add nd_a[x] to ahf_stk; } else { ahf_stk[sp] = nd_a[x]; }
            } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Unknown or k == K.Sgn or k == K.Approx {
                sp++; if sp > length(ahf_stk) { add nd_a[x] to ahf_stk; } else { ahf_stk[sp] = nd_a[x]; }
            } elif is_container(x) {
                local ci = 1;
                until ci > nd_den[x] {
                    sp++;
                    if sp > length(ahf_stk) { add ct_elems[nd_num[x] + ci - 1] to ahf_stk; }
                    else { ahf_stk[sp] = ct_elems[nd_num[x] + ci - 1]; }
                    ci++;
                }
            }
        }
    }
    return false;
}

proc rootof_make vec_arg, k_arg {
    if err != "" {
        rootof_make = 0;
    } elif length(bound_vars) > 0 and (ro_has_bound_var($vec_arg) or ro_has_bound_var($k_arg)) {
        ctb_begin K.Vec;
        ctb_add $vec_arg;
        ctb_add $k_arg;
        ctb_end;
        local pk = ctb_out;
        local did = new_node(K.Unknown, pk, 0, 0, 1, "__rodefer");
        if did != 0 {
            nd_sig[did] = "G__rodefer(" & nd_sig[pk] & ")";
            nd_deg[did] = 0;
        }
        rootof_make = did;
    } else {
        rootof_make = vm_alg_run(59, $vec_arg, $k_arg, 0);
    }
}

func ro_cmp_int(id, iv) {
    if $id == 0 or nd_kind[$id] != K.RootOf or nd_num[$id] > nd_den[$id] { return 4; }
    add err to ro_err_stk;
    mk_num $iv, 1;
    local tn = mk_num;
    local c = 99;
    if tn != 0 { c = vm_alg_run(63, $id, tn, 0); }
    local pe = ro_err_stk[length(ro_err_stk)];
    delete ro_err_stk[length(ro_err_stk)];
    if ("#" & err) != "#表达式过大" { err = pe; }
    if c == 1 or c == -1 or c == 0 { return c; }
    return 4;
}

func ro_eval_real_float(id) {
    if $id == 0 or nd_kind[$id] != K.RootOf or nd_num[$id] > nd_den[$id] { return 0; }
    add err to ro_err_stk;
    local v = vm_alg_run(62, $id, 2, 0);
    local pe = ro_err_stk[length(ro_err_stk)];
    delete ro_err_stk[length(ro_err_stk)];
    if ("#" & err) == "#表达式过大" { return 0; }
    if length(pe) > 0 { err = pe; }
    return v;
}

proc mk_cmp_node a, b, op {
    local id = new_node(K.Cmp, $a, $b, $op, 1, "");
    if id != 0 {
        nd_sig[id] = "C" & $op & "(" & nd_sig[$a] & "," & nd_sig[$b] & ")";
        nd_deg[id] = 0;
    }
    mk_cmp_node = id;
}

func cmp_is_atom(id) {
    if $id == 0 { return false; }
    local k = nd_kind[$id];
    return k == K.Num or k == K.Float or is_big($id) or k == K.BigFloat or k == K.Inf or k == K.Pi or k == K.E or k == K.EulerGamma or k == K.RootOf or k == K.I or k == K.Bool or k == K.Nil;
}

proc cmp_float_to_rat id {
    cmp_rok = false;
    cmp_rn = "0";
    cmp_rd = "1";
    if $id == 0 { return 0; }
    local k = nd_kind[$id];
    if k == K.Float and is_finite_num(nd_num[$id]) {
        ap_float_to_frac nd_num[$id];
        if length(ap_fn_str) <= 450 and length(ap_fd_str) <= 450 {
            cmp_rn = ap_fn_str;
            cmp_rd = ap_fd_str;
            cmp_rok = true;
        }
    } elif k == K.BigFloat {
        bf_parts $id, 1;
        if is_safe_int_str(bf_es1) {
            local exi = bf_es1 + 0;
            if abs(exi) <= 400 and is_finite_num(bf_m1) {
                ap_float_to_frac bf_m1;
                local sh = exi - (length(ap_fd_str) - 1);
                if sh >= 0 {
                    cmp_rn = bi_norm(ap_fn_str & fmt_zeros(sh));
                    cmp_rd = "1";
                } else {
                    cmp_rn = bi_norm(ap_fn_str);
                    cmp_rd = "1" & fmt_zeros(0 - sh);
                }
                cmp_rok = true;
            }
        }
    }
}

proc mk_cmp a, b, op {
    if $a == 0 or $b == 0 or err != "" {
        mk_cmp = 0;
        return 0;
    }
    local se = err;
    local r = vm_ineq(30 + $op, $a, $b);
    if err == "" { err = se; }
    mk_cmp = r;
}

proc mk_inf sign {
    mk_inf = new_node(K.Inf, 0, 0, $sign, 1, "");
    if mk_inf != 0 {
        if $sign < 0 { nd_sig[mk_inf] = "INF-"; } else { nd_sig[mk_inf] = "INF+"; }
        nd_deg[mk_inf] = 0;
    }
}

proc mk_genfunc name, ch {
    local nm = norm_ident($name);
    if ("#" & nm) == "#__rodefer" and $ch != 0 and nd_kind[$ch] == K.Vec and nd_den[$ch] == 2 {
        rootof_make ct_elems[nd_num[$ch]], ct_elems[nd_num[$ch] + 1];
        mk_genfunc = rootof_make;
    } elif is_known_specfunc(nm) {
        specfunc_make nm, $ch;
        mk_genfunc = specfunc_make;
    } else {
        mk_genfunc = new_node(K.Unknown, $ch, 0, 0, 1, nm);
        if mk_genfunc != 0 {
            nd_sig[mk_genfunc] = "G" & nm & "(" & nd_sig[$ch] & ")";
            nd_deg[mk_genfunc] = 1;
        }
    }
}

func is_container(id) {
    return $id != 0 and (nd_kind[$id] == K.Vec or nd_kind[$id] == K.List);
}

func container_count(id) {
    if not is_container($id) { return 0; }
    return nd_den[$id];
}

func container_item(id, i) {
    if not is_container($id) or $i < 1 or $i > nd_den[$id] { return 0; }
    return ct_elems[nd_num[$id] + $i - 1];
}

func is_matrix(id) {
    if $id == 0 or nd_kind[$id] != K.Vec or nd_den[$id] == 0 { return false; }
    local first = ct_elems[nd_num[$id]];
    if first == 0 or nd_kind[first] != K.Vec { return false; }
    local cols = nd_den[first];
    if cols <= 0 { return false; }
    local i = 1;
    until i > nd_den[$id] {
        local e = ct_elems[nd_num[$id] + i - 1];
        if e == 0 or nd_kind[e] != K.Vec or nd_den[e] != cols { return false; }
        local j = 1;
        until j > cols {
            local cell = ct_elems[nd_num[e] + j - 1];
            if not is_scalar_node(cell) or nd_kind[cell] == K.Bool { return false; }
            j++;
        }
        i++;
    }
    return true;
}

var ct_kind = 0;
var ct_start = 1;
var ct_count = 0;

func container_index(id, idx) {
    if not is_container($id) {
        set_err "对象不可索引";
        return 0;
    }
    local ix = $idx;
    if not is_int_node(ix) and is_bigfrac(ix) {
        normalize_big_fraction ix;
        if normalize_big_fraction != 0 and err == "" {
            ix = normalize_big_fraction;
        }
    }
    if not is_int_node(ix) {
        set_err "索引必须是整数";
        return 0;
    }
    local k = 0;
    if nd_kind[ix] == K.Num {
        k = nd_num[ix];
    } else {
        local t = bi_norm(nd_txt[ix]);
        if length(t) > 15 or t[1] == "-" {
            set_err "索引越界";
            return 0;
        }
        k = t + 0;
    }
    if k < 1 or k > nd_den[$id] {
        set_err "索引越界";
        return 0;
    }
    return ct_elems[nd_num[$id] + k - 1];
}

proc mk_container {
    mk_container = new_node(ct_kind, 0, 0, ct_start, ct_count, "");
    if mk_container != 0 {
        local s = "";
        if ct_kind == K.Vec { s = "V["; } else { s = "L{"; }
        local i = 1;
        until i > ct_count {
            if i > 1 { s &= ","; }
            s &= nd_sig[ct_elems[ct_start + i - 1]];
            i++;
        }
        if ct_kind == K.Vec { s &= "]"; } else { s &= "}"; }
        nd_sig[mk_container] = s;
        nd_deg[mk_container] = 0;
    }
}

list ctb_kind;
list ctb_data;
list ctb_idx;
var ctb_depth = 0;
var ctb_out = 0;

proc ctb_begin kind {
    ctb_depth++;
    if ctb_depth > length(ctb_kind) {
        add $kind to ctb_kind;
        add "" to ctb_data;
        add 1 to ctb_idx;
    } else {
        ctb_kind[ctb_depth] = $kind;
        ctb_data[ctb_depth] = "";
        ctb_idx[ctb_depth] = 1;
    }
}

proc ctb_add id {
    if $id == 0 {
        set_err "容器元素无效";
    } else {
        ctb_data[ctb_depth] &= $id & ",";
    }
}

proc ctb_end {
    ct_kind = ctb_kind[ctb_depth];
    ct_start = length(ct_elems) + 1;
    ct_count = 0;
    local data = ctb_data[ctb_depth];
    local p = 1;
    local n = 0;
    until p > length(data) {
        local c = data[p];
        if c == "," {
            add n to ct_elems;
            ct_count++;
            n = 0;
        } else {
            n = n * 10 + digit_value(c);
        }
        p++;
    }
    mk_container;
    ctb_out = mk_container;
    ctb_depth--;
}

proc mk_undef {
    mk_undef = new_node(K.UN, 0, 0, 0, 1, "");
    if mk_undef != 0 {
        nd_sig[mk_undef] = "UNDEF";
        nd_deg[mk_undef] = 0;
    }
}

proc mk_var name {
    local nm = norm_ident($name);
    if is_bound_var(nm) {
        mk_var = new_node(K.Var, 0, 0, 0, 1, nm);
        if mk_var != 0 {
            nd_sig[mk_var] = "V" & nm;
            nd_deg[mk_var] = 1;
        }
    } elif nm == "undef" {
        mk_undef;
        mk_var = mk_undef;
    } elif nm == "oo" or nm == "inf" or nm == "infinity" {
        mk_inf 1;
        mk_var = mk_inf;
    } elif nm == "true" {
        mk_bool 1;
        mk_var = mk_bool;
    } elif nm == "false" {
        mk_bool 0;
        mk_var = mk_bool;
    } elif nm == "nil" {
        mk_nil;
        mk_var = mk_nil;
    } elif nm == "i" {
        # The imaginary unit is a first-class atom.  Keeping it out of the
        # ordinary variable namespace means solve/factor never mistake it for
        # an unknown, while still letting every existing tree walker see it.
        mk_var = new_node(K.I, 0, 0, 0, 1, "");
        if mk_var != 0 {
            nd_sig[mk_var] = "I";
            nd_deg[mk_var] = 0;
        }
    } elif nm == "pi" {
        mk_var = new_node(K.Pi, 0, 0, 0, 1, "");
        if mk_var != 0 {
            nd_sig[mk_var] = "PI";
        }
    } elif nm == "e" {
        mk_var = new_node(K.E, 0, 0, 0, 1, "");
        if mk_var != 0 {
            nd_sig[mk_var] = "E";
        }
    } elif nm == "euler_gamma" or nm == "eulergamma" {
        mk_var = new_node(K.EulerGamma, 0, 0, 0, 1, "");
        if mk_var != 0 {
            nd_sig[mk_var] = "EULERGAMMA";
            nd_deg[mk_var] = 0;
        }
    } else {
        mk_var = new_node(K.Var, 0, 0, 0, 1, nm);
        if mk_var != 0 {
            nd_sig[mk_var] = "V" & nm;
            nd_deg[mk_var] = 1;
        }
    }
}

proc new_func_raw kind, ch {
    new_func_raw = new_node($kind, $ch, 0, 0, 1, "");
    if new_func_raw != 0 {
        nd_sig[new_func_raw] = "F" & $kind & "(" & nd_sig[$ch] & ")";
        nd_deg[new_func_raw] = 1;
    }
}

var lp_base = 0;
var lp_exp = 0;
var lp_ok = false;

proc log_power_parts ex {
    lp_ok = false;
    lp_base = 0;
    lp_exp = 0;
    if nd_kind[$ex] == K.Ln {
        lp_base = nd_a[$ex];
        mk_num 1, 1;
        lp_exp = mk_num;
        lp_ok = true;
    } elif nd_kind[$ex] == K.Mul {
        local a = nd_a[$ex];
        local b = nd_b[$ex];
        if nd_kind[a] == K.Ln and nd_kind[b] != K.Ln {
            lp_base = nd_a[a];
            lp_exp = b;
            lp_ok = true;
        } elif nd_kind[b] == K.Ln and nd_kind[a] != K.Ln {
            lp_base = nd_a[b];
            lp_exp = a;
            lp_ok = true;
        }
    }
}

proc cont_norm c {
    local se = err;
    local r = vm_ineq(38, $c, 1);
    if err == "" { err = se; }
    cont_norm = r;
}

proc cont_unitv c {
    local se = err;
    local r = vm_ineq(38, $c, 2);
    if err == "" { err = se; }
    cont_unitv = r;
}

proc cont_map_func kind, c {
    ctb_begin nd_kind[$c];
    until ctb_idx[ctb_depth] > nd_den[$c] or err != "" {
        local x = ct_elems[nd_num[$c] + ctb_idx[ctb_depth] - 1];
        if is_container(x) {
            cont_map_func $kind, x;
            ctb_add cont_map_func;
        } else {
            mk_func $kind, x;
            local r = mk_func;
            if err == "" and r != 0 {
                rules_simplify r;
                if err == "" and rules_simplify != 0 { r = rules_simplify; }
            }
            ctb_add r;
        }
        ctb_idx[ctb_depth]++;
    }
    if err != "" {
        ctb_depth--;
        cont_map_func = 0;
    } else {
        ctb_end;
        cont_map_func = ctb_out;
    }
}

proc mk_func kind, ch {
    if $ch == 0 {
        mk_func = 0;
    } elif nd_kind[$ch] == K.UN {
        mk_undef;
        mk_func = mk_undef;
    } elif nd_kind[$ch] == K.Nil and $kind == K.Length {
        mk_num 0, 1;
        mk_func = mk_num;
    } elif nd_kind[$ch] == K.Bool or nd_kind[$ch] == K.Nil {
        local cc = num_coerce($ch);
        mk_func $kind, cc;
    } elif is_container($ch) {
        if $kind == K.Length {
            mk_num nd_den[$ch], 1;
            mk_func = mk_num;
        } elif $kind == K.UnitV {
            cont_unitv $ch;
            mk_func = cont_unitv;
        } elif $kind == K.Abs {
            cont_norm $ch;
            mk_func = cont_norm;
        } elif $kind == K.Approx {
            new_func_raw K.Approx, $ch;
            mk_func = new_func_raw;
        } elif $kind == K.Transpose {
            cont_transpose $ch;
            mk_func = cont_transpose;
        } elif $kind == K.Det {
            cont_det $ch;
            mk_func = cont_det;
        } else {
            cont_map_func $kind, $ch;
            mk_func = cont_map_func;
        }
    } elif nd_kind[$ch] == K.Inf or $kind == K.Sgn or $kind == K.Abs {
        local se = err;
        local rf = vm_ineq(39, $kind, $ch);
        if err == "" { err = se; }
        mk_func = rf;
    } elif $kind == K.Ln and nd_kind[$ch] == K.E {
        mk_num 1, 1;
        mk_func = mk_num;
    } elif $kind == K.Ln and is_one($ch) {
        mk_num 0, 1;
        mk_func = mk_num;
    } elif $kind == K.Ln and is_zero($ch) {
        mk_undef;
        mk_func = mk_undef;
    } elif $kind == K.Ln and nd_kind[$ch] == K.PowE and nd_kind[nd_a[$ch]] == K.E {
        if not arena_may_be_complex(nd_b[$ch]) {
            mk_func = nd_b[$ch];
        } else {
            new_func_raw K.Ln, $ch;
            mk_func = new_func_raw;
        }
    } elif $kind == K.Exp and nd_kind[$ch] == K.Num and nd_num[$ch] == 0 {
        mk_num 1, 1;
        mk_func = mk_num;
    } elif $kind == K.Exp and nd_kind[$ch] == K.Num and nd_num[$ch] == 1 and nd_den[$ch] == 1 {
        mk_var "e";
        mk_func = mk_var;
    } elif $kind == K.Exp and nd_kind[$ch] == K.Ln {
        mk_func = nd_a[$ch];
    } elif $kind == K.Exp {
        log_power_parts $ch;
        if lp_ok {
            mk_pow_expr lp_base, lp_exp;
            mk_func = mk_pow_expr;
        } else {
            new_func_raw K.Exp, $ch;
            mk_func = new_func_raw;
            # Keep exp(u) internally, but give it the same structural
            # signature as e^u so simplify combines exp(x) and e^x.
            if mk_func != 0 {
                nd_sig[mk_func] = "Q(E," & nd_sig[$ch] & ")";
                nd_deg[mk_func] = 0;
            }
        }
    } elif $kind == K.Sqrt and nd_kind[$ch] == K.Num {
        local n = nd_num[$ch];
        local d = nd_den[$ch];
        if n == 0 {
            mk_num 0, 1;
            mk_func = mk_num;
        } elif n < 0 {
            new_func_raw K.Sqrt, $ch;
            mk_func = new_func_raw;
        } elif n == 1 and d == 1 {
            mk_num 1, 1;
            mk_func = mk_num;
        } elif n > MAX_SQRT or d > MAX_SQRT {
            new_func_raw K.Sqrt, $ch;
            mk_func = new_func_raw;
        } else {
            local kn = 1;
            local rn = n;
            if n >= 4 {
                local k = floor(sqrt(n));
                until k < 2 or n % (k * k) == 0 {
                    k--;
                }
                if k >= 2 {
                    kn = k;
                    rn = n / (k * k);
                }
            }
            local kd = 1;
            local rd = d;
            if d >= 4 {
                local q = floor(sqrt(d));
                until q < 2 or d % (q * q) == 0 {
                    q--;
                }
                if q >= 2 {
                    kd = q;
                    rd = d / (q * q);
                }
            }
            # Rationalize the denominator: sqrt(rn/rd) = sqrt(rn*rd)/rd.
            if rd > 1 {
                rn = rn * rd;
                kd = kd * rd;
                rd = 1;
            }
            if kn == 1 and kd == 1 {
                new_func_raw K.Sqrt, $ch;
                mk_func = new_func_raw;
            } elif rn == 1 and rd == 1 {
                mk_num kn, kd;
                mk_func = mk_num;
            } else {
                mk_num rn, rd;
                local inner = mk_num;
                new_func_raw K.Sqrt, inner;
                local rad = new_func_raw;
                mk_num kn, kd;
                local coef = mk_num;
                if is_one(coef) {
                    mk_func = rad;
                } else {
                    mk_mul coef, rad;
                    mk_func = mk_mul;
                }
            }
        }
    } elif $kind == K.Sqrt and nd_kind[$ch] == K.Sqrt {
        local inner = nd_a[$ch];
        mk_num 1, 4;
        mk_pow_expr inner, mk_num;
        mk_func = mk_pow_expr;
    } elif $kind == K.Sqrt and (nd_kind[$ch] == K.Pow or nd_kind[$ch] == K.PowE) and ("Gacosh(" in nd_sig[nd_a[$ch]] or "Gatanh(" in nd_sig[nd_a[$ch]]) and arena_may_be_complex(nd_a[$ch]) {
        new_func_raw K.Sqrt, $ch;
        mk_func = new_func_raw;
    } elif ($kind == K.Sqrt and (nd_kind[$ch] == K.Pow or nd_kind[$ch] == K.PowE or nd_kind[$ch] == K.Mul or nd_kind[$ch] == K.Add or is_bigfrac($ch) or is_big($ch))) or $kind == K.Length or (($kind == K.Transpose or $kind == K.Det or $kind == K.UnitV) and cmp_is_atom($ch)) {
        local se2 = err;
        local rf2 = vm_ineq(39, $kind, $ch);
        if err == "" { err = se2; }
        mk_func = rf2;
    } else {
        new_func_raw $kind, $ch;
        mk_func = new_func_raw;
    }
}

func is_int_node(id) {
    return $id != 0 and ((nd_kind[$id] == K.Num and nd_den[$id] == 1) or is_big($id));
}

func int_text(id) {
    if is_big($id) { return nd_txt[$id]; }
    return nd_num[$id];
}

func is_big_digits(t) {
    local len = length($t);
    if len == 0 { return false; }
    local i = 1;
    if $t[1] == "-" {
        if len < 2 { return false; }
        i = 2;
    }
    until i > len {
        if not is_digit_char($t[i]) { return false; }
        i++;
    }
    return true;
}

func is_big(id) {
    if $id == 0 { return false; }
    local k = nd_kind[$id];
    if k == K.Big { return true; }
    if k != K.Var { return false; }
    local t = nd_txt[$id];
    if length(t) == 0 { return false; }
    local c1 = t[1];
    if c1 != "-" and not is_digit_char(c1) { return false; }
    return is_big_digits(t);
}

func is_zero(id) {
    if $id == 0 { return false; }
    local k = nd_kind[$id];
    if k == K.Num or k == K.Float or k == K.BigFloat { return nd_num[$id] == 0; }
    if k == K.Nil { return true; }
    if k == K.Bool { return nd_num[$id] == 0; }
    if k != K.Big and k != K.Var { return false; }
    return is_big($id) and ("#" & nd_txt[$id]) == "#0";
}

func is_one(id) {
    if $id == 0 { return false; }
    local k = nd_kind[$id];
    if k == K.Num or k == K.Float { return nd_num[$id] == 1 and nd_den[$id] == 1; }
    if k == K.Bool { return nd_num[$id] == 1; }
    if k == K.BigFloat { return nd_num[$id] == 1 and nd_den[$id] == 0; }
    if k != K.Big and k != K.Var { return false; }
    return is_big($id) and ("#" & nd_txt[$id]) == "#1";
}

func new_float(value) {
    if not is_finite_num($value) {
        set_err "数值不是有限数";
        return 0;
    }
    local s = fmt_dec($value);
    local id = new_node(K.Float, 0, 0, $value, 1, s);
    if id != 0 {
        nd_sig[id] = "D" & s;
        nd_deg[id] = 0;
    }
    return id;
}

func is_num_like(id) {
    return $id != 0 and (nd_kind[$id] == K.Num or nd_kind[$id] == K.Float);
}

func num_value(id) {
    if $id != 0 and nd_kind[$id] == K.Float {
        return nd_num[$id];
    }
    return nd_num[$id] / nd_den[$id];
}

func float_pow_value(base, e) {
    local k = abs($e);
    local acc = 1;
    local i = 1;
    until i > k {
        acc *= $base;
        i++;
    }
    if $e < 0 {
        if $base == 0 {
            set_err "零的负次幂无定义";
            return 0;
        }
        return 1 / acc;
    }
    return acc;
}

var nq_out = 1;
var nq_in = 1;
var nq_q = 1;
list eq_p;
list eq_b;

proc extract_qth n, q {
    nq_out = 1;
    nq_in = 1;
    nq_q = $q;
    delete eq_p;
    delete eq_b;
    local x = $n;
    local p = 2;
    local g = $q;
    until p * p > x or p > 100000 {
        local c = 0;
        until x % p != 0 {
            x = x / p;
            c++;
        }
        if c > 0 {
            local a = floor(c / $q);
            local b = c - a * $q;
            local k = 0;
            until k >= a { nq_out = nq_out * p; k++; }
            if b > 0 {
                add p to eq_p;
                add b to eq_b;
                g = gcd_i(g, b);
            }
        }
        p++;
    }
    if x > 1 {
        # A leftover prime has exponent 1; it stays inside unless q == 1.
        local a = floor(1 / $q);
        local b = 1 - a * $q;
        local k = 0;
        until k >= a { nq_out = nq_out * x; k++; }
        if b > 0 {
            add x to eq_p;
            add b to eq_b;
            g = gcd_i(g, b);
        }
    }
    if g > 1 and length(eq_p) > 0 {
        nq_q = floor($q / g);
        local i = 1;
        until i > length(eq_p) {
            local pb = floor(eq_b[i] / g);
            local pk = 0;
            until pk >= pb { nq_in = nq_in * eq_p[i]; pk++; }
            i++;
        }
    } else {
        local i = 1;
        until i > length(eq_p) {
            local pk = 0;
            until pk >= eq_b[i] { nq_in = nq_in * eq_p[i]; pk++; }
            i++;
        }
    }
}

proc mk_pow_expr base, e {
    if $base == 0 or $e == 0 or err != "" {
        mk_pow_expr = 0;
    } else {
        local ebase = num_coerce($base);
        local eexp = num_coerce($e);
        if ebase == 0 or eexp == 0 or err != "" {
            mk_pow_expr = 0;
        } elif nd_kind[ebase] == K.UN or nd_kind[eexp] == K.UN {
            mk_undef;
            mk_pow_expr = mk_undef;
        } elif nd_kind[eexp] == K.Num and nd_num[eexp] == 1 and nd_den[eexp] == 1 {
            mk_pow_expr = ebase;
        } elif (nd_kind[ebase] == K.E or nd_kind[ebase] == K.Pi) and nd_kind[eexp] == K.Num and nd_num[eexp] == 0 {
            mk_num 1, 1;
            mk_pow_expr = mk_num;
        } elif nd_kind[ebase] == K.E and nd_kind[eexp] != K.Inf {
            log_power_parts eexp;
            if lp_ok {
                mk_pow_expr lp_base, lp_exp;
                mk_pow_expr = mk_pow_expr;
            } else {
                local qid = new_node(K.PowE, ebase, eexp, 0, 1, "");
                if qid != 0 {
                    nd_sig[qid] = "Q(" & nd_sig[ebase] & "," & nd_sig[eexp] & ")";
                    nd_deg[qid] = 0;
                }
                mk_pow_expr = qid;
            }
        } elif nd_kind[eexp] == K.Num and nd_num[eexp] == 1 and nd_den[eexp] == 2 {
            mk_func K.Sqrt, ebase;
            mk_pow_expr = mk_func;
        } elif is_one(ebase) and nd_kind[eexp] != K.Inf {
            mk_num 1, 1;
            mk_pow_expr = mk_num;
        } elif nd_kind[eexp] == K.Num and nd_den[eexp] == 1 and nd_kind[ebase] != K.Inf and not is_zero(ebase) {
            mk_pow ebase, nd_num[eexp];
            mk_pow_expr = mk_pow;
        } elif nd_kind[ebase] == K.Inf or nd_kind[eexp] == K.Inf or is_zero(ebase) or (nd_kind[ebase] == K.Num and nd_num[ebase] == -1 and nd_den[ebase] == 1 and as_cnt > 0) or is_one(eexp) or nd_kind[ebase] == K.PowE or nd_kind[ebase] == K.Pow or (nd_kind[ebase] == K.Big and nd_kind[eexp] == K.Num and nd_den[eexp] > 1) {
            local sep = err;
            local rp = vm_ineq(40, ebase, eexp);
            if err == "" { err = sep; }
            mk_pow_expr = rp;
        } elif nd_kind[ebase] == K.Num and nd_den[ebase] == 1 and nd_num[ebase] > 1 and nd_kind[eexp] == K.Num and nd_den[eexp] > 1 {
            local q = nd_den[eexp];
            local p = nd_num[eexp];
            # Pull the integer part of the exponent out of a numeric base:
            # 28^(-2/3) -> 28^(-1)*28^(1/3), 28^(4/3) -> 28*28^(1/3).
            # This keeps denominators radical-free and lets terms with
            # different-looking powers of the same radicand combine.
            local kint = floor(p / q);
            local rpart = p - kint * q;
            if kint != 0 and abs(kint) <= MAX_EXP and nd_num[ebase] <= 1000000 {
                mk_pow ebase, kint;
                local fac = mk_pow;
                if err != "" or fac == 0 {
                    mk_pow_expr = 0;
                } elif rpart == 0 {
                    mk_pow_expr = fac;
                } else {
                    mk_num rpart, q;
                    local re = mk_num;
                    mk_pow_expr ebase, re;
                    local rad = mk_pow_expr;
                    if err != "" or rad == 0 {
                        mk_pow_expr = 0;
                    } elif is_one(rad) {
                        mk_pow_expr = fac;
                    } else {
                        mk_mul fac, rad;
                        mk_pow_expr = mk_mul;
                    }
                }
            } else {
                extract_qth nd_num[ebase], q;
                local out = nq_out;
                local inside = nq_in;
                local qq = nq_q;
                local res = 0;
                if out != 1 {
                    mk_num out, 1;
                    local ob = mk_num;
                    mk_pow ob, p;
                    res = mk_pow;
                }
                if inside != 1 {
                    mk_num inside, 1;
                    local ib = mk_num;
                    mk_num p, qq;
                    local ie = mk_num;
                    local inn = 0;
                    if err == "" and ie != 0 and ib != 0 {
                        if nd_den[ie] == 1 {
                            mk_pow ib, nd_num[ie];
                            inn = mk_pow;
                        } elif nd_num[ie] == 1 and nd_den[ie] == 2 {
                            new_func_raw K.Sqrt, ib;
                            inn = new_func_raw;
                        } else {
                            inn = new_node(K.PowE, ib, ie, 0, 1, "");
                            if inn != 0 {
                                nd_sig[inn] = "Q(" & nd_sig[ib] & "," & nd_sig[ie] & ")";
                                nd_deg[inn] = 0;
                            }
                        }
                    }
                    if err != "" or inn == 0 {
                        res = 0;
                    } elif res == 0 {
                        res = inn;
                    } else {
                        mk_mul res, inn;
                        res = mk_mul;
                    }
                }
                if err != "" {
                    mk_pow_expr = 0;
                } elif res == 0 {
                    mk_num 1, 1;
                    mk_pow_expr = mk_num;
                } else {
                    mk_pow_expr = res;
                }
            }
        } elif nd_kind[ebase] == K.Num and nd_den[ebase] == 1 and nd_num[ebase] > 1 {
            # Pull a square base out, so 4^e becomes 2^(2e).  This is a
            # structural rewrite, not a special case for 4.
            local cur_b = nd_num[ebase];
            local mult_e = 1;
            local rt = floor(sqrt(cur_b));
            until rt * rt != cur_b or rt <= 1 {
                cur_b = rt;
                mult_e = mult_e * 2;
                rt = floor(sqrt(cur_b));
            }
            if mult_e > 1 {
                mk_num mult_e, 1;
                local me = mk_num;
                mk_mul eexp, me;
                local ne = mk_mul;
                mk_num cur_b, 1;
                local rbase = mk_num;
                if nd_kind[ne] == K.Num and nd_den[ne] == 1 {
                    mk_pow rbase, nd_num[ne];
                    mk_pow_expr = mk_pow;
                } elif nd_kind[ne] == K.Num and nd_num[ne] == 1 and nd_den[ne] == 2 {
                    mk_func K.Sqrt, rbase;
                    mk_pow_expr = mk_func;
                } else {
                    local id = new_node(K.PowE, rbase, ne, 0, 1, "");
                    if id != 0 {
                        nd_sig[id] = "Q(" & nd_sig[rbase] & "," & nd_sig[ne] & ")";
                        nd_deg[id] = 0;
                    }
                    mk_pow_expr = id;
                }
            } else {
                local id = new_node(K.PowE, ebase, eexp, 0, 1, "");
                if id != 0 {
                    nd_sig[id] = "Q(" & nd_sig[ebase] & "," & nd_sig[eexp] & ")";
                    nd_deg[id] = 0;
                }
                mk_pow_expr = id;
            }
        } else {
            local id = new_node(K.PowE, ebase, eexp, 0, 1, "");
            if id != 0 {
                nd_sig[id] = "Q(" & nd_sig[ebase] & "," & nd_sig[eexp] & ")";
                nd_deg[id] = 0;
            }
            mk_pow_expr = id;
        }
    }
}
