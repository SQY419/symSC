list sub_name;
list sub_node;
var sub_count = 0;

list sb_done;
list sb_val;
list sb_stk_node;
list sb_stk_state;
var sb_sp = 0;

proc subst_clear {
    delete sub_name;
    delete sub_node;
    sub_count = 0;
}

proc subst_add name, node {
    local nm = norm_ident($name);
    local i = 1;
    local found = 0;
    until i > sub_count {
        if sub_name[i] == nm {
            found = i;
            i = sub_count + 1;
        } else {
            i++;
        }
    }
    if found > 0 {
        sub_node[found] = $node;
    } else {
        sub_count++;
        add nm to sub_name;
        add $node to sub_node;
    }
}

func subst_lookup(name) {
    local i = 1;
    until i > sub_count {
        if sub_name[i] == $name {
            return sub_node[i];
        }
        i++;
    }
    return 0;
}

proc sb_push id, state {
    sb_sp++;
    if sb_sp > length(sb_stk_node) {
        add $id to sb_stk_node;
        add $state to sb_stk_state;
    } else {
        sb_stk_node[sb_sp] = $id;
        sb_stk_state[sb_sp] = $state;
    }
}

proc subst_expr root {
    if $root == 0 or err != "" {
        subst_expr = 0;
    } else {
        delete sb_done;
        delete sb_val;
        local i = 1;
        until i > node_count {
            add 0 to sb_done;
            add 0 to sb_val;
            i++;
        }
        delete sb_stk_node;
        delete sb_stk_state;
        sb_sp = 0;
        sb_push $root, 0;
        until sb_sp == 0 or err != "" {
            local n = sb_stk_node[sb_sp];
            local st = sb_stk_state[sb_sp];
            sb_sp--;
            if st == 0 {
                if sb_done[n] == 0 {
                    sb_push n, 1;
                    if nd_kind[n] == K.Add or nd_kind[n] == K.Mul {
                        sb_push nd_b[n], 0;
                        sb_push nd_a[n], 0;
                    } elif nd_kind[n] == K.Pow {
                        sb_push nd_a[n], 0;
                    } elif nd_kind[n] == K.PowE {
                        sb_push nd_b[n], 0;
                        sb_push nd_a[n], 0;
                    } elif nd_kind[n] >= K.Sin and nd_kind[n] <= K.Atan {
                        sb_push nd_a[n], 0;
                    } elif nd_kind[n] == K.Unknown or nd_kind[n] == K.Approx or nd_kind[n] == K.Sgn {
                        sb_push nd_a[n], 0;
                    }
                }
            } else {
                if sb_done[n] == 0 {
                    local k = nd_kind[n];
                    local d = n;
                    if k == K.Var {
                        local r = subst_lookup(nd_txt[n]);
                        if r != 0 {
                            d = r;
                        }
                    } elif k == K.Add {
                        mk_add sb_val[nd_a[n]], sb_val[nd_b[n]];
                        d = mk_add;
                    } elif k == K.Mul {
                        mk_mul sb_val[nd_a[n]], sb_val[nd_b[n]];
                        d = mk_mul;
                    } elif k == K.Pow {
                        mk_pow sb_val[nd_a[n]], nd_num[n];
                        d = mk_pow;
                    } elif k == K.PowE {
                        mk_pow_expr sb_val[nd_a[n]], sb_val[nd_b[n]];
                        d = mk_pow_expr;
                    } elif k >= K.Sin and k <= K.Atan {
                        mk_func k, sb_val[nd_a[n]];
                        d = mk_func;
                    } elif k == K.Unknown {
                        if nd_txt[n] == "sgn" {
                            mk_func K.Sgn, sb_val[nd_a[n]];
                            d = mk_func;
                        } else {
                            mk_genfunc nd_txt[n], sb_val[nd_a[n]];
                            d = mk_genfunc;
                        }
                    } elif k == K.Approx {
                        mk_func K.Approx, sb_val[nd_a[n]];
                        d = mk_func;
                    } elif k == K.Sgn {
                        local cv = sb_val[nd_a[n]];
                        if nd_kind[cv] == K.Num {
                            if nd_num[cv] > 0 { mk_num 1, 1; }
                            elif nd_num[cv] < 0 { mk_num -1, 1; }
                            else { mk_num 0, 1; }
                            d = mk_num;
                        } else {
                            mk_func K.Sgn, cv;
                            d = mk_func;
                        }
                    }
                    if d != 0 {
                        sb_val[n] = d;
                    }
                    sb_done[n] = 1;
                }
            }
        }
        if err != "" {
            subst_expr = 0;
        } else {
            subst_expr = sb_val[$root];
        }
    }
}

# ---------------------------------------------------------- domain checking
# A substitution of numbers must respect the domain of the expression *as
# written*.  The parser cancels x/x to 1 before subst ever sees it, so the
# division has to be recovered from the source text: every "/" is followed by
# its denominator term, which is evaluated at the substituted values.

# Extract one denominator term starting at position i of s; returns "" when
# the text ends.  Sets sdt_next to the position after the term.
var sdt_next = 0;

func subst_den_term(s, i) {
    local n = length($s);
    local p = $i;
    until p > n or $s[p] != " " {
        p++;
    }
    subst_den_term = "";
    sdt_next = p;
    if p > n { return ""; }
    local c = $s[p];
    local st = p;
    local en = p;
    if c == "(" or c == "[" or c == "{" {
        en = find_close($s, p);
        if en == 0 { return ""; }
    } else {
        until en > n or (is_ident_char($s[en]) == false and $s[en] != ".") {
            en++;
        }
        en--;
        if en < st { return ""; }
    }
    local t = substr($s, st, en);
    # include a ^exponent
    local q = en + 1;
    until q > n or $s[q] != " " {
        q++;
    }
    if q <= n and $s[q] == "^" {
        local e = q + 1;
        until e > n or $s[e] != " " {
            e++;
        }
        if e <= n and ($s[e] == "(" or $s[e] == "[" or $s[e] == "{") {
            local ce = find_close($s, e);
            if ce != 0 { t = t & substr($s, q, ce); en = ce; }
        } else {
            local ee = e;
            until ee > n or (is_ident_char($s[ee]) == false and $s[ee] != ".") {
                ee++;
            }
            ee--;
            if ee >= e { t = t & substr($s, q, ee); en = ee; }
        }
    }
    sdt_next = en + 1;
    return t;
}

# 1 when some "/" denominator of the text is zero at the substituted values.
func subst_den_zero(text) {
    local t = $text;
    local n = length(t);
    local i = 1;
    local bad = 0;
    until i > n {
        local c = t[i];
        if c == "/" {
            local term = subst_den_term(t, i + 1);
            i = sdt_next;
            if term != "" and term != "0" {
                parse_text term;
                if parse_ok and err == "" {
                    subst_expr parse_root;
                    if err == "" {
                        eval_expr subst_expr;
                        local v = eval_expr;
                        local ve = err;
                        err = "";
                        if ve == "" and v == 0 {
                            bad = 1;
                            i = n + 1;
                        }
                    } else {
                        err = "";
                    }
                } else {
                    err = "";
                }
            }
        } else {
            i++;
        }
    }
    return bad;
}

# 1 when the substituted tree contains ln/log of a non-positive number or
# sqrt of a negative one.
func subst_domain_bad(root) {
    local bad = 0;
    delete sd_stk;
    local sp = 1;
    add $root to sd_stk;
    until sp == 0 or bad == 1 {
        local x = sd_stk[sp];
        sp--;
        local k = nd_kind[x];
        if k == K.Ln or k == K.Log {
            local a = nd_a[x];
            if nd_kind[a] == K.Num and nd_num[a] <= 0 { bad = 1; }
        } elif k == K.Sqrt {
            local b = nd_a[x];
            if nd_kind[b] == K.Num and nd_num[b] < 0 { bad = 1; }
        } elif k == K.Add or k == K.Mul or k == K.PowE {
            sp++;
            if sp > length(sd_stk) { add nd_b[x] to sd_stk; } else { sd_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(sd_stk) { add nd_a[x] to sd_stk; } else { sd_stk[sp] = nd_a[x]; }
        } elif k == K.Pow or k == K.Exp or k == K.Ln or k == K.Log or k == K.Abs or (k >= K.Sin and k <= K.Atan) {
            sp++;
            if sp > length(sd_stk) { add nd_a[x] to sd_stk; } else { sd_stk[sp] = nd_a[x]; }
        }
    }
    return bad;
}

list sd_stk;
