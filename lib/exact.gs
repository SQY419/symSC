# Exact constant folding for limits and series.


proc ex_rebuild n {
    local k = nd_kind[$n];
    if k == K.Add {
        mk_add ex_val[nd_a[$n]], ex_val[nd_b[$n]];
        ex_rebuild = mk_add;
    } elif k == K.Mul {
        mk_mul ex_val[nd_a[$n]], ex_val[nd_b[$n]];
        ex_rebuild = mk_mul;
    } elif k == K.Pow {
        mk_pow ex_val[nd_a[$n]], nd_num[$n];
        ex_rebuild = mk_pow;
    } elif k == K.PowE {
        mk_pow_expr ex_val[nd_a[$n]], ex_val[nd_b[$n]];
        ex_rebuild = mk_pow_expr;
    } elif k == K.Cmp {
        if ex_val[nd_a[$n]] == nd_a[$n] and ex_val[nd_b[$n]] == nd_b[$n] {
            ex_rebuild = $n;
        } else {
            mk_cmp ex_val[nd_a[$n]], ex_val[nd_b[$n]], nd_num[$n];
            ex_rebuild = mk_cmp;
        }
    } elif (k >= K.Sin and k <= K.Tan) or (k >= K.Asin and k <= K.Atan) {
        mk_func k, ex_val[nd_a[$n]];
        local f = mk_func;
        trig_simplify f;
        if err == "" and trig_simplify != 0 { ex_rebuild = trig_simplify; }
        else { ex_rebuild = f; }
    } elif k == K.Exp {
        local a = ex_val[nd_a[$n]];
        if nd_kind[a] == K.Num and nd_num[a] == 0 {
            mk_num 1, 1; ex_rebuild = mk_num;
        } else { mk_func K.Exp, a; ex_rebuild = mk_func; }
    } elif k == K.Ln or k == K.Log {
        local a = ex_val[nd_a[$n]];
        mk_func k, a;
        ex_rebuild = mk_func;
    } elif k == K.Abs or k == K.Sqrt or k == K.Sgn or k == K.Approx {
        mk_func k, ex_val[nd_a[$n]];
        ex_rebuild = mk_func;
    } elif k == K.Unknown {
        mk_genfunc nd_txt[$n], ex_val[nd_a[$n]];
        ex_rebuild = mk_genfunc;
    } elif k == K.Psi {
        psi_make ex_val[nd_a[$n]], ex_val[nd_b[$n]];
        ex_rebuild = psi_make;
    } elif is_container($n) {
        ctb_begin k;
        local ci = 1;
        until ci > nd_den[$n] or err != "" {
            local elem = ct_elems[nd_num[$n] + ci - 1];
            local ev = ex_val[elem];
            if ev == 0 { ev = elem; }
            ctb_add ev;
            ci++;
        }
        if err != "" {
            ctb_depth--;
            ex_rebuild = 0;
        } else {
            ctb_end;
            ex_rebuild = ctb_out;
        }
    } else {
        ex_rebuild = $n;
    }
}

proc exact_fold root {
    delete ex_val;
    local i = 1;
    until i > node_count { add 0 to ex_val; i++; }
    delete ex_stk_node; delete ex_stk_state;
    local sp = 0;
    sp++; add $root to ex_stk_node; add 0 to ex_stk_state;
    until sp == 0 or err != "" {
        local n = ex_stk_node[sp];
        local st = ex_stk_state[sp];
        sp--;
        if st == 0 {
            sp++;
            if sp > length(ex_stk_node) { add n to ex_stk_node; add 1 to ex_stk_state; }
            else { ex_stk_node[sp] = n; ex_stk_state[sp] = 1; }
            local k = nd_kind[n];
            if k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp {
                sp++;
                if sp > length(ex_stk_node) { add nd_b[n] to ex_stk_node; add 0 to ex_stk_state; }
                else { ex_stk_node[sp] = nd_b[n]; ex_stk_state[sp] = 0; }
                sp++;
                if sp > length(ex_stk_node) { add nd_a[n] to ex_stk_node; add 0 to ex_stk_state; }
                else { ex_stk_node[sp] = nd_a[n]; ex_stk_state[sp] = 0; }
            } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Sgn or k == K.Approx or k == K.Unknown {
                sp++;
                if sp > length(ex_stk_node) { add nd_a[n] to ex_stk_node; add 0 to ex_stk_state; }
                else { ex_stk_node[sp] = nd_a[n]; ex_stk_state[sp] = 0; }
            } elif k == K.Psi {
                sp++;
                if sp > length(ex_stk_node) { add nd_b[n] to ex_stk_node; add 0 to ex_stk_state; }
                else { ex_stk_node[sp] = nd_b[n]; ex_stk_state[sp] = 0; }
                sp++;
                if sp > length(ex_stk_node) { add nd_a[n] to ex_stk_node; add 0 to ex_stk_state; }
                else { ex_stk_node[sp] = nd_a[n]; ex_stk_state[sp] = 0; }
            } elif is_container(n) {
                local ci = nd_den[n];
                until ci < 1 {
                    sp++;
                    if sp > length(ex_stk_node) { add ct_elems[nd_num[n] + ci - 1] to ex_stk_node; add 0 to ex_stk_state; }
                    else { ex_stk_node[sp] = ct_elems[nd_num[n] + ci - 1]; ex_stk_state[sp] = 0; }
                    ci--;
                }
            }
        } else {
            ex_rebuild n;
            if err == "" { ex_val[n] = ex_rebuild; }
        }
    }
    if err != "" { exact_fold = 0; } else { exact_fold = ex_val[$root]; }
}
