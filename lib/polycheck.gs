# Conservative test: can this expression be safely expanded as a polynomial?

list pc_stk;
list pc_var_stk;
var pc_bad = false;

proc pc_has_var root {
    pc_has_var = false;
    delete pc_var_stk;
    local sp = 0;
    sp++; add $root to pc_var_stk;
    until sp == 0 {
        local n = pc_var_stk[sp];
        sp--;
        local k = nd_kind[n];
        if k == K.Var and not is_big(n) { pc_has_var = true; sp = 0; }
        elif k == K.Add or k == K.Mul or k == K.PowE {
            sp++;
            if sp > length(pc_var_stk) { add nd_b[n] to pc_var_stk; } else { pc_var_stk[sp] = nd_b[n]; }
            sp++;
            if sp > length(pc_var_stk) { add nd_a[n] to pc_var_stk; } else { pc_var_stk[sp] = nd_a[n]; }
        } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Sgn or k == K.Unknown or k == K.Approx {
            sp++;
            if sp > length(pc_var_stk) { add nd_a[n] to pc_var_stk; } else { pc_var_stk[sp] = nd_a[n]; }
        } elif k == K.Psi {
            sp++;
            if sp > length(pc_var_stk) { add nd_b[n] to pc_var_stk; } else { pc_var_stk[sp] = nd_b[n]; }
            sp++;
            if sp > length(pc_var_stk) { add nd_a[n] to pc_var_stk; } else { pc_var_stk[sp] = nd_a[n]; }
        } elif k == K.Vec or k == K.List {
            local idx = nd_den[n];
            until idx < 1 {
                sp++;
                if sp > length(pc_var_stk) { add ct_elems[nd_num[n] + idx - 1] to pc_var_stk; }
                else { pc_var_stk[sp] = ct_elems[nd_num[n] + idx - 1]; }
                idx--;
            }
        }
    }
}

proc poly_expandable root {
    delete pc_stk;
    local sp = 0;
    sp++; add $root to pc_stk;
    local bad = false;
    until sp == 0 or bad {
        local n = pc_stk[sp];
        sp--;
        local k = nd_kind[n];
        if k == K.Vec or k == K.List or k == K.BigFloat or (k == K.Pow and nd_kind[nd_a[n]] == K.Big and nd_num[n] < 0) {
            bad = true;
        } elif k == K.Big {
            pc_has_var $root;
            if pc_has_var { bad = true; }
        } elif k == K.PowE or (k >= K.Sin and k <= K.Atan) or k == K.Sgn or k == K.Unknown or k == K.Psi {
            pc_has_var n;
            if pc_has_var { bad = true; }
        } elif k == K.Pow {
            if nd_num[n] < 0 or nd_den[n] != 1 { bad = true; }
            else {
                sp++;
                if sp > length(pc_stk) { add nd_a[n] to pc_stk; } else { pc_stk[sp] = nd_a[n]; }
            }
        } elif k == K.Add or k == K.Mul {
            sp++;
            if sp > length(pc_stk) { add nd_b[n] to pc_stk; } else { pc_stk[sp] = nd_b[n]; }
            sp++;
            if sp > length(pc_stk) { add nd_a[n] to pc_stk; } else { pc_stk[sp] = nd_a[n]; }
        } elif k == K.UN or k == K.Inf or k == K.RootOf {
            # allowed; expand handles them
        }
    }
    poly_expandable = (bad == false);
}
