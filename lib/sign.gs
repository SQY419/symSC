# Exact sign analysis delegated to bytecode VM (with fast atom short-circuits).

var sign_is_complex = false;

func sg_is_out_of_unit(c) {
    if $c == 0 or err != "" { return false; }
    if nd_kind[$c] == K.Num { return abs(nd_num[$c]) > nd_den[$c]; }
    return vm_alg_run(73, $c, 0, 0) == 1;
}

proc sign_of n {
    sign_is_complex = false;
    if $n == 0 {
        sign_of = 4;
    } else {
        local sk0 = nd_kind[$n];
        if sk0 == K.Num {
            if nd_num[$n] > 0 { sign_of = 1; }
            elif nd_num[$n] < 0 { sign_of = -1; }
            else { sign_of = 0; }
        } elif sk0 == K.Pi or sk0 == K.E or sk0 == K.EulerGamma {
            sign_of = 1;
        } elif sk0 == K.I {
            sign_is_complex = true;
            sign_of = 4;
        } elif sk0 == K.Var and as_cnt == 0 and not is_big($n) {
            sign_of = 4;
        } else {
            add err to ro_arg_stk;
            local sr = vm_alg_run(72, $n, 0, 0);
            local prev_e = ro_arg_stk[length(ro_arg_stk)];
            delete ro_arg_stk[length(ro_arg_stk)];
            if length(prev_e) > 0 {
                err = prev_e;
            } elif length(err) > 0 {
                sr = 4;
            }
            sign_is_complex = (sr == 5);
            if sr == 5 { sr = 4; }
            sign_of = sr;
        }
    }
}
