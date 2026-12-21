# Small bytecode VM for the .sl algorithm language.
#
# The bytecode is produced at build time by tools/dslc.py and lives in
# lib/vmprog.gs (packed Base-66).  The VM only does control flow, integers
# and native calls; all CAS work is delegated to lib/vm_dispatch.gs.


list vm_st;
list vm_rs;
list vm_scan;
list vm_pairs;

var vm_sp = 0;
var vm_fp = 1;
var vm_rsp = 0;
var vm_pc = 0;
var vm_ret = 0;
var vm_nat_out = 0;
var vm_steps = 0;
var vm_timed_out = 0;
var vm_depth = 0;
var vm_nat_base = 0;
list vm_bak_st;
list vm_bak_rs;
list vm_bak_meta;

proc vm_push_frame {
    local stlen = 0;
    local rslen = 0;
    if vm_depth > 0 {
        stlen = length(vm_st);
        local i = 1;
        until i > stlen {
            add vm_st[i] to vm_bak_st;
            i++;
        }
        rslen = length(vm_rs);
        i = 1;
        until i > rslen {
            add vm_rs[i] to vm_bak_rs;
            i++;
        }
    }
    add stlen to vm_bak_meta;
    add rslen to vm_bak_meta;
    add vm_sp to vm_bak_meta;
    add vm_fp to vm_bak_meta;
    add vm_rsp to vm_bak_meta;
    add vm_pc to vm_bak_meta;
    add vm_ret to vm_bak_meta;
    add vm_steps to vm_bak_meta;
    add vm_timed_out to vm_bak_meta;
    add lim_vname to vm_bak_meta;
    add MAX_VM_STEPS to vm_bak_meta;
    add vm_nat_base to vm_bak_meta;
    add ctb_depth to vm_bak_meta;
    vm_depth++;
    delete vm_st;
    delete vm_rs;
    delete vm_scan;
    delete vm_pairs;
}

proc vm_pop_frame {
    if vm_depth <= 0 {
        return 0;
    }
    vm_depth--;
    local mlen = length(vm_bak_meta);
    local base = mlen - 12;
    local stlen = vm_bak_meta[base];
    local rslen = vm_bak_meta[base + 1];
    local old_sp = vm_bak_meta[base + 2];
    local old_fp = vm_bak_meta[base + 3];
    local old_rsp = vm_bak_meta[base + 4];
    local old_pc = vm_bak_meta[base + 5];
    local old_ret = vm_bak_meta[base + 6];
    local old_steps = vm_bak_meta[base + 7];
    local old_to = vm_bak_meta[base + 8];
    lim_vname = vm_bak_meta[base + 9];
    MAX_VM_STEPS = vm_bak_meta[base + 10];
    vm_nat_base = vm_bak_meta[base + 11];
    local old_ctb_depth = vm_bak_meta[base + 12];
    if ctb_depth > old_ctb_depth {
        ctb_depth = old_ctb_depth;
    }
    local k = 1;
    until k > 13 {
        delete vm_bak_meta[length(vm_bak_meta)];
        k++;
    }
    delete vm_st;
    delete vm_rs;
    if vm_depth > 0 {
        local s0 = length(vm_bak_st) - stlen;
        local i = 1;
        until i > stlen {
            add vm_bak_st[s0 + i] to vm_st;
            i++;
        }
        i = 1;
        until i > stlen {
            delete vm_bak_st[length(vm_bak_st)];
            i++;
        }
        local r0 = length(vm_bak_rs) - rslen;
        i = 1;
        until i > rslen {
            add vm_bak_rs[r0 + i] to vm_rs;
            i++;
        }
        i = 1;
        until i > rslen {
            delete vm_bak_rs[length(vm_bak_rs)];
            i++;
        }
        vm_sp = old_sp;
        vm_fp = old_fp;
        vm_rsp = old_rsp;
        vm_pc = old_pc;
        vm_ret = old_ret;
        vm_steps = old_steps;
        vm_timed_out = old_to;
    } else {
        vm_sp = 0;
        vm_fp = 1;
        vm_rsp = 0;
        vm_pc = 0;
        vm_steps = 0;
    }
}

# ---------------------------------------------------------------- helpers

proc vm_hasx e {
    delete vm_scan;
    local sp = 0;
    if $e != 0 {
        sp++;
        add $e to vm_scan;
    }
    local found = 0;
    until sp == 0 or found == 1 {
        local x = vm_scan[sp];
        sp--;
        if x != 0 {
            local k = nd_kind[x];
            if k == K.Var and ("#" & nd_txt[x]) == ("#" & lim_vname) {
                found = 1;
            } elif k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp or k == K.Psi {
                sp++;
                if sp > length(vm_scan) { add nd_b[x] to vm_scan; } else { vm_scan[sp] = nd_b[x]; }
                sp++;
                if sp > length(vm_scan) { add nd_a[x] to vm_scan; } else { vm_scan[sp] = nd_a[x]; }
            } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Sgn or k == K.Unknown or k == K.Approx or (k >= K.Length and k <= K.Det) {
                sp++;
                if sp > length(vm_scan) { add nd_a[x] to vm_scan; } else { vm_scan[sp] = nd_a[x]; }
            } elif k == K.Vec or k == K.List {
                local cbase = nd_num[x];
                local cn = nd_den[x];
                local ci = 1;
                until ci > cn {
                    sp++;
                    if sp > length(vm_scan) { add ct_elems[cbase + ci - 1] to vm_scan; } else { vm_scan[sp] = ct_elems[cbase + ci - 1]; }
                    ci++;
                }
            }
        }
    }
    vm_hasx = found;
}

proc vm_same a, b {
    if $a == $b {
        vm_same = 1;
    } else {
        delete vm_pairs;
        local sp = 0;
        sp++; add $a to vm_pairs;
        sp++; add $b to vm_pairs;
        local ok = 1;
        until sp == 0 or ok == 0 {
            local y = vm_pairs[sp]; sp--;
            local x = vm_pairs[sp]; sp--;
            if x != y {
                if x == 0 or y == 0 {
                    ok = 0;
                } else {
                    local kx = nd_kind[x];
                    local ky = nd_kind[y];
                    if kx != ky {
                        ok = 0;
                    } elif kx == K.Num or kx == K.Float or kx == K.Inf or kx == K.Pi or kx == K.E or kx == K.EulerGamma or kx == K.UN or kx == K.I or kx == K.Bool or kx == K.Nil {
                        if nd_num[x] != nd_num[y] or nd_den[x] != nd_den[y] { ok = 0; }
                    } elif kx == K.BigFloat {
                        if nd_num[x] != nd_num[y] or ("#" & nd_txt[x]) != ("#" & nd_txt[y]) { ok = 0; }
                    } elif kx == K.Big or kx == K.Var {
                        if ("#" & nd_txt[x]) != ("#" & nd_txt[y]) { ok = 0; }
                    } elif kx == K.Add or kx == K.Mul or kx == K.PowE or kx == K.Psi {
                        sp++;
                        if sp > length(vm_pairs) { add nd_a[x] to vm_pairs; } else { vm_pairs[sp] = nd_a[x]; }
                        sp++;
                        if sp > length(vm_pairs) { add nd_a[y] to vm_pairs; } else { vm_pairs[sp] = nd_a[y]; }
                        sp++;
                        if sp > length(vm_pairs) { add nd_b[x] to vm_pairs; } else { vm_pairs[sp] = nd_b[x]; }
                        sp++;
                        if sp > length(vm_pairs) { add nd_b[y] to vm_pairs; } else { vm_pairs[sp] = nd_b[y]; }
                    } elif kx == K.Cmp {
                        if nd_num[x] != nd_num[y] { ok = 0; } else {
                            sp++;
                            if sp > length(vm_pairs) { add nd_a[x] to vm_pairs; } else { vm_pairs[sp] = nd_a[x]; }
                            sp++;
                            if sp > length(vm_pairs) { add nd_a[y] to vm_pairs; } else { vm_pairs[sp] = nd_a[y]; }
                            sp++;
                            if sp > length(vm_pairs) { add nd_b[x] to vm_pairs; } else { vm_pairs[sp] = nd_b[x]; }
                            sp++;
                            if sp > length(vm_pairs) { add nd_b[y] to vm_pairs; } else { vm_pairs[sp] = nd_b[y]; }
                        }
                    } elif kx == K.Pow or kx == K_ROOTOF {
                        if nd_num[x] != nd_num[y] { ok = 0; } else {
                            sp++;
                            if sp > length(vm_pairs) { add nd_a[x] to vm_pairs; } else { vm_pairs[sp] = nd_a[x]; }
                            sp++;
                            if sp > length(vm_pairs) { add nd_a[y] to vm_pairs; } else { vm_pairs[sp] = nd_a[y]; }
                        }
                    } elif kx == K.Unknown {
                        if ("#" & nd_txt[x]) != ("#" & nd_txt[y]) { ok = 0; } else {
                            sp++;
                            if sp > length(vm_pairs) { add nd_a[x] to vm_pairs; } else { vm_pairs[sp] = nd_a[x]; }
                            sp++;
                            if sp > length(vm_pairs) { add nd_a[y] to vm_pairs; } else { vm_pairs[sp] = nd_a[y]; }
                        }
                    } elif kx == K.Vec or kx == K.List {
                        local cn = nd_den[x];
                        if cn != nd_den[y] { ok = 0; } else {
                            local bx = nd_num[x];
                            local by = nd_num[y];
                            local ci = 1;
                            until ci > cn {
                                sp++;
                                if sp > length(vm_pairs) { add ct_elems[bx + ci - 1] to vm_pairs; } else { vm_pairs[sp] = ct_elems[bx + ci - 1]; }
                                sp++;
                                if sp > length(vm_pairs) { add ct_elems[by + ci - 1] to vm_pairs; } else { vm_pairs[sp] = ct_elems[by + ci - 1]; }
                                ci++;
                            }
                        }
                    } else {
                        sp++;
                        if sp > length(vm_pairs) { add nd_a[x] to vm_pairs; } else { vm_pairs[sp] = nd_a[x]; }
                        sp++;
                        if sp > length(vm_pairs) { add nd_a[y] to vm_pairs; } else { vm_pairs[sp] = nd_a[y]; }
                    }
                }
            }
        }
        vm_same = ok;
    }
}

proc vm_hasexplog e {
    delete vm_scan;
    local sp = 0;
    if $e != 0 {
        sp++;
        add $e to vm_scan;
    }
    local found = 0;
    until sp == 0 or found == 1 {
        local x = vm_scan[sp];
        sp--;
        if x != 0 {
            local k = nd_kind[x];
            if k == K.PowE or k == K.Exp or k == K.Ln or k == K.Log or k == K.Unknown {
                found = 1;
            } elif k == K.Add or k == K.Mul or k == K.Cmp or k == K.Psi {
                sp++;
                if sp > length(vm_scan) { add nd_b[x] to vm_scan; } else { vm_scan[sp] = nd_b[x]; }
                sp++;
                if sp > length(vm_scan) { add nd_a[x] to vm_scan; } else { vm_scan[sp] = nd_a[x]; }
            } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Sgn or k == K.Approx or (k >= K.Length and k <= K.Det) {
                sp++;
                if sp > length(vm_scan) { add nd_a[x] to vm_scan; } else { vm_scan[sp] = nd_a[x]; }
            } elif k == K.Vec or k == K.List {
                local cbase = nd_num[x];
                local cn = nd_den[x];
                local ci = 1;
                until ci > cn {
                    sp++;
                    if sp > length(vm_scan) { add ct_elems[cbase + ci - 1] to vm_scan; } else { vm_scan[sp] = ct_elems[cbase + ci - 1]; }
                    ci++;
                }
            }
        }
    }
    vm_hasexplog = found;
}

proc vm_ln1p u, n {
    mk_num 0, 1;
    local sum = mk_num;
    local k = 1;
    until k > $n {
        mk_pow $u, k;
        local p = mk_pow;
        mk_num k, 1;
        local d = mk_num;
        mk_pow d, -1;
        local inv = mk_pow;
        mk_mul p, inv;
        local term = mk_mul;
        if k % 2 == 0 {
            mk_neg term;
            term = mk_neg;
        }
        if sum == 0 { sum = term; } else { mk_add sum, term; sum = mk_add; }
        k++;
    }
    vm_hasexplog sum;
    if vm_hasexplog == 1 {
        vm_ln1p = sum;
    } else {
        err = "";
        rules_simplify sum;
        if err != "" { vm_ln1p = 0; } else { vm_ln1p = rules_simplify; }
    }
}

proc vm_alg e {
    err = "";
    limit_inf_lead $e, lim_vname;
    if li_ok {
        li_ok = false;
        vm_alg = li_result;
    } else {
        vm_alg = 0;
    }
    err = "";
}

proc vm_isnode e {
    if $e == 0 {
        vm_isnode = 0;
    } elif $e > node_count or $e < 0 {
        vm_isnode = 0;
    } else {
        local k = nd_kind[$e];
        if k == "" {
            vm_isnode = 0;
        } elif k < 0 or k > K_ROOTOF {
            vm_isnode = 0;
        } else {
            vm_isnode = 1;
        }
    }
}

# ---------------------------------------------------------------- natives

%include lib/vm_dispatch

# ---------------------------------------------------------------- bytecode unpack & loop

nowarp proc vm_unpack_bc {
    delete vm_bc;
    delete vm_arg;
    local npk = length(vm_bc_pk);
    local pk_i = 1;
    local st = 0;
    local rem = 0;
    local acc = 0;
    local off = 0;
    local neg = 0;
    local is_arg = 0;
    local val = 0;
    until pk_i > npk {
        local seg = vm_bc_pk[pk_i];
        local slen = length(seg);
        local pos = 1;
        until pos > slen {
            local d = (seg[pos] in vm_bc_tab) - 1;
            pos++;
            if st == 0 {
                if d <= 53 {
                    if neg == 1 { val = 0 - d; neg = 0; }
                    else { val = d; }
                    if is_arg == 0 { add val to vm_bc; is_arg = 1; }
                    else { add val to vm_arg; is_arg = 0; }
                } elif d <= 61 {
                    acc = d - 54;
                    off = 54;
                    rem = 1;
                    st = 1;
                } elif d == 62 {
                    acc = 0;
                    off = 582;
                    rem = 2;
                    st = 1;
                } elif d == 63 {
                    acc = 0;
                    off = 0;
                    rem = 3;
                    st = 1;
                } elif d == 64 {
                    st = 2;
                } else {
                    neg = 1 - neg;
                }
            } elif st == 1 {
                acc = acc * 66 + d;
                rem--;
                if rem == 0 {
                    acc = acc + off;
                    if neg == 1 { val = 0 - acc; neg = 0; }
                    else { val = acc; }
                    if is_arg == 0 { add val to vm_bc; is_arg = 1; }
                    else { add val to vm_arg; is_arg = 0; }
                    st = 0;
                }
            } else {
                acc = 0;
                off = 0;
                rem = d;
                st = 1;
            }
        }
        pk_i++;
    }
}

proc vm_run fi {
    if length(vm_bc) == 0 { vm_unpack_bc; }
    err = "";
    vm_timed_out = 0;
    vm_pc = vm_fn_addr[$fi];
    vm_steps = 0;
    vm_fp = 1;
    vm_sp = vm_fn_argc[$fi];
    vm_rsp = 0;
    vm_ret = 0;
    local lc = vm_fn_lc[$fi];
    until vm_sp >= lc {
        vm_sp++;
        if vm_sp > length(vm_st) { add 0 to vm_st; } else { vm_st[vm_sp] = 0; }
    }
    local op = 0;
    local arg = 0;
    local b = 0;
    local sc = 0;
    local rv = 0;
    local na = 0;
    until vm_pc == 0 {
        vm_steps = vm_steps + 1;
        if vm_steps > MAX_VM_STEPS {
            vm_pc = 0;
            vm_ret = 0;
            vm_timed_out = 1;
            set_err "表达式过大";
        } else {
            op = vm_bc[vm_pc];
            arg = vm_arg[vm_pc];
            vm_pc = vm_pc + 1;
            if op == OP_LOAD_L {
                vm_sp++;
                if vm_sp > length(vm_st) { add vm_st[vm_fp + arg] to vm_st; } else { vm_st[vm_sp] = vm_st[vm_fp + arg]; }
            } elif op == OP_PUSH_I {
                vm_sp++;
                if vm_sp > length(vm_st) { add arg to vm_st; } else { vm_st[vm_sp] = arg; }
            } elif op == OP_ADD {
                b = vm_st[vm_sp];
                vm_sp--;
                vm_st[vm_sp] = vm_st[vm_sp] + b;
            } elif op == OP_CALL {
                na = vm_fn_argc[arg];
                vm_rsp = vm_rsp + 2;
                if vm_rsp > length(vm_rs) {
                    add vm_fp to vm_rs;
                    add vm_pc to vm_rs;
                } else {
                    vm_rs[vm_rsp - 1] = vm_fp;
                    vm_rs[vm_rsp] = vm_pc;
                }
                vm_fp = vm_sp - na + 1;
                lc = vm_fn_lc[arg];
                until vm_sp >= vm_fp + lc - 1 {
                    vm_sp++;
                    if vm_sp > length(vm_st) { add 0 to vm_st; } else { vm_st[vm_sp] = 0; }
                }
                vm_pc = vm_fn_addr[arg];
            } elif op == OP_JZ {
                b = vm_st[vm_sp];
                vm_sp--;
                if b == 0 { vm_pc = arg; }
            } elif op == OP_PUSH_K {
                vm_sp++;
                if vm_sp > length(vm_st) { add vm_k[arg] to vm_st; } else { vm_st[vm_sp] = vm_k[arg]; }
            } elif op == OP_STORE_L {
                vm_st[vm_fp + arg] = vm_st[vm_sp];
                vm_sp--;
            } elif op == OP_RET {
                rv = vm_st[vm_sp];
                sc = vm_fp;
                if vm_rsp == 0 {
                    vm_ret = rv;
                    vm_pc = 0;
                } else {
                    vm_pc = vm_rs[vm_rsp];
                    vm_fp = vm_rs[vm_rsp - 1];
                    vm_rsp = vm_rsp - 2;
                    vm_st[sc] = rv;
                    vm_sp = sc;
                }
            } elif op == OP_SUB {
                b = vm_st[vm_sp];
                vm_sp--;
                vm_st[vm_sp] = vm_st[vm_sp] - b;
            } elif op == OP_MUL {
                b = vm_st[vm_sp];
                vm_sp--;
                vm_st[vm_sp] = vm_st[vm_sp] * b;
            } elif op == OP_DIV {
                b = vm_st[vm_sp];
                vm_sp--;
                vm_st[vm_sp] = vm_st[vm_sp] / b;
            } elif op == OP_NATIVE {
                vm_nat_base = vm_sp - vm_nat_argc[arg] + 1;
                vm_native arg, vm_nat_base;
                if err != "" {
                    vm_ret = 0;
                    vm_pc = 0;
                } else {
                    vm_sp = vm_nat_base;
                    if vm_sp > length(vm_st) { add vm_nat_out to vm_st; } else { vm_st[vm_sp] = vm_nat_out; }
                }
            } elif op == OP_JMP {
                vm_pc = arg;
            } elif op == OP_JNZ {
                b = vm_st[vm_sp];
                vm_sp--;
                if b != 0 { vm_pc = arg; }
            } elif op == OP_EQ {
                b = vm_st[vm_sp];
                vm_sp--;
                if (vm_st[vm_sp] & "") == "NaN" or (b & "") == "NaN" { vm_st[vm_sp] = 0; }
                elif vm_st[vm_sp] == b { vm_st[vm_sp] = 1; } else { vm_st[vm_sp] = 0; }
            } elif op == OP_NE {
                b = vm_st[vm_sp];
                vm_sp--;
                if (vm_st[vm_sp] & "") == "NaN" or (b & "") == "NaN" { vm_st[vm_sp] = 1; }
                elif vm_st[vm_sp] != b { vm_st[vm_sp] = 1; } else { vm_st[vm_sp] = 0; }
            } elif op == OP_LT {
                b = vm_st[vm_sp];
                vm_sp--;
                if (vm_st[vm_sp] & "") == "NaN" or (b & "") == "NaN" { vm_st[vm_sp] = 0; }
                elif vm_st[vm_sp] < b { vm_st[vm_sp] = 1; } else { vm_st[vm_sp] = 0; }
            } elif op == OP_LE {
                b = vm_st[vm_sp];
                vm_sp--;
                if (vm_st[vm_sp] & "") == "NaN" or (b & "") == "NaN" { vm_st[vm_sp] = 0; }
                elif vm_st[vm_sp] <= b { vm_st[vm_sp] = 1; } else { vm_st[vm_sp] = 0; }
            } elif op == OP_GT {
                b = vm_st[vm_sp];
                vm_sp--;
                if (vm_st[vm_sp] & "") == "NaN" or (b & "") == "NaN" { vm_st[vm_sp] = 0; }
                elif vm_st[vm_sp] > b { vm_st[vm_sp] = 1; } else { vm_st[vm_sp] = 0; }
            } elif op == OP_GE {
                b = vm_st[vm_sp];
                vm_sp--;
                if (vm_st[vm_sp] & "") == "NaN" or (b & "") == "NaN" { vm_st[vm_sp] = 0; }
                elif vm_st[vm_sp] >= b { vm_st[vm_sp] = 1; } else { vm_st[vm_sp] = 0; }
            } elif op == OP_MOD {
                b = vm_st[vm_sp];
                vm_sp--;
                vm_st[vm_sp] = vm_st[vm_sp] % b;
            } elif op == OP_NEG {
                vm_st[vm_sp] = 0 - vm_st[vm_sp];
            } elif op == OP_NOT {
                if vm_st[vm_sp] == 0 { vm_st[vm_sp] = 1; } else { vm_st[vm_sp] = 0; }
            } elif op == OP_AND {
                b = vm_st[vm_sp];
                vm_sp--;
                if vm_st[vm_sp] != 0 and b != 0 { vm_st[vm_sp] = 1; } else { vm_st[vm_sp] = 0; }
            } elif op == OP_OR {
                b = vm_st[vm_sp];
                vm_sp--;
                if vm_st[vm_sp] != 0 or b != 0 { vm_st[vm_sp] = 1; } else { vm_st[vm_sp] = 0; }
            } elif op == OP_POP {
                vm_sp--;
            } elif op == OP_DUP {
                vm_sp++;
                if vm_sp > length(vm_st) { add vm_st[vm_sp - 1] to vm_st; } else { vm_st[vm_sp] = vm_st[vm_sp - 1]; }
            } elif op == OP_HALT {
                vm_pc = 0;
            } else {
                vm_pc = 0;
            }
        }
    }
    vm_run = vm_ret;
}

proc vm_gruntz e, vname {
    vm_push_frame;
    lim_vname = $vname;
    add $e to vm_st;
    vm_ret = 0;
    err = "";
    vm_run VM_ENTRY;
    local res = vm_ret;
    local timed = vm_timed_out;
    vm_pop_frame;
    vm_gruntz = res;
    if err != "" and timed == 0 and node_count < MAX_NODES and ("#" & err) != "#表达式过大" {
        err = "";
    }
}

# Run the solve script.  Unlike vm_gruntz, errors raised by the DSL must be
# propagated to the caller so api.gs can report them.
func vm_solve() {
    vm_push_frame;
    vm_ret = 0;
    err = "";
    # The 2x2 nonlinear path scans many Newton starts; the default step cap
    # is sized for single-expression algorithms.
    if MAX_VM_STEPS < 3000000 {
        MAX_VM_STEPS = 3000000;
    }
    vm_run VM_ENTRY_SOLVE;
    local res = vm_ret;
    vm_pop_frame;
    return res;
}

func vm_symsum(e, b, en, v) {
    vm_push_frame;
    add $e to vm_st;
    add $b to vm_st;
    add $en to vm_st;
    add $v to vm_st;
    lim_vname = norm_ident($v);
    vm_ret = 0;
    err = "";
    vm_run VM_ENTRY_SYMSUM;
    local res = vm_ret;
    vm_pop_frame;
    return res;
}

func vm_integrate(e, v) {
    vm_push_frame;
    integ_depth = 0;
    add $e to vm_st;
    add $v to vm_st;
    lim_vname = norm_ident($v);
    vm_ret = 0;
    err = "";
    vm_run VM_ENTRY_INTEGRATE;
    local res = vm_ret;
    integ_depth = 0;
    vm_pop_frame;
    return res;
}

func vm_lsolve(mat) {
    vm_push_frame;
    add $mat to vm_st;
    vm_ret = 0;
    err = "";
    vm_run VM_ENTRY_LSOLVE;
    local res = vm_ret;
    vm_pop_frame;
    return res;
}

func vm_series(e, v, p, ord) {
    vm_push_frame;
    add $e to vm_st;
    add $v to vm_st;
    add $p to vm_st;
    add $ord to vm_st;
    lim_vname = norm_ident($v);
    vm_ret = 0;
    err = "";
    vm_run VM_ENTRY_SERIES;
    local res = vm_ret;
    vm_pop_frame;
    return res;
}

func vm_number(op, a, b, c) {
    vm_push_frame;
    add $op to vm_st;
    add $a to vm_st;
    add $b to vm_st;
    add $c to vm_st;
    vm_ret = 0;
    err = "";
    vm_run VM_ENTRY_NUMBER;
    local res = vm_ret;
    vm_pop_frame;
    return res;
}

func vm_groebner() {
    vm_push_frame;
    vm_ret = 0;
    err = "";
    vm_run VM_ENTRY_GROEBNER;
    local res = vm_ret;
    vm_pop_frame;
    return res;
}

func vm_alg_run(op, a, b, c) {
    if ("#" & err) == "#表达式过大" { return 0; }
    vm_push_frame;
    if $op >= 28 and MAX_VM_STEPS < 1000000 {
        MAX_VM_STEPS = 1000000;
    }
    add $op to vm_st;
    add $a to vm_st;
    add $b to vm_st;
    add $c to vm_st;
    vm_ret = 0;
    err = "";
    vm_run VM_ENTRY_ALG_MAIN;
    local res = vm_ret;
    local timed = vm_timed_out;
    vm_pop_frame;
    if timed != 0 or node_count >= MAX_NODES or ("#" & err) == "#表达式过大" {
        err = "";
        set_err "表达式过大";
        return 0;
    }
    return res;
}

func vm_csolve(e, v) {
    vm_push_frame;
    add $e to vm_st;
    add $v to vm_st;
    vm_ret = 0;
    err = "";
    vm_run VM_ENTRY_CSOLVE;
    local res = vm_ret;
    vm_pop_frame;
    return res;
}

func vm_series_aux(op, a, b, c) {
    vm_push_frame;
    if MAX_VM_STEPS < 500000 {
        MAX_VM_STEPS = 500000;
    }
    add $op to vm_st;
    add $a to vm_st;
    add $b to vm_st;
    add $c to vm_st;
    vm_ret = 0;
    err = "";
    vm_run VM_ENTRY_SERIES_AUX;
    local res = vm_ret;
    vm_pop_frame;
    return res;
}

list vm_guard_stk;

func vm_linalg(op, a, b) {
    if ("#" & err) == "#表达式过大" { return 0; }
    add la_depth to vm_guard_stk;
    vm_push_frame;
    if MAX_VM_STEPS < 1000000 { MAX_VM_STEPS = 1000000; }
    add $op to vm_st;
    add $a to vm_st;
    add $b to vm_st;
    vm_ret = 0;
    err = "";
    vm_run VM_ENTRY_LINALG_MAIN;
    local res = vm_ret;
    local timed = vm_timed_out;
    local sla = vm_guard_stk[length(vm_guard_stk)];
    delete vm_guard_stk[length(vm_guard_stk)];
    until la_depth <= sla { la_pop_matrix; }
    vm_pop_frame;
    if timed != 0 or node_count >= MAX_NODES or ("#" & err) == "#表达式过大" {
        err = "";
        set_err "表达式过大";
        return 0;
    }
    return res;
}

func vm_ineq(op, a, b) {
    if ("#" & err) == "#表达式过大" { return 0; }
    add iq_f_depth to vm_guard_stk;
    vm_push_frame;
    if MAX_VM_STEPS < 1000000 { MAX_VM_STEPS = 1000000; }
    add $op to vm_st;
    add $a to vm_st;
    add $b to vm_st;
    vm_ret = 0;
    err = "";
    vm_run VM_ENTRY_INEQ_MAIN;
    local res = vm_ret;
    local timed = vm_timed_out;
    local siq = vm_guard_stk[length(vm_guard_stk)];
    delete vm_guard_stk[length(vm_guard_stk)];
    until iq_f_depth <= siq { iq_pop_frame; }
    vm_pop_frame;
    if timed != 0 or node_count >= MAX_NODES or ("#" & err) == "#表达式过大" {
        err = "";
        set_err "表达式过大";
        return 0;
    }
    return res;
}

func vm_laplace(op, f, tv, sv) {
    if ("#" & err) == "#表达式过大" { return 0; }
    add la_depth to vm_guard_stk;
    add err to vm_guard_stk;
    vm_push_frame;
    if MAX_VM_STEPS < 1000000 { MAX_VM_STEPS = 1000000; }
    add $op to vm_st;
    add $f to vm_st;
    add $tv to vm_st;
    add $sv to vm_st;
    vm_ret = 0;
    if $op <= 2 or $op == 11 { err = ""; }
    vm_run VM_ENTRY_LAPLACE_MAIN;
    local res = vm_ret;
    local timed = vm_timed_out;
    local serr = vm_guard_stk[length(vm_guard_stk)];
    delete vm_guard_stk[length(vm_guard_stk)];
    local sla = vm_guard_stk[length(vm_guard_stk)];
    delete vm_guard_stk[length(vm_guard_stk)];
    if $op >= 18 and $op <= 21 { as_forget_var "__dflim"; }
    until la_depth <= sla { la_pop_matrix; }
    vm_pop_frame;
    if timed != 0 or node_count >= MAX_NODES or ("#" & err) == "#表达式过大" {
        err = "";
        set_err "表达式过大";
        return 0;
    }
    if $op >= 3 and $op != 11 { err = serr; }
    return res;
}
