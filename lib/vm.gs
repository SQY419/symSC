# Small bytecode VM for the .sl algorithm language.
#
# The bytecode is produced at build time by tools/dslc.py and lives in
# lib/vmprog.gs.  The VM only does control flow, integers and native calls;
# all CAS work is delegated to the native_* dispatch below.


list vm_st;
list vm_rs;
list vm_dbg;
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
    vm_depth++;
    delete vm_st;
    delete vm_rs;
    delete vm_scan;
    delete vm_pairs;
    if vm_depth == 1 {
        delete vm_dbg;
    }
}

proc vm_pop_frame {
    if vm_depth <= 0 {
        return 0;
    }
    vm_depth--;
    local mlen = length(vm_bak_meta);
    local base = mlen - 10;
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
    local k = 1;
    until k > 11 {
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
    sp++;
    add $e to vm_scan;
    local found = 0;
    until sp == 0 or found == 1 {
        local x = vm_scan[sp];
        sp--;
        local k = nd_kind[x];
        if k == K.Var and nd_txt[x] == lim_vname {
            found = 1;
        } elif k == K.Add or k == K.Mul or k == K.PowE {
            sp++;
            if sp > length(vm_scan) { add nd_b[x] to vm_scan; } else { vm_scan[sp] = nd_b[x]; }
            sp++;
            if sp > length(vm_scan) { add nd_a[x] to vm_scan; } else { vm_scan[sp] = nd_a[x]; }
        } elif k == K.Pow or k == K.Sqrt or k == K.Abs or k == K.Exp or k == K.Ln or k == K.Log or k == K.Sgn or (k >= K.Sin and k <= K.Atan) {
            sp++;
            if sp > length(vm_scan) { add nd_a[x] to vm_scan; } else { vm_scan[sp] = nd_a[x]; }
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
                local kx = nd_kind[x];
                local ky = nd_kind[y];
                if kx != ky {
                    ok = 0;
                } elif kx == K.Num or kx == K.Float or kx == K.BigFloat or kx == K.Inf or kx == K.Pi or kx == K.E or kx == K.UN or kx == K.I or kx == K.Bool or kx == K.Nil {
                    if nd_num[x] != nd_num[y] or nd_den[x] != nd_den[y] { ok = 0; }
                } elif kx == K.Big {
                    if nd_txt[x] != nd_txt[y] { ok = 0; }
                } elif kx == K.Var {
                    if nd_txt[x] != nd_txt[y] { ok = 0; }
                } elif kx == K.Add or kx == K.Mul or kx == K.PowE {
                    sp++;
                    if sp > length(vm_pairs) { add nd_a[x] to vm_pairs; } else { vm_pairs[sp] = nd_a[x]; }
                    sp++;
                    if sp > length(vm_pairs) { add nd_a[y] to vm_pairs; } else { vm_pairs[sp] = nd_a[y]; }
                    sp++;
                    if sp > length(vm_pairs) { add nd_b[x] to vm_pairs; } else { vm_pairs[sp] = nd_b[x]; }
                    sp++;
                    if sp > length(vm_pairs) { add nd_b[y] to vm_pairs; } else { vm_pairs[sp] = nd_b[y]; }
                } elif kx == K.Pow {
                    if nd_num[x] != nd_num[y] { ok = 0; } else {
                        sp++;
                        if sp > length(vm_pairs) { add nd_a[x] to vm_pairs; } else { vm_pairs[sp] = nd_a[x]; }
                        sp++;
                        if sp > length(vm_pairs) { add nd_a[y] to vm_pairs; } else { vm_pairs[sp] = nd_a[y]; }
                    }
                } elif kx == K.Unknown {
                    if nd_txt[x] != nd_txt[y] { ok = 0; } else {
                        sp++;
                        if sp > length(vm_pairs) { add nd_a[x] to vm_pairs; } else { vm_pairs[sp] = nd_a[x]; }
                        sp++;
                        if sp > length(vm_pairs) { add nd_a[y] to vm_pairs; } else { vm_pairs[sp] = nd_a[y]; }
                    }
                } else {
                    sp++;
                    if sp > length(vm_pairs) { add nd_a[x] to vm_pairs; } else { vm_pairs[sp] = nd_a[x]; }
                    sp++;
                    if sp > length(vm_pairs) { add nd_a[y] to vm_pairs; } else { vm_pairs[sp] = nd_a[y]; }
                }
            }
        }
        vm_same = ok;
    }
}

proc vm_hasexplog e {
    delete vm_scan;
    local sp = 0;
    sp++;
    add $e to vm_scan;
    local found = 0;
    until sp == 0 or found == 1 {
        local x = vm_scan[sp];
        sp--;
        local k = nd_kind[x];
        if k == K.PowE or k == K.Exp or k == K.Ln or k == K.Log or k == K.Unknown {
            found = 1;
        } elif k == K.Add or k == K.Mul {
            sp++;
            if sp > length(vm_scan) { add nd_b[x] to vm_scan; } else { vm_scan[sp] = nd_b[x]; }
            sp++;
            if sp > length(vm_scan) { add nd_a[x] to vm_scan; } else { vm_scan[sp] = nd_a[x]; }
        } elif k == K.Pow or k == K.Sqrt or k == K.Abs or (k >= K.Sin and k <= K.Atan) {
            sp++;
            if sp > length(vm_scan) { add nd_a[x] to vm_scan; } else { vm_scan[sp] = nd_a[x]; }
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
        } elif k < 0 or k > K.I {
            vm_isnode = 0;
        } else {
            vm_isnode = 1;
        }
    }
}

# ---------------------------------------------------------------- natives

proc vm_native id, base {
    local a = 0;
    local b = 0;
    if $id == NAT_NK {
        vm_nat_out = nd_kind[vm_st[$base]];
    } elif $id == NAT_NA {
        vm_nat_out = nd_a[vm_st[$base]];
    } elif $id == NAT_NB {
        vm_nat_out = nd_b[vm_st[$base]];
    } elif $id == NAT_NNUM {
        vm_nat_out = nd_num[vm_st[$base]];
    } elif $id == NAT_NDEN {
        vm_nat_out = nd_den[vm_st[$base]];
    } elif $id == NAT_NTXT {
        vm_nat_out = nd_txt[vm_st[$base]];
    } elif $id == NAT_ISVAR {
        if nd_kind[vm_st[$base]] == K.Var and nd_txt[vm_st[$base]] == vm_st[$base + 1] { vm_nat_out = 1; } else { vm_nat_out = 0; }
    } elif $id == NAT_ISLIMVAR {
        if nd_kind[vm_st[$base]] == K.Var and nd_txt[vm_st[$base]] == lim_vname { vm_nat_out = 1; } else { vm_nat_out = 0; }
    } elif $id == NAT_ISKIND {
        if nd_kind[vm_st[$base]] == vm_st[$base + 1] { vm_nat_out = 1; } else { vm_nat_out = 0; }
    } elif $id == NAT_ISNUM {
        local kk = nd_kind[vm_st[$base]];
        if kk == K.Num or kk == K.Float or kk == K.Big or kk == K.BigFloat or kk == K.Pi or kk == K.E { vm_nat_out = 1; } else { vm_nat_out = 0; }
    } elif $id == NAT_ISINF {
        if nd_kind[vm_st[$base]] == K.Inf { vm_nat_out = 1; } else { vm_nat_out = 0; }
    } elif $id == NAT_ISZERO {
        vm_nat_out = is_zero(vm_st[$base]);
    } elif $id == NAT_ISONE {
        vm_nat_out = is_one(vm_st[$base]);
    } elif $id == NAT_ISNODE {
        vm_isnode vm_st[$base];
        vm_nat_out = vm_isnode;
    } elif $id == NAT_HASX {
        vm_hasx vm_st[$base];
        vm_nat_out = vm_hasx;
    } elif $id == NAT_HASEXPLOG {
        vm_hasexplog vm_st[$base];
        vm_nat_out = vm_hasexplog;
    } elif $id == NAT_SAME {
        vm_same vm_st[$base], vm_st[$base + 1];
        vm_nat_out = vm_same;
    } elif $id == NAT_SIMP {
        err = "";
        rules_simplify vm_st[$base];
        if err != "" { vm_nat_out = 0; } else { vm_nat_out = rules_simplify; }
    } elif $id == NAT_ALG {
        vm_alg vm_st[$base];
        vm_nat_out = vm_alg;
    } elif $id == NAT_LIM_ALG {
        vm_alg vm_st[$base];
        vm_nat_out = vm_alg;
    } elif $id == NAT_SIGN {
        sign_of vm_st[$base];
        vm_nat_out = sign_of;
    } elif $id == NAT_PR {
        pr_expr vm_st[$base];
        vm_nat_out = pr_out;
    } elif $id == NAT_MKNUM {
        mk_num vm_st[$base], vm_st[$base + 1];
        vm_nat_out = mk_num;
    } elif $id == NAT_MKVAR {
        mk_var vm_st[$base];
        vm_nat_out = mk_var;
    } elif $id == NAT_MKBIG {
        mk_big vm_st[$base];
        vm_nat_out = mk_big;
    } elif $id == NAT_MKADD {
        mk_add vm_st[$base], vm_st[$base + 1];
        vm_nat_out = mk_add;
    } elif $id == NAT_MKMUL {
        mk_mul vm_st[$base], vm_st[$base + 1];
        vm_nat_out = mk_mul;
    } elif $id == NAT_MKPOW {
        mk_pow vm_st[$base], vm_st[$base + 1];
        vm_nat_out = mk_pow;
    } elif $id == NAT_MKPOWEXPR {
        mk_pow_expr vm_st[$base], vm_st[$base + 1];
        vm_nat_out = mk_pow_expr;
    } elif $id == NAT_MKLN {
        mk_func K.Ln, vm_st[$base];
        vm_nat_out = mk_func;
    } elif $id == NAT_MKEXP {
        mk_func K.Exp, vm_st[$base];
        vm_nat_out = mk_func;
    } elif $id == NAT_MKSQRT {
        mk_func K.Sqrt, vm_st[$base];
        vm_nat_out = mk_func;
    } elif $id == NAT_MKNEG {
        mk_neg vm_st[$base];
        vm_nat_out = mk_neg;
    } elif $id == NAT_LN1P {
        vm_ln1p vm_st[$base], vm_st[$base + 1];
        vm_nat_out = vm_ln1p;
    } elif $id == NAT_MKINF {
        mk_inf vm_st[$base];
        vm_nat_out = mk_inf;
    } elif $id == NAT_CONST_E {
        mk_var "e";
        vm_nat_out = mk_var;
    } elif $id == NAT_CONST_PI {
        mk_var "pi";
        vm_nat_out = mk_var;
    } elif $id == NAT_DBG {
        add vm_st[$base] to vm_dbg;
        vm_nat_out = 0;
    } elif $id == NAT_MKFACTOR {
        mk_mul vm_st[$base], vm_st[$base + 1];
        vm_nat_out = mk_mul;
    } elif $id == NAT_DIV_ALG {
        mk_pow vm_st[$base + 1], -1;
        local inv = mk_pow;
        mk_mul vm_st[$base], inv;
        vm_nat_out = mk_mul;
    } elif $id == NAT_SOLVE_N {
        vm_nat_out = solve_neq;
    } elif $id == NAT_SOLVE_EQ {
        vm_nat_out = solve_eqs[vm_st[$base]];
    } elif $id == NAT_SOLVE_VAR_N {
        vm_nat_out = solve_nvars;
    } elif $id == NAT_SOLVE_VAR {
        vm_nat_out = solve_vars[vm_st[$base]];
    } elif $id == NAT_POLY_PREP {
        vm_nat_out = solve_prep_single(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_POLY_DEG {
        vm_nat_out = solve_deg;
    } elif $id == NAT_POLY_COEF {
        vm_nat_out = solve_poly_coef(vm_st[$base]);
    } elif $id == NAT_SYS_PREP {
        vm_nat_out = solve_prep_system();
    } elif $id == NAT_SYS_ROWS {
        vm_nat_out = solve_rows;
    } elif $id == NAT_SYS_COLS {
        vm_nat_out = solve_cols;
    } elif $id == NAT_SYS_GET {
        local sr = vm_st[$base];
        local sc = vm_st[$base + 1];
        vm_nat_out = solve_mat[(sr - 1) * solve_cols + sc];
    } elif $id == NAT_SYS_SET {
        local sr = vm_st[$base];
        local sc = vm_st[$base + 1];
        solve_mat[(sr - 1) * solve_cols + sc] = vm_st[$base + 2];
        vm_nat_out = 0;
    } elif $id == NAT_SYS_RHS {
        vm_nat_out = solve_rhs[vm_st[$base]];
    } elif $id == NAT_SYS_SET_RHS {
        solve_rhs[vm_st[$base]] = vm_st[$base + 1];
        vm_nat_out = 0;
    } elif $id == NAT_SYS_X_SET {
        solve_x[vm_st[$base]] = vm_st[$base + 1];
        vm_nat_out = 0;
    } elif $id == NAT_SYS_X_GET {
        vm_nat_out = solve_x[vm_st[$base]];
    } elif $id == NAT_LIST_BEGIN {
        ctb_begin K.List;
        vm_nat_out = 0;
    } elif $id == NAT_LIST_ADD {
        ctb_add vm_st[$base];
        vm_nat_out = 0;
    } elif $id == NAT_LIST_END {
        ctb_end;
        vm_nat_out = ctb_out;
    } elif $id == NAT_SOLVE_SIMP {
        vm_nat_out = solve_simp(vm_st[$base]);
    } elif $id == NAT_SOLVE_ERR {
        set_err vm_st[$base];
        vm_nat_out = 0;
    } elif $id == NAT_SOLVE_FACTOR_PREP {
        vm_nat_out = solve_factor_prep(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_SOLVE_FACTOR_COUNT {
        vm_nat_out = solve_factor_count();
    } elif $id == NAT_SOLVE_FACTOR {
        vm_nat_out = solve_factor(vm_st[$base]);
    } elif $id == NAT_SOLVE_MERGE {
        vm_nat_out = solve_merge(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_SOLVE_SORT {
        vm_nat_out = solve_sort(vm_st[$base]);
    } elif $id == NAT_SOLVE_ROOT {
        vm_nat_out = solve_root(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_SOLVE_BEGIN {
        solve_begin vm_st[$base];
        vm_nat_out = 0;
    } elif $id == NAT_SOLVE_PREP {
        vm_nat_out = solve_prep(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
    } elif $id == NAT_SOLVE_BRANCH_COUNT {
        vm_nat_out = solve_branch_count(vm_st[$base]);
    } elif $id == NAT_SOLVE_BRANCH {
        vm_nat_out = solve_branch(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_SOLVE_U {
        vm_nat_out = solve_u();
    } elif $id == NAT_SOLVE_SUBMODE {
        vm_nat_out = solve_submode();
    } elif $id == NAT_SOLVE_UVAL {
        vm_nat_out = solve_uval();
    } elif $id == NAT_SOLVE_RU {
        vm_nat_out = solve_ru();
    } elif $id == NAT_SOLVE_POLY_EXPR {
        vm_nat_out = solve_poly_expr();
    } elif $id == NAT_SOLVE_ATOM_COUNT {
        vm_nat_out = solve_atom_count();
    } elif $id == NAT_SOLVE_POLY_RESET {
        vm_nat_out = solve_poly_reset();
    } elif $id == NAT_SOLVE_ATOM_SUBST {
        solve_atom_subst vm_st[$base];
        vm_nat_out = solve_atom_subst;
    } elif $id == NAT_SOLVE_NUMERIC {
        vm_nat_out = solve_numeric(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_SOLVE_NUMERIC_LIST {
        vm_nat_out = solve_numeric_list();
    } elif $id == NAT_SOLVE_UNSUPPORTED {
        vm_nat_out = solve_unsupported();
    } elif $id == NAT_SOLVE_DIRECT_COUNT {
        vm_nat_out = solve_direct_count();
    } elif $id == NAT_SOLVE_DIRECT_LIST {
        vm_nat_out = solve_direct_list();
    } elif $id == NAT_SOLVE_INVERT_ONE {
        solve_invert_one vm_st[$base], vm_st[$base + 1], vm_st[$base + 2], vm_st[$base + 3];
        vm_nat_out = solve_invert_one;
    } elif $id == NAT_SOLVE_INVERT_LIST {
        solve_invert_list vm_st[$base], vm_st[$base + 1], vm_st[$base + 2], vm_st[$base + 3];
        vm_nat_out = solve_invert_list;
    } elif $id == NAT_SOLVE_FILTER {
        solve_filter vm_st[$base], vm_st[$base + 1], vm_st[$base + 2];
        vm_nat_out = solve_filter;
    } elif $id == NAT_SYS_SUBST {
        vm_nat_out = sys_subst(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
    } elif $id == NAT_SYS_ISO {
        vm_nat_out = sys_iso(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_SYS_HAS_FLOAT {
        vm_nat_out = sys_has_float(vm_st[$base]);
    } elif $id == NAT_SYS_EVAL {
        vm_nat_out = sys_eval(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2], vm_st[$base + 3], vm_st[$base + 4]);
    } elif $id == NAT_SYS_EVAL_OK {
        vm_nat_out = sys_eval_ok();
    } elif $id == NAT_SYS_LIST_AT {
        vm_nat_out = sys_list_at(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_SYS_MK_FLOAT {
        vm_nat_out = sys_mk_float(vm_st[$base]);
    } elif $id == NAT_SYS_HAS_TRIG {
        vm_nat_out = sys_has_trig(vm_st[$base]);
    } elif $id == NAT_SYM_PREP {
        vm_nat_out = sym_prep(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_SYM_DEG {
        vm_nat_out = sym_deg();
    } elif $id == NAT_SYM_COEF {
        vm_nat_out = sym_coef(vm_st[$base]);
    } elif $id == NAT_SYM_FAUL_COEF {
        vm_nat_out = sym_faul_coef(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_SYM_SIMP {
        vm_nat_out = sym_simp(vm_st[$base]);
    } elif $id == NAT_SYM_POW {
        vm_nat_out = sym_pow(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_NT_DEC {
        vm_nat_out = nt_dec(vm_st[$base]);
    } elif $id == NAT_NT_NODE {
        vm_nat_out = nt_node(vm_st[$base]);
    } elif $id == NAT_NT_BOOL {
        vm_nat_out = nt_bool(vm_st[$base]);
    } elif $id == NAT_NT_ERR {
        vm_nat_out = nt_err(vm_st[$base]);
    } elif $id == NAT_NT_ISZERO {
        vm_nat_out = nt_iszero(vm_st[$base]);
    } elif $id == NAT_NT_ISONE {
        vm_nat_out = nt_isone(vm_st[$base]);
    } elif $id == NAT_NT_ABS {
        vm_nat_out = nt_abs(vm_st[$base]);
    } elif $id == NAT_NT_CMP {
        vm_nat_out = nt_cmp(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_NT_CMP_ABS {
        vm_nat_out = nt_cmp_abs(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_NT_ADD {
        vm_nat_out = nt_add(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_NT_SUB {
        vm_nat_out = nt_sub(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_NT_MUL {
        vm_nat_out = nt_mul(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_NT_DIV {
        vm_nat_out = nt_div(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_NT_MOD {
        vm_nat_out = nt_mod(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_NT_GCD {
        vm_nat_out = nt_gcd(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_NT_HALF {
        vm_nat_out = nt_half(vm_st[$base]);
    } elif $id == NAT_NT_ODD {
        vm_nat_out = nt_odd(vm_st[$base]);
    } elif $id == NAT_NT_MODMUL {
        vm_nat_out = nt_modmul(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
    } elif $id == NAT_NT_MODADD {
        vm_nat_out = nt_modadd(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
    } elif $id == NAT_NT_MODSUB {
        vm_nat_out = nt_modsub(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
    } elif $id == NAT_NT_FACTOR_RESET {
        vm_nat_out = nt_factor_reset();
    } elif $id == NAT_NT_FACTOR_PUSH {
        vm_nat_out = nt_factor_push(vm_st[$base]);
    } elif $id == NAT_NT_FACTOR_PUSH_OPEN {
        vm_nat_out = nt_factor_push_open(vm_st[$base]);
    } elif $id == NAT_NT_FACTOR_EXPR {
        vm_nat_out = nt_factor_expr(vm_st[$base]);
    } elif $id == NAT_NT_TRIAL_FACTOR {
        vm_nat_out = nt_trial_factor(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_SERIES_DIFF {
        vm_nat_out = series_diff(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_SERIES_AT {
        vm_nat_out = series_at(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
    } elif $id == NAT_SERIES_SIMP {
        vm_nat_out = series_simp(vm_st[$base]);
    } elif $id == NAT_SERIES_SUBST {
        vm_nat_out = series_subst(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
    } elif $id == NAT_SERIES_COEFF {
        vm_nat_out = series_coeff(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_SERIES_SIMP_FULL {
        vm_nat_out = series_simp_full(vm_st[$base]);
    } elif $id == NAT_SERIES_HAS_EXP {
        vm_nat_out = series_has_exp(vm_st[$base]);
    } elif $id == NAT_SERIES_EXP_REWRITE {
        vm_nat_out = series_exp_rewrite_val(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
    } elif $id == NAT_SERIES_QUOT {
        vm_nat_out = series_quot(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2], vm_st[$base + 3]);
    } elif $id == NAT_SERIES_COMPOSED {
        vm_nat_out = series_composed(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_SERIES_PS {
        vm_nat_out = series_ps(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2], vm_st[$base + 3]);
    } elif $id == NAT_INTEG_LIN_PREP {
        vm_nat_out = integ_lin_prep(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_INTEG_A {
        vm_nat_out = integ_a();
    } elif $id == NAT_INTEG_B {
        vm_nat_out = integ_b();
    } elif $id == NAT_INTEG_MONOMIAL {
        vm_nat_out = integ_monomial(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_INTEG_MONOCOEF {
        vm_nat_out = integ_monocoef();
    } elif $id == NAT_INTEG_FUNC {
        vm_nat_out = integ_func(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_INTEG_ABS {
        vm_nat_out = integ_abs(vm_st[$base]);
    } elif $id == NAT_INTEG_SIMP {
        vm_nat_out = integ_simp(vm_st[$base]);
    } elif $id == NAT_INTEG_EXPAND {
        vm_nat_out = integ_expand(vm_st[$base]);
    } elif $id == NAT_INTEG_DIFF {
        vm_nat_out = integ_diff(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_INTEG_DIV {
        vm_nat_out = integ_div(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_INTEG_RATIONAL_PARTIAL {
        vm_nat_out = integ_rational_partial(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_INTEG_LOG_DERIV_EXT {
        vm_nat_out = integ_log_deriv_ext(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_INTEG_EXP_RAT {
        vm_nat_out = integ_exp_rat(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_INTEG_SUBST {
        vm_nat_out = integ_subst(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
    } elif $id == NAT_INTEG_ABS_TO_VAR {
        vm_nat_out = integ_abs_to_var(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_INTEG_GETVAR {
        vm_nat_out = integ_getvar();
    } elif $id == NAT_INTEG_SETVAR {
        vm_nat_out = integ_setvar(vm_st[$base]);
    } elif $id == NAT_INTEG_DEPTH_GET {
        vm_nat_out = integ_depth_get();
    } elif $id == NAT_INTEG_DEPTH_INC {
        vm_nat_out = integ_depth_inc();
    } elif $id == NAT_INTEG_DEPTH_DEC {
        vm_nat_out = integ_depth_dec();
    } elif $id == NAT_INTEG_HAS_SQRT {
        vm_nat_out = integ_has_sqrt(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_INTEG_HAS_EXP {
        vm_nat_out = integ_has_exp(vm_st[$base]);
    } elif $id == NAT_INTEG_HAS_LN {
        vm_nat_out = integ_has_ln(vm_st[$base]);
    } elif $id == NAT_INTEG_RULES {
        vm_nat_out = integ_rules(vm_st[$base]);
    } elif $id == NAT_INTEG_CLEAR_ERR {
        vm_nat_out = integ_clear_err();
    } elif $id == NAT_INTEG_COMBINE {
        vm_nat_out = integ_combine(vm_st[$base]);
    } elif $id == NAT_INTEG_ASIN_FORM {
        vm_nat_out = integ_asin_form(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_INTEG_SQRT_QUAD {
        vm_nat_out = integ_sqrt_quad(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_INTEG_ATAN_FORM {
        vm_nat_out = integ_atan_form(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_INTEG_X_OVER_SQRT {
        vm_nat_out = integ_x_over_sqrt(vm_st[$base], vm_st[$base + 1]);
    } elif $id == NAT_LSOLVE_LOAD {
        vm_nat_out = lsolve_load(vm_st[$base]);
    } elif $id == NAT_SGN {
        sign_of vm_st[$base];
        vm_nat_out = sign_of;
    } elif $id == NAT_IS_FINITE {
        if is_finite_num(vm_st[$base]) { vm_nat_out = 1; } else { vm_nat_out = 0; }
    } elif $id == NAT_NUM_CMP_LT1 {
        local cn = vm_st[$base];
        local ck = nd_kind[cn];
        if ck == K.Num {
            if abs(nd_num[cn]) < nd_den[cn] { vm_nat_out = 1; } else { vm_nat_out = 0; }
        } elif ck == K.Pi or ck == K.E {
            vm_nat_out = 0;
        } elif ck == K.Big {
            if ("#" & nd_txt[cn]) == "#0" { vm_nat_out = 1; } else { vm_nat_out = 0; }
        } else {
            local saved_err = err;
            err = "";
            eval_expr cn;
            if err == "" and is_finite_num(eval_expr) {
                local av = abs(eval_expr);
                if av < 1 - 1e-12 { vm_nat_out = 1; }
                elif av > 1 + 1e-12 { vm_nat_out = 0; }
                else { vm_nat_out = -1; }
            } else {
                err = saved_err;
                vm_nat_out = -1;
            }
            if saved_err != "" { err = saved_err; }
        }
    } elif $id == NAT_IS_UNLIMITED {
        if unlimited_mode { vm_nat_out = 1; } else { vm_nat_out = 0; }
    } elif $id == NAT_NT_LEN {
        vm_nat_out = length(vm_st[$base]);
    } elif $id == NAT_SYS_CHECK_PARAM {
        vm_nat_out = sys_check_param(vm_st[$base]);

    } else {
        vm_nat_out = 0;
    }
}

# ---------------------------------------------------------------- the loop

proc vm_run fi {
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
    local lb = 0;
    until vm_pc == 0 {
        vm_steps = vm_steps + 1;
        if vm_steps > MAX_VM_STEPS {
            vm_pc = 0;
            vm_ret = 0;
            vm_timed_out = 1;
            set_err "表达式过大";
        } else {
            op = vm_bc[vm_pc];
            arg = vm_bc[vm_pc + 1];
            vm_pc = vm_pc + 2;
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
                na = vm_sp - vm_nat_argc[arg] + 1;
                vm_native arg, na;
                if err != "" {
                    vm_ret = 0;
                    vm_pc = 0;
                } else {
                    vm_sp = na;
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
            } elif op == OP_PRINT {
                add vm_st[vm_sp] to vm_dbg;
                vm_sp--;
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
    if err != "" and timed == 0 and node_count < MAX_NODES and err != "表达式过大" {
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

