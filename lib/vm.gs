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
    local base = mlen - 11;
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
    local k = 1;
    until k > 12 {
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
        } elif k == K.Pow or k == K.Sqrt or k == K.Abs or k == K.Exp or k == K.Ln or k == K.Log or k == K.Sgn or (k >= K.Sin and k <= K.Atan) or k == K.Unknown or k == K.Approx {
            sp++;
            if sp > length(vm_scan) { add nd_a[x] to vm_scan; } else { vm_scan[sp] = nd_a[x]; }
        } elif k == K.Psi {
            sp++;
            if sp > length(vm_scan) { add nd_b[x] to vm_scan; } else { vm_scan[sp] = nd_b[x]; }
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
                } elif kx == K.Num or kx == K.Float or kx == K.BigFloat or kx == K.Inf or kx == K.Pi or kx == K.E or kx == K.EulerGamma or kx == K.UN or kx == K.I or kx == K.Bool or kx == K.Nil {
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
                } elif kx == K.Psi {
                    sp++;
                    if sp > length(vm_pairs) { add nd_b[x] to vm_pairs; } else { vm_pairs[sp] = nd_b[x]; }
                    sp++;
                    if sp > length(vm_pairs) { add nd_b[y] to vm_pairs; } else { vm_pairs[sp] = nd_b[y]; }
                    sp++;
                    if sp > length(vm_pairs) { add nd_a[x] to vm_pairs; } else { vm_pairs[sp] = nd_a[x]; }
                    sp++;
                    if sp > length(vm_pairs) { add nd_a[y] to vm_pairs; } else { vm_pairs[sp] = nd_a[y]; }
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
        } elif k == K.Psi {
            sp++;
            if sp > length(vm_scan) { add nd_b[x] to vm_scan; } else { vm_scan[sp] = nd_b[x]; }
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
        } elif k < 0 or k > K.EulerGamma {
            vm_isnode = 0;
        } else {
            vm_isnode = 1;
        }
    }
}

# ---------------------------------------------------------------- natives

proc vm_native id, base {
    if $id <= 5 {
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
        } else {
            vm_nat_out = 0;
        }
    } elif $id > 191 {
        vm_nat_out = 0;
    } else {
        if $id <= 90 {
            if $id <= 48 {
                if $id <= 27 {
                    if $id <= 16 {
                        if $id <= 11 {
                            if $id <= 8 {
                                if $id <= 7 {
                                    if $id <= 6 {
                                        # NAT_NTXT (6)
                                        vm_nat_out = nd_txt[vm_st[$base]];
                                    } else {
                                        # NAT_ISVAR (7)
                                        if nd_kind[vm_st[$base]] == K.Var and nd_txt[vm_st[$base]] == vm_st[$base + 1] { vm_nat_out = 1; } else { vm_nat_out = 0; }
                                    }
                                } else {
                                    # NAT_ISLIMVAR (8)
                                    if nd_kind[vm_st[$base]] == K.Var and nd_txt[vm_st[$base]] == lim_vname { vm_nat_out = 1; } else { vm_nat_out = 0; }
                                }
                            } else {
                                if $id <= 10 {
                                    if $id <= 9 {
                                        # NAT_ISKIND (9)
                                        if nd_kind[vm_st[$base]] == vm_st[$base + 1] { vm_nat_out = 1; } else { vm_nat_out = 0; }
                                    } else {
                                        # NAT_HASX (10)
                                        vm_hasx vm_st[$base];
                                        vm_nat_out = vm_hasx;
                                    }
                                } else {
                                    # NAT_HASEXPLOG (11)
                                    vm_hasexplog vm_st[$base];
                                    vm_nat_out = vm_hasexplog;
                                }
                            }
                        } else {
                            if $id <= 14 {
                                if $id <= 13 {
                                    if $id <= 12 {
                                        # NAT_SAME (12)
                                        vm_same vm_st[$base], vm_st[$base + 1];
                                        vm_nat_out = vm_same;
                                    } else {
                                        # NAT_ISNUM (13)
                                        local kk = nd_kind[vm_st[$base]];
                                        if kk == K.Num or kk == K.Float or kk == K.Big or kk == K.BigFloat or kk == K.Pi or kk == K.E or kk == K.EulerGamma { vm_nat_out = 1; } else { vm_nat_out = 0; }
                                    }
                                } else {
                                    # NAT_ISINF (14)
                                    if nd_kind[vm_st[$base]] == K.Inf { vm_nat_out = 1; } else { vm_nat_out = 0; }
                                }
                            } else {
                                if $id <= 15 {
                                    # NAT_ISZERO (15)
                                    vm_nat_out = is_zero(vm_st[$base]);
                                } else {
                                    # NAT_ISONE (16)
                                    vm_nat_out = is_one(vm_st[$base]);
                                }
                            }
                        }
                    } else {
                        if $id <= 22 {
                            if $id <= 19 {
                                if $id <= 18 {
                                    if $id <= 17 {
                                        # NAT_ISNODE (17)
                                        vm_isnode vm_st[$base];
                                        vm_nat_out = vm_isnode;
                                    } else {
                                        # NAT_SIMP (18)
                                        err = "";
                                        rules_simplify vm_st[$base];
                                        if err != "" { vm_nat_out = 0; } else { vm_nat_out = rules_simplify; }
                                    }
                                } else {
                                    # NAT_ALG (19)
                                    vm_alg vm_st[$base];
                                    vm_nat_out = vm_alg;
                                }
                            } else {
                                if $id <= 21 {
                                    if $id <= 20 {
                                        # NAT_SIGN (20)
                                        sign_of vm_st[$base];
                                        vm_nat_out = sign_of;
                                    } else {
                                        # NAT_PR (21)
                                        pr_expr vm_st[$base];
                                        vm_nat_out = pr_out;
                                    }
                                } else {
                                    # NAT_MKNUM (22)
                                    mk_num vm_st[$base], vm_st[$base + 1];
                                    vm_nat_out = mk_num;
                                }
                            }
                        } else {
                            if $id <= 25 {
                                if $id <= 24 {
                                    if $id <= 23 {
                                        # NAT_MKVAR (23)
                                        mk_var vm_st[$base];
                                        vm_nat_out = mk_var;
                                    } else {
                                        # NAT_MKADD (24)
                                        mk_add vm_st[$base], vm_st[$base + 1];
                                        vm_nat_out = mk_add;
                                    }
                                } else {
                                    # NAT_MKMUL (25)
                                    mk_mul vm_st[$base], vm_st[$base + 1];
                                    vm_nat_out = mk_mul;
                                }
                            } else {
                                if $id <= 26 {
                                    # NAT_MKPOW (26)
                                    mk_pow vm_st[$base], vm_st[$base + 1];
                                    vm_nat_out = mk_pow;
                                } else {
                                    # NAT_MKBIG (27)
                                    mk_big vm_st[$base];
                                    vm_nat_out = mk_big;
                                }
                            }
                        }
                    }
                } else {
                    if $id <= 38 {
                        if $id <= 33 {
                            if $id <= 30 {
                                if $id <= 29 {
                                    if $id <= 28 {
                                        # NAT_MKPOWEXPR (28)
                                        mk_pow_expr vm_st[$base], vm_st[$base + 1];
                                        vm_nat_out = mk_pow_expr;
                                    } else {
                                        # NAT_MKLN (29)
                                        mk_func K.Ln, vm_st[$base];
                                        vm_nat_out = mk_func;
                                    }
                                } else {
                                    # NAT_MKEXP (30)
                                    mk_func K.Exp, vm_st[$base];
                                    vm_nat_out = mk_func;
                                }
                            } else {
                                if $id <= 32 {
                                    if $id <= 31 {
                                        # NAT_MKSQRT (31)
                                        mk_func K.Sqrt, vm_st[$base];
                                        vm_nat_out = mk_func;
                                    } else {
                                        # NAT_MKNEG (32)
                                        mk_neg vm_st[$base];
                                        vm_nat_out = mk_neg;
                                    }
                                } else {
                                    # NAT_LN1P (33)
                                    vm_ln1p vm_st[$base], vm_st[$base + 1];
                                    vm_nat_out = vm_ln1p;
                                }
                            }
                        } else {
                            if $id <= 36 {
                                if $id <= 35 {
                                    if $id <= 34 {
                                        # NAT_MKINF (34)
                                        mk_inf vm_st[$base];
                                        vm_nat_out = mk_inf;
                                    } else {
                                        # NAT_CONST_E (35)
                                        mk_var "e";
                                        vm_nat_out = mk_var;
                                    }
                                } else {
                                    # NAT_CONST_PI (36)
                                    mk_var "pi";
                                    vm_nat_out = mk_var;
                                }
                            } else {
                                if $id <= 37 {
                                    # NAT_DBG (37)
                                    add vm_st[$base] to vm_dbg;
                                    vm_nat_out = 0;
                                } else {
                                    # NAT_LIM_ALG (38)
                                    vm_alg vm_st[$base];
                                    vm_nat_out = vm_alg;
                                }
                            }
                        }
                    } else {
                        if $id <= 43 {
                            if $id <= 41 {
                                if $id <= 40 {
                                    if $id <= 39 {
                                        # NAT_MKFACTOR (39)
                                        mk_mul vm_st[$base], vm_st[$base + 1];
                                        vm_nat_out = mk_mul;
                                    } else {
                                        # NAT_DIV_ALG (40)
                                        mk_pow vm_st[$base + 1], -1;
                                        local inv = mk_pow;
                                        mk_mul vm_st[$base], inv;
                                        vm_nat_out = mk_mul;
                                    }
                                } else {
                                    # NAT_SOLVE_N (41)
                                    vm_nat_out = solve_neq;
                                }
                            } else {
                                if $id <= 42 {
                                    # NAT_SOLVE_EQ (42)
                                    vm_nat_out = solve_eqs[vm_st[$base]];
                                } else {
                                    # NAT_SOLVE_VAR_N (43)
                                    vm_nat_out = solve_nvars;
                                }
                            }
                        } else {
                            if $id <= 46 {
                                if $id <= 45 {
                                    if $id <= 44 {
                                        # NAT_SOLVE_VAR (44)
                                        vm_nat_out = solve_vars[vm_st[$base]];
                                    } else {
                                        # NAT_POLY_PREP (45)
                                        vm_nat_out = solve_prep_single(vm_st[$base], vm_st[$base + 1]);
                                    }
                                } else {
                                    # NAT_POLY_DEG (46)
                                    vm_nat_out = solve_deg;
                                }
                            } else {
                                if $id <= 47 {
                                    # NAT_POLY_COEF (47)
                                    vm_nat_out = solve_poly_coef(vm_st[$base]);
                                } else {
                                    # NAT_SYS_PREP (48)
                                    vm_nat_out = solve_prep_system();
                                }
                            }
                        }
                    }
                }
            } else {
                if $id <= 69 {
                    if $id <= 59 {
                        if $id <= 54 {
                            if $id <= 51 {
                                if $id <= 50 {
                                    if $id <= 49 {
                                        # NAT_SYS_ROWS (49)
                                        vm_nat_out = solve_rows;
                                    } else {
                                        # NAT_SYS_COLS (50)
                                        vm_nat_out = solve_cols;
                                    }
                                } else {
                                    # NAT_SYS_GET (51)
                                    local sr = vm_st[$base];
                                    local sc = vm_st[$base + 1];
                                    vm_nat_out = solve_mat[(sr - 1) * solve_cols + sc];
                                }
                            } else {
                                if $id <= 53 {
                                    if $id <= 52 {
                                        # NAT_SYS_SET (52)
                                        local sr = vm_st[$base];
                                        local sc = vm_st[$base + 1];
                                        solve_mat[(sr - 1) * solve_cols + sc] = vm_st[$base + 2];
                                        vm_nat_out = 0;
                                    } else {
                                        # NAT_SYS_RHS (53)
                                        vm_nat_out = solve_rhs[vm_st[$base]];
                                    }
                                } else {
                                    # NAT_SYS_SET_RHS (54)
                                    solve_rhs[vm_st[$base]] = vm_st[$base + 1];
                                    vm_nat_out = 0;
                                }
                            }
                        } else {
                            if $id <= 57 {
                                if $id <= 56 {
                                    if $id <= 55 {
                                        # NAT_SYS_X_SET (55)
                                        solve_x[vm_st[$base]] = vm_st[$base + 1];
                                        vm_nat_out = 0;
                                    } else {
                                        # NAT_SYS_X_GET (56)
                                        vm_nat_out = solve_x[vm_st[$base]];
                                    }
                                } else {
                                    # NAT_LIST_BEGIN (57)
                                    ctb_begin K.List;
                                    vm_nat_out = 0;
                                }
                            } else {
                                if $id <= 58 {
                                    # NAT_LIST_ADD (58)
                                    ctb_add vm_st[$base];
                                    vm_nat_out = 0;
                                } else {
                                    # NAT_LIST_END (59)
                                    ctb_end;
                                    vm_nat_out = ctb_out;
                                }
                            }
                        }
                    } else {
                        if $id <= 64 {
                            if $id <= 62 {
                                if $id <= 61 {
                                    if $id <= 60 {
                                        # NAT_SOLVE_SIMP (60)
                                        vm_nat_out = solve_simp(vm_st[$base]);
                                    } else {
                                        # NAT_SOLVE_ERR (61)
                                        set_err vm_st[$base];
                                        vm_nat_out = 0;
                                    }
                                } else {
                                    # NAT_SOLVE_FACTOR_PREP (62)
                                    vm_nat_out = solve_factor_prep(vm_st[$base], vm_st[$base + 1]);
                                }
                            } else {
                                if $id <= 63 {
                                    # NAT_SOLVE_FACTOR_COUNT (63)
                                    vm_nat_out = solve_factor_count();
                                } else {
                                    # NAT_SOLVE_FACTOR (64)
                                    vm_nat_out = solve_factor(vm_st[$base]);
                                }
                            }
                        } else {
                            if $id <= 67 {
                                if $id <= 66 {
                                    if $id <= 65 {
                                        # NAT_SOLVE_MERGE (65)
                                        vm_nat_out = solve_merge(vm_st[$base], vm_st[$base + 1]);
                                    } else {
                                        # NAT_SOLVE_SORT (66)
                                        vm_nat_out = solve_sort(vm_st[$base]);
                                    }
                                } else {
                                    # NAT_SOLVE_ROOT (67)
                                    vm_nat_out = solve_root(vm_st[$base], vm_st[$base + 1]);
                                }
                            } else {
                                if $id <= 68 {
                                    # NAT_SOLVE_BEGIN (68)
                                    solve_begin vm_st[$base];
                                    vm_nat_out = 0;
                                } else {
                                    # NAT_SOLVE_PREP (69) - moved to .sl
                                    vm_nat_out = 0;
                                }
                            }
                        }
                    }
                } else {
                    if $id <= 80 {
                        if $id <= 75 {
                            if $id <= 72 {
                                if $id <= 71 {
                                    if $id <= 70 {
                                        # NAT_SOLVE_BRANCH_COUNT (70)
                                        vm_nat_out = solve_branch_count(vm_st[$base]);
                                    } else {
                                        # NAT_SOLVE_BRANCH (71)
                                        vm_nat_out = solve_branch(vm_st[$base], vm_st[$base + 1]);
                                    }
                                } else {
                                    # NAT_SOLVE_U (72)
                                    vm_nat_out = solve_u();
                                }
                            } else {
                                if $id <= 74 {
                                    if $id <= 73 {
                                        # NAT_SOLVE_SUBMODE (73)
                                        vm_nat_out = solve_submode();
                                    } else {
                                        # NAT_SOLVE_UVAL (74)
                                        vm_nat_out = solve_uval();
                                    }
                                } else {
                                    # NAT_SOLVE_RU (75)
                                    vm_nat_out = solve_ru();
                                }
                            }
                        } else {
                            if $id <= 78 {
                                if $id <= 77 {
                                    if $id <= 76 {
                                        # NAT_SOLVE_POLY_EXPR (76)
                                        vm_nat_out = solve_poly_expr();
                                    } else {
                                        # NAT_SOLVE_ATOM_COUNT (77)
                                        vm_nat_out = solve_atom_count();
                                    }
                                } else {
                                    # NAT_SOLVE_ATOM_SUBST (78) - moved to .sl
                                    vm_nat_out = 0;
                                }
                            } else {
                                if $id <= 79 {
                                    # NAT_SOLVE_POLY_RESET (79)
                                    vm_nat_out = solve_poly_reset();
                                } else {
                                    # NAT_SOLVE_NUMERIC (80)
                                    vm_nat_out = solve_numeric(vm_st[$base], vm_st[$base + 1]);
                                }
                            }
                        }
                    } else {
                        if $id <= 85 {
                            if $id <= 83 {
                                if $id <= 82 {
                                    if $id <= 81 {
                                        # NAT_SOLVE_NUMERIC_LIST (81)
                                        vm_nat_out = solve_numeric_list();
                                    } else {
                                        # NAT_SOLVE_UNSUPPORTED (82)
                                        vm_nat_out = solve_unsupported();
                                    }
                                } else {
                                    # NAT_SOLVE_DIRECT_COUNT (83)
                                    vm_nat_out = solve_direct_count();
                                }
                            } else {
                                if $id <= 84 {
                                    # NAT_SOLVE_DIRECT_LIST (84)
                                    vm_nat_out = solve_direct_list();
                                } else {
                                    # NAT_SOLVE_INVERT_ONE (85) - moved to .sl
                                    vm_nat_out = 0;
                                }
                            }
                        } else {
                            if $id <= 88 {
                                if $id <= 87 {
                                    if $id <= 86 {
                                        # NAT_SOLVE_INVERT_LIST (86) - moved to .sl
                                        vm_nat_out = 0;
                                    } else {
                                        # NAT_SOLVE_FILTER (87) - moved to .sl
                                        vm_nat_out = 0;
                                    }
                                } else {
                                    # NAT_SYS_SUBST (88)
                                    vm_nat_out = sys_subst(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
                                }
                            } else {
                                if $id <= 89 {
                                    # NAT_SYS_EVAL (89)
                                    vm_nat_out = sys_eval(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2], vm_st[$base + 3], vm_st[$base + 4]);
                                } else {
                                    # NAT_SYS_EVAL_OK (90)
                                    vm_nat_out = sys_eval_ok();
                                }
                            }
                        }
                    }
                }
            }
        } else {
            if $id <= 133 {
                if $id <= 112 {
                    if $id <= 101 {
                        if $id <= 96 {
                            if $id <= 93 {
                                if $id <= 92 {
                                    if $id <= 91 {
                                        # NAT_SYS_LIST_AT (91)
                                        vm_nat_out = sys_list_at(vm_st[$base], vm_st[$base + 1]);
                                    } else {
                                        # NAT_SYS_MK_FLOAT (92)
                                        vm_nat_out = sys_mk_float(vm_st[$base]);
                                    }
                                } else {
                                    # NAT_SYS_ISO (93)
                                    vm_nat_out = sys_iso(vm_st[$base], vm_st[$base + 1]);
                                }
                            } else {
                                if $id <= 95 {
                                    if $id <= 94 {
                                        # NAT_SYS_HAS_FLOAT (94)
                                        vm_nat_out = sys_has_float(vm_st[$base]);
                                    } else {
                                        # NAT_SYS_HAS_TRIG (95)
                                        vm_nat_out = sys_has_trig(vm_st[$base]);
                                    }
                                } else {
                                    # NAT_SYM_PREP (96)
                                    vm_nat_out = sym_prep(vm_st[$base], vm_st[$base + 1]);
                                }
                            }
                        } else {
                            if $id <= 99 {
                                if $id <= 98 {
                                    if $id <= 97 {
                                        # NAT_SYM_DEG (97)
                                        vm_nat_out = sym_deg();
                                    } else {
                                        # NAT_SYM_COEF (98)
                                        vm_nat_out = sym_coef(vm_st[$base]);
                                    }
                                } else {
                                    # NAT_SYM_FAUL_COEF (99)
                                    vm_nat_out = sym_faul_coef(vm_st[$base], vm_st[$base + 1]);
                                }
                            } else {
                                if $id <= 100 {
                                    # NAT_SYM_SIMP (100)
                                    vm_nat_out = sym_simp(vm_st[$base]);
                                } else {
                                    # NAT_SYM_POW (101)
                                    vm_nat_out = sym_pow(vm_st[$base], vm_st[$base + 1]);
                                }
                            }
                        }
                    } else {
                        if $id <= 107 {
                            if $id <= 104 {
                                if $id <= 103 {
                                    if $id <= 102 {
                                        # NAT_SERIES_DIFF (102)
                                        vm_nat_out = series_diff(vm_st[$base], vm_st[$base + 1]);
                                    } else {
                                        # NAT_SERIES_AT (103)
                                        vm_nat_out = series_at(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
                                    }
                                } else {
                                    # NAT_SERIES_SIMP (104)
                                    vm_nat_out = series_simp(vm_st[$base]);
                                }
                            } else {
                                if $id <= 106 {
                                    if $id <= 105 {
                                        # NAT_SERIES_SUBST (105)
                                        vm_nat_out = series_subst(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
                                    } else {
                                        # NAT_SERIES_HAS_EXP (106) - moved to .sl
                                        vm_nat_out = 0;
                                    }
                                } else {
                                    # NAT_SERIES_EXP_REWRITE (107) - moved to .sl
                                    vm_nat_out = 0;
                                }
                            }
                        } else {
                            if $id <= 110 {
                                if $id <= 109 {
                                    if $id <= 108 {
                                        # NAT_SERIES_COEFF (108)
                                        vm_nat_out = series_coeff(vm_st[$base], vm_st[$base + 1]);
                                    } else {
                                        # NAT_SERIES_SIMP_FULL (109)
                                        vm_nat_out = series_simp_full(vm_st[$base]);
                                    }
                                } else {
                                    # NAT_SERIES_QUOT (110) - moved to .sl
                                    vm_nat_out = 0;
                                }
                            } else {
                                if $id <= 111 {
                                    # NAT_SERIES_COMPOSED (111) - moved to .sl
                                    vm_nat_out = 0;
                                } else {
                                    # NAT_SERIES_PS (112) - moved to .sl
                                    vm_nat_out = 0;
                                }
                            }
                        }
                    }
                } else {
                    if $id <= 123 {
                        if $id <= 118 {
                            if $id <= 115 {
                                if $id <= 114 {
                                    if $id <= 113 {
                                        # NAT_NT_DEC (113)
                                        vm_nat_out = nt_dec(vm_st[$base]);
                                    } else {
                                        # NAT_NT_NODE (114)
                                        vm_nat_out = nt_node(vm_st[$base]);
                                    }
                                } else {
                                    # NAT_NT_BOOL (115)
                                    vm_nat_out = nt_bool(vm_st[$base]);
                                }
                            } else {
                                if $id <= 117 {
                                    if $id <= 116 {
                                        # NAT_NT_ERR (116)
                                        vm_nat_out = nt_err(vm_st[$base]);
                                    } else {
                                        # NAT_NT_ISZERO (117)
                                        vm_nat_out = nt_iszero(vm_st[$base]);
                                    }
                                } else {
                                    # NAT_NT_ISONE (118)
                                    vm_nat_out = nt_isone(vm_st[$base]);
                                }
                            }
                        } else {
                            if $id <= 121 {
                                if $id <= 120 {
                                    if $id <= 119 {
                                        # NAT_NT_ABS (119)
                                        vm_nat_out = nt_abs(vm_st[$base]);
                                    } else {
                                        # NAT_NT_CMP (120)
                                        vm_nat_out = nt_cmp(vm_st[$base], vm_st[$base + 1]);
                                    }
                                } else {
                                    # NAT_NT_CMP_ABS (121)
                                    vm_nat_out = nt_cmp_abs(vm_st[$base], vm_st[$base + 1]);
                                }
                            } else {
                                if $id <= 122 {
                                    # NAT_NT_ADD (122)
                                    vm_nat_out = nt_add(vm_st[$base], vm_st[$base + 1]);
                                } else {
                                    # NAT_NT_SUB (123)
                                    vm_nat_out = nt_sub(vm_st[$base], vm_st[$base + 1]);
                                }
                            }
                        }
                    } else {
                        if $id <= 128 {
                            if $id <= 126 {
                                if $id <= 125 {
                                    if $id <= 124 {
                                        # NAT_NT_MUL (124)
                                        vm_nat_out = nt_mul(vm_st[$base], vm_st[$base + 1]);
                                    } else {
                                        # NAT_NT_DIV (125)
                                        vm_nat_out = nt_div(vm_st[$base], vm_st[$base + 1]);
                                    }
                                } else {
                                    # NAT_NT_MOD (126)
                                    vm_nat_out = nt_mod(vm_st[$base], vm_st[$base + 1]);
                                }
                            } else {
                                if $id <= 127 {
                                    # NAT_NT_GCD (127)
                                    vm_nat_out = nt_gcd(vm_st[$base], vm_st[$base + 1]);
                                } else {
                                    # NAT_NT_HALF (128)
                                    vm_nat_out = nt_half(vm_st[$base]);
                                }
                            }
                        } else {
                            if $id <= 131 {
                                if $id <= 130 {
                                    if $id <= 129 {
                                        # NAT_NT_ODD (129)
                                        vm_nat_out = nt_odd(vm_st[$base]);
                                    } else {
                                        # NAT_NT_MODMUL (130)
                                        vm_nat_out = nt_modmul(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
                                    }
                                } else {
                                    # NAT_NT_MODADD (131)
                                    vm_nat_out = nt_modadd(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
                                }
                            } else {
                                if $id <= 132 {
                                    # NAT_NT_MODSUB (132)
                                    vm_nat_out = nt_modsub(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
                                } else {
                                    # NAT_NT_FACTOR_RESET (133)
                                    vm_nat_out = nt_factor_reset();
                                }
                            }
                        }
                    }
                }
            } else {
                if $id <= 154 {
                    if $id <= 144 {
                        if $id <= 139 {
                            if $id <= 136 {
                                if $id <= 135 {
                                    if $id <= 134 {
                                        # NAT_NT_FACTOR_PUSH (134)
                                        vm_nat_out = nt_factor_push(vm_st[$base]);
                                    } else {
                                        # NAT_NT_FACTOR_EXPR (135)
                                        vm_nat_out = nt_factor_expr(vm_st[$base]);
                                    }
                                } else {
                                    # NAT_NT_TRIAL_FACTOR (136)
                                    vm_nat_out = nt_trial_factor(vm_st[$base], vm_st[$base + 1]);
                                }
                            } else {
                                if $id <= 138 {
                                    if $id <= 137 {
                                        # NAT_NT_FACTOR_PUSH_OPEN (137)
                                        vm_nat_out = nt_factor_push_open(vm_st[$base]);
                                    } else {
                                        # NAT_INTEG_LIN_PREP (138)
                                        vm_nat_out = integ_lin_prep(vm_st[$base], vm_st[$base + 1]);
                                    }
                                } else {
                                    # NAT_INTEG_A (139)
                                    vm_nat_out = integ_a();
                                }
                            }
                        } else {
                            if $id <= 142 {
                                if $id <= 141 {
                                    if $id <= 140 {
                                        # NAT_INTEG_B (140)
                                        vm_nat_out = integ_b();
                                    } else {
                                        # NAT_INTEG_MONOMIAL (141) - moved to .sl
                                        vm_nat_out = 0;
                                    }
                                } else {
                                    # NAT_INTEG_MONOCOEF (142) - moved to .sl
                                    vm_nat_out = 0;
                                }
                            } else {
                                if $id <= 143 {
                                    # NAT_INTEG_FUNC (143)
                                    vm_nat_out = integ_func(vm_st[$base], vm_st[$base + 1]);
                                } else {
                                    # NAT_INTEG_ABS (144)
                                    vm_nat_out = integ_abs(vm_st[$base]);
                                }
                            }
                        }
                    } else {
                        if $id <= 149 {
                            if $id <= 147 {
                                if $id <= 146 {
                                    if $id <= 145 {
                                        # NAT_INTEG_SIMP (145)
                                        vm_nat_out = integ_simp(vm_st[$base]);
                                    } else {
                                        # NAT_INTEG_EXPAND (146)
                                        vm_nat_out = integ_expand(vm_st[$base]);
                                    }
                                } else {
                                    # NAT_INTEG_DIFF (147)
                                    vm_nat_out = integ_diff(vm_st[$base], vm_st[$base + 1]);
                                }
                            } else {
                                if $id <= 148 {
                                    # NAT_INTEG_DIV (148)
                                    vm_nat_out = integ_div(vm_st[$base], vm_st[$base + 1]);
                                } else {
                                    # NAT_INTEG_RATIONAL_PARTIAL (149) - moved to .sl
                                    vm_nat_out = 0;
                                }
                            }
                        } else {
                            if $id <= 152 {
                                if $id <= 151 {
                                    if $id <= 150 {
                                        # NAT_INTEG_LOG_DERIV_EXT (150) - moved to .sl
                                        vm_nat_out = 0;
                                    } else {
                                        # NAT_INTEG_EXP_RAT (151) - moved to .sl
                                        vm_nat_out = 0;
                                    }
                                } else {
                                    # NAT_INTEG_SUBST (152)
                                    vm_nat_out = integ_subst(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
                                }
                            } else {
                                if $id <= 153 {
                                    # NAT_INTEG_ABS_TO_VAR (153) - moved to .sl
                                    vm_nat_out = 0;
                                } else {
                                    # NAT_INTEG_GETVAR (154)
                                    vm_nat_out = integ_getvar();
                                }
                            }
                        }
                    }
                } else {
                    if $id <= 165 {
                        if $id <= 160 {
                            if $id <= 157 {
                                if $id <= 156 {
                                    if $id <= 155 {
                                        # NAT_INTEG_SETVAR (155)
                                        vm_nat_out = integ_setvar(vm_st[$base]);
                                    } else {
                                        # NAT_INTEG_DEPTH_GET (156)
                                        vm_nat_out = integ_depth_get();
                                    }
                                } else {
                                    # NAT_INTEG_DEPTH_INC (157)
                                    vm_nat_out = integ_depth_inc();
                                }
                            } else {
                                if $id <= 159 {
                                    if $id <= 158 {
                                        # NAT_INTEG_DEPTH_DEC (158)
                                        vm_nat_out = integ_depth_dec();
                                    } else {
                                        # NAT_INTEG_HAS_SQRT (159)
                                        vm_nat_out = integ_has_sqrt(vm_st[$base], vm_st[$base + 1]);
                                    }
                                } else {
                                    # NAT_INTEG_HAS_EXP (160)
                                    vm_nat_out = integ_has_exp(vm_st[$base]);
                                }
                            }
                        } else {
                            if $id <= 163 {
                                if $id <= 162 {
                                    if $id <= 161 {
                                        # NAT_INTEG_HAS_LN (161)
                                        vm_nat_out = integ_has_ln(vm_st[$base]);
                                    } else {
                                        # NAT_INTEG_RULES (162)
                                        vm_nat_out = integ_rules(vm_st[$base]);
                                    }
                                } else {
                                    # NAT_INTEG_CLEAR_ERR (163)
                                    vm_nat_out = integ_clear_err();
                                }
                            } else {
                                if $id <= 164 {
                                    # NAT_INTEG_COMBINE (164)
                                    vm_nat_out = integ_combine(vm_st[$base]);
                                } else {
                                    # NAT_INTEG_ASIN_FORM (165) - moved to .sl
                                    vm_nat_out = 0;
                                }
                            }
                        }
                    } else {
                        if $id <= 170 {
                            if $id <= 168 {
                                if $id <= 167 {
                                    if $id <= 166 {
                                        # NAT_INTEG_SQRT_QUAD (166) - moved to .sl
                                        vm_nat_out = 0;
                                    } else {
                                        # NAT_INTEG_ATAN_FORM (167) - moved to .sl
                                        vm_nat_out = 0;
                                    }
                                } else {
                                    # NAT_INTEG_X_OVER_SQRT (168) - moved to .sl
                                    vm_nat_out = 0;
                                }
                            } else {
                                if $id <= 169 {
                                    # NAT_LSOLVE_LOAD (169)
                                    vm_nat_out = lsolve_load(vm_st[$base]);
                                } else {
                                    # NAT_SGN (170)
                                    sign_of vm_st[$base];
                                    vm_nat_out = sign_of;
                                }
                            }
                        } else {
                            if $id <= 173 {
                                if $id <= 172 {
                                    if $id <= 171 {
                                        # NAT_IS_FINITE (171)
                                        if is_finite_num(vm_st[$base]) { vm_nat_out = 1; } else { vm_nat_out = 0; }
                                    } else {
                                        # NAT_NUM_CMP_LT1 (172)
                                        local cn = vm_st[$base];
                                        local ck = nd_kind[cn];
                                        if ck == K.Num {
                                            if abs(nd_num[cn]) < nd_den[cn] { vm_nat_out = 1; } else { vm_nat_out = 0; }
                                        } elif ck == K.Pi or ck == K.E {
                                            vm_nat_out = 0;
                                        } elif ck == K.EulerGamma {
                                            vm_nat_out = 1;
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
                                    }
                                } else {
                                    # NAT_IS_UNLIMITED (173)
                                    if unlimited_mode { vm_nat_out = 1; } else { vm_nat_out = 0; }
                                }
                            } else {
                                if $id <= 175 {
                                    if $id <= 174 {
                                        # NAT_NT_LEN (174)
                                        vm_nat_out = length(vm_st[$base]);
                                    } else {
                                        # NAT_SYS_CHECK_PARAM (175) - moved to .sl
                                        vm_nat_out = 0;
                                    }
                                } elif $id <= 176 {
                                    # NAT_EVAL_SGN (176)
                                    local es_n = vm_st[$base];
                                    sign_of es_n;
                                    vm_nat_out = sign_of;
                                    if vm_nat_out == 4 {
                                        local es_err = err;
                                        err = "";
                                        env_clear;
                                        eval_expr es_n;
                                        if err == "" and is_finite_num(eval_expr) {
                                            if eval_expr > 1e-12 { vm_nat_out = 1; }
                                            elif eval_expr < -1e-12 { vm_nat_out = -1; }
                                            else { vm_nat_out = 0; }
                                        }
                                        err = es_err;
                                    }
                                } elif $id <= 177 {
                                    # NAT_VM_NODE_BUDGET (177)
                                    local b_n0 = vm_st[$base];
                                    local b_lim = vm_st[$base + 1];
                                    if b_n0 <= 0 {
                                        vm_nat_out = node_count;
                                    } elif unlimited_mode {
                                        vm_nat_out = 0;
                                    } elif node_count - b_n0 > b_lim or node_count > 24000 {
                                        set_err "表达式过大";
                                        vm_nat_out = 1;
                                    } else {
                                        vm_nat_out = 0;
                                    }
                                } elif $id <= 178 {
                                    # NAT_NT_RHO_FAST (178)
                                    vm_nat_out = nt_rho_fast(vm_st[$base], vm_st[$base + 1]);
                                } elif $id <= 179 {
                                    # NAT_RISCH_INTEGRATE (179) - moved to .sl
                                    vm_nat_out = 0;
                                } elif $id <= 180 {
                                    # NAT_LIM_EXPAND_SIMP (180)
                                    local les_cur = vm_st[$base];
                                    local les_err = err;
                                    err = "";
                                    expand_expr les_cur;
                                    if err == "" and expand_expr != 0 { les_cur = expand_expr; } else { err = ""; }
                                    rules_simplify les_cur;
                                    if err == "" and rules_simplify != 0 { les_cur = rules_simplify; } else { err = ""; }
                                    err = les_err;
                                    vm_nat_out = les_cur;
                                } elif $id <= 181 {
                                    # NAT_IS_ZERO_STRONG (181)
                                    if is_zero_strong(vm_st[$base]) { vm_nat_out = 1; } else { vm_nat_out = 0; }
                                } elif $id <= 182 {
                                    # NAT_GB_OP (182)
                                    vm_nat_out = gb_op(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2]);
                                } elif $id <= 183 {
                                    # NAT_SYS_NL_OP (183)
                                    vm_nat_out = sys_nl_op(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2], vm_st[$base + 3]);
                                } elif $id <= 184 {
                                    # NAT_RISCH_OP (184)
                                    vm_nat_out = risch_op(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2], vm_st[$base + 3]);
                                } elif $id <= 185 {
                                    # NAT_ALG_OP (185)
                                    vm_nat_out = alg_op(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2], vm_st[$base + 3]);
                                } elif $id <= 186 {
                                    # NAT_CS_OP (186)
                                    vm_nat_out = cs_op(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2], vm_st[$base + 3]);
                                } elif $id <= 187 {
                                    # NAT_SER_OP (187)
                                    vm_nat_out = ser_op(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2], vm_st[$base + 3]);
                                } elif $id <= 188 {
                                    # NAT_SX_OP (188)
                                    vm_nat_out = sx_op(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2], vm_st[$base + 3]);
                                } elif $id <= 189 {
                                    # NAT_LA_OP (189)
                                    vm_nat_out = la_op(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2], vm_st[$base + 3]);
                                } elif $id <= 190 {
                                    # NAT_AS_OP (190)
                                    vm_nat_out = as_op(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2], vm_st[$base + 3]);
                                } else {
                                    # NAT_SP_OP (191)
                                    vm_nat_out = sp_op(vm_st[$base], vm_st[$base + 1], vm_st[$base + 2], vm_st[$base + 3]);
                                }
                            }
                        }
                    }
                }
            }
        }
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
    vm_push_frame;
    add $op to vm_st;
    add $a to vm_st;
    add $b to vm_st;
    add $c to vm_st;
    vm_ret = 0;
    err = "";
    vm_run VM_ENTRY_ALG_MAIN;
    local res = vm_ret;
    vm_pop_frame;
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
    local sla = vm_guard_stk[length(vm_guard_stk)];
    delete vm_guard_stk[length(vm_guard_stk)];
    until la_depth <= sla { la_pop_matrix; }
    vm_pop_frame;
    return res;
}

func vm_ineq(op, a, b) {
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
    local siq = vm_guard_stk[length(vm_guard_stk)];
    delete vm_guard_stk[length(vm_guard_stk)];
    until iq_f_depth <= siq { iq_pop_frame; }
    vm_pop_frame;
    return res;
}

func vm_laplace(op, f, tv, sv) {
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
    local serr = vm_guard_stk[length(vm_guard_stk)];
    delete vm_guard_stk[length(vm_guard_stk)];
    local sla = vm_guard_stk[length(vm_guard_stk)];
    delete vm_guard_stk[length(vm_guard_stk)];
    if $op >= 18 and $op <= 21 { as_forget_var "__dflim"; }
    until la_depth <= sla { la_pop_matrix; }
    if $op >= 3 and $op != 11 { err = serr; }
    vm_pop_frame;
    return res;
}


