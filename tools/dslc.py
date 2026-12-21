#!/usr/bin/env python3
"""dslc.py - compile the symSC .sl DSL into Scratch bytecode lists.

The DSL is deliberately small: functions, let/assign, if/else, while,
return, arithmetic/comparisons, native calls.  The compiler runs at
build time (Python); the Scratch project only carries the bytecode and
the VM in lib/vm.gs.

Usage:
  python3 tools/dslc.py lang/limit.sl [more.sl ...] -o lib/vmprog.gs \
      --ids lib/vmids.gs [--dispatch lib/vm_dispatch.gs] \
      --entry lim [--entry solve]
"""
import re
import sys

# ---------------------------------------------------------------- opcodes
OP_HALT = 0
OP_PUSH_K = 1
OP_PUSH_I = 2
OP_LOAD_L = 3
OP_STORE_L = 4
OP_ADD = 5
OP_SUB = 6
OP_MUL = 7
OP_DIV = 8
OP_MOD = 9
OP_NEG = 10
OP_EQ = 11
OP_NE = 12
OP_LT = 13
OP_LE = 14
OP_GT = 15
OP_GE = 16
OP_NOT = 17
OP_AND = 18
OP_OR = 19
OP_JMP = 20
OP_JZ = 21
OP_JNZ = 22
OP_CALL = 23
OP_RET = 24
OP_NATIVE = 25
OP_POP = 26
OP_DUP = 27
OP_PRINT = 28

OPNAMES = {
    OP_HALT: "HALT", OP_PUSH_K: "PUSH_K", OP_PUSH_I: "PUSH_I",
    OP_LOAD_L: "LOAD_L", OP_STORE_L: "STORE_L", OP_ADD: "ADD",
    OP_SUB: "SUB", OP_MUL: "MUL", OP_DIV: "DIV", OP_MOD: "MOD",
    OP_NEG: "NEG", OP_EQ: "EQ", OP_NE: "NE", OP_LT: "LT", OP_LE: "LE",
    OP_GT: "GT", OP_GE: "GE", OP_NOT: "NOT", OP_AND: "AND", OP_OR: "OR",
    OP_JMP: "JMP", OP_JZ: "JZ", OP_JNZ: "JNZ", OP_CALL: "CALL",
    OP_RET: "RET", OP_NATIVE: "NATIVE", OP_POP: "POP", OP_DUP: "DUP",
    OP_PRINT: "PRINT",
}


def _call_gs(fn_name, arity):
    args = ", ".join("a%d" % i for i in range(arity))
    return "vm_nat_out = %s(%s);" % (fn_name, args)


# Single Source of Truth: (name, arity, gs_body).
# IDs are 1-based and stable; --dispatch emits a pruned balanced binary tree
# over active IDs actually referenced by OP_NATIVE in compiled bytecode.
NATIVE_SPECS = [
    ("nk", 1, "vm_nat_out = nd_kind[a0];"),
    ("na", 1, "vm_nat_out = nd_a[a0];"),
    ("nb", 1, "vm_nat_out = nd_b[a0];"),
    ("nnum", 1, "vm_nat_out = nd_num[a0];"),
    ("nden", 1, "vm_nat_out = nd_den[a0];"),
    ("ntxt", 1, "vm_nat_out = nd_txt[a0];"),
    ("isvar", 2, 'if nd_kind[a0] == K.Var and ("#" & nd_txt[a0]) == ("#" & a1) { vm_nat_out = 1; } else { vm_nat_out = 0; }'),
    ("islimvar", 1, 'if nd_kind[a0] == K.Var and ("#" & nd_txt[a0]) == ("#" & lim_vname) { vm_nat_out = 1; } else { vm_nat_out = 0; }'),
    ("iskind", 2, "if nd_kind[a0] == a1 { vm_nat_out = 1; } else { vm_nat_out = 0; }"),
    ("hasx", 1, "vm_hasx a0;\nvm_nat_out = vm_hasx;"),
    ("hasexplog", 1, "vm_hasexplog a0;\nvm_nat_out = vm_hasexplog;"),
    ("same", 2, "vm_same a0, a1;\nvm_nat_out = vm_same;"),
    ("isnum", 1, "local kk = nd_kind[a0];\nif kk == K.Num or kk == K.Float or kk == K.Big or kk == K.BigFloat or kk == K.Pi or kk == K.E or kk == K.EulerGamma { vm_nat_out = 1; } else { vm_nat_out = 0; }"),
    ("isinf", 1, "if nd_kind[a0] == K.Inf { vm_nat_out = 1; } else { vm_nat_out = 0; }"),
    ("iszero", 1, "vm_nat_out = is_zero(a0);"),
    ("isone", 1, "vm_nat_out = is_one(a0);"),
    ("isnode", 1, "vm_isnode a0;\nvm_nat_out = vm_isnode;"),
    ("simp", 1, 'err = "";\nrules_simplify a0;\nif err != "" { vm_nat_out = 0; } else { vm_nat_out = rules_simplify; }'),
    ("alg", 1, "vm_alg a0;\nvm_nat_out = vm_alg;"),
    ("sign", 1, "sign_of a0;\nvm_nat_out = sign_of;"),
    ("pr", 1, "pr_expr a0;\nvm_nat_out = pr_out;"),
    ("mknum", 2, "mk_num a0, a1;\nvm_nat_out = mk_num;"),
    ("mkvar", 1, "mk_var a0;\nvm_nat_out = mk_var;"),
    ("mkadd", 2, "mk_add a0, a1;\nvm_nat_out = mk_add;"),
    ("mkmul", 2, "mk_mul a0, a1;\nvm_nat_out = mk_mul;"),
    ("mkpow", 2, "mk_pow a0, a1;\nvm_nat_out = mk_pow;"),
    ("mkbig", 1, "mk_big a0;\nvm_nat_out = mk_big;"),
    ("mkpowexpr", 2, "mk_pow_expr a0, a1;\nvm_nat_out = mk_pow_expr;"),
    ("mkln", 1, "mk_func K.Ln, a0;\nvm_nat_out = mk_func;"),
    ("mkexp", 1, "mk_func K.Exp, a0;\nvm_nat_out = mk_func;"),
    ("mksqrt", 1, "mk_func K.Sqrt, a0;\nvm_nat_out = mk_func;"),
    ("mkneg", 1, "mk_neg a0;\nvm_nat_out = mk_neg;"),
    ("ln1p", 2, "vm_ln1p a0, a1;\nvm_nat_out = vm_ln1p;"),
    ("mkinf", 1, "mk_inf a0;\nvm_nat_out = mk_inf;"),
    ("const_e", 0, 'mk_var "e";\nvm_nat_out = mk_var;'),
    ("const_pi", 0, 'mk_var "pi";\nvm_nat_out = mk_var;'),
    ("dbg", 1, "vm_nat_out = 0;"),
    ("lim_alg", 1, "vm_alg a0;\nvm_nat_out = vm_alg;"),
    ("mkfactor", 2, "mk_mul a0, a1;\nvm_nat_out = mk_mul;"),
    ("div_alg", 2, "mk_pow a1, -1;\nlocal inv = mk_pow;\nmk_mul a0, inv;\nvm_nat_out = mk_mul;"),
    # --- solve: accessors for the equations / unknown names prepared by lib/solve.gs
    ("solve_n", 0, "vm_nat_out = solve_neq;"),
    ("solve_eq", 1, "vm_nat_out = solve_eqs[a0];"),
    ("solve_var_n", 0, "vm_nat_out = solve_nvars;"),
    ("solve_var", 1, "vm_nat_out = solve_vars[a0];"),
    ("poly_prep", 2, "vm_nat_out = solve_prep_single(a0, a1);"),
    ("poly_deg", 0, "vm_nat_out = solve_deg;"),
    ("poly_coef", 1, "vm_nat_out = solve_poly_coef(a0);"),
    ("sys_prep", 0, "vm_nat_out = solve_prep_system();"),
    ("sys_rows", 0, "vm_nat_out = solve_rows;"),
    ("sys_cols", 0, "vm_nat_out = solve_cols;"),
    ("sys_get", 2, "vm_nat_out = solve_mat[(a0 - 1) * solve_cols + a1];"),
    ("sys_set", 3, "solve_mat[(a0 - 1) * solve_cols + a1] = a2;\nvm_nat_out = 0;"),
    ("sys_rhs", 1, "vm_nat_out = solve_rhs[a0];"),
    ("sys_set_rhs", 2, "solve_rhs[a0] = a1;\nvm_nat_out = 0;"),
    ("sys_x_set", 2, "solve_x[a0] = a1;\nvm_nat_out = 0;"),
    ("sys_x_get", 1, "vm_nat_out = solve_x[a0];"),
    ("list_begin", 0, "ctb_begin K.List;\nvm_nat_out = 0;"),
    ("list_add", 1, "ctb_add a0;\nvm_nat_out = 0;"),
    ("list_end", 0, "ctb_end;\nvm_nat_out = ctb_out;"),
    ("solve_simp", 1, _call_gs("solve_simp", 1)),
    ("solve_err", 1, "set_err a0;\nvm_nat_out = 0;"),
    ("solve_factor_prep", 2, _call_gs("solve_factor_prep", 2)),
    ("solve_factor_count", 0, _call_gs("solve_factor_count", 0)),
    ("solve_factor", 1, _call_gs("solve_factor", 1)),
    ("solve_merge", 2, _call_gs("solve_merge", 2)),
    ("solve_sort", 1, _call_gs("solve_sort", 1)),
    ("solve_root", 2, _call_gs("solve_root", 2)),
    ("solve_begin", 1, "solve_begin a0;\nvm_nat_out = 0;"),
    ("solve_prep", 3, "vm_nat_out = 0;"),
    ("solve_branch_count", 1, _call_gs("solve_branch_count", 1)),
    ("solve_branch", 2, _call_gs("solve_branch", 2)),
    ("solve_u", 0, _call_gs("solve_u", 0)),
    ("solve_submode", 0, _call_gs("solve_submode", 0)),
    ("solve_uval", 0, _call_gs("solve_uval", 0)),
    ("solve_ru", 0, _call_gs("solve_ru", 0)),
    ("solve_poly_expr", 0, _call_gs("solve_poly_expr", 0)),
    ("solve_atom_count", 0, _call_gs("solve_atom_count", 0)),
    ("solve_atom_subst", 1, "vm_nat_out = 0;"),
    ("solve_poly_reset", 0, _call_gs("solve_poly_reset", 0)),
    ("solve_numeric", 2, _call_gs("solve_numeric", 2)),
    ("solve_numeric_list", 0, _call_gs("solve_numeric_list", 0)),
    ("solve_unsupported", 0, _call_gs("solve_unsupported", 0)),
    ("solve_direct_count", 0, _call_gs("solve_direct_count", 0)),
    ("solve_direct_list", 0, _call_gs("solve_direct_list", 0)),
    ("solve_invert_one", 4, "vm_nat_out = 0;"),
    ("solve_invert_list", 4, "vm_nat_out = 0;"),
    ("solve_filter", 3, "vm_nat_out = 0;"),
    # --- 2x2 nonlinear system primitives
    ("sys_subst", 3, _call_gs("sys_subst", 3)),
    ("sys_eval", 5, "vm_nat_out = sys_eval(a0, a1, a2, a3, vm_st[$base + 4]);"),
    ("sys_eval_ok", 0, _call_gs("sys_eval_ok", 0)),
    ("sys_list_at", 2, _call_gs("sys_list_at", 2)),
    ("sys_mk_float", 1, _call_gs("sys_mk_float", 1)),
    ("sys_iso", 2, _call_gs("sys_iso", 2)),
    ("sys_has_float", 1, _call_gs("sys_has_float", 1)),
    ("sys_has_trig", 1, _call_gs("sys_has_trig", 1)),
    # --- symbolic polynomial summation
    ("sym_prep", 2, _call_gs("sym_prep", 2)),
    ("sym_deg", 0, _call_gs("sym_deg", 0)),
    ("sym_coef", 1, _call_gs("sym_coef", 1)),
    ("sym_faul_coef", 2, _call_gs("sym_faul_coef", 2)),
    ("sym_simp", 1, _call_gs("sym_simp", 1)),
    ("sym_pow", 2, _call_gs("sym_pow", 2)),
    # --- series (Taylor/asymptotic)
    ("series_diff", 2, _call_gs("series_diff", 2)),
    ("series_at", 3, _call_gs("series_at", 3)),
    ("series_simp", 1, _call_gs("series_simp", 1)),
    ("series_subst", 3, _call_gs("series_subst", 3)),
    ("series_has_exp", 1, "vm_nat_out = 0;"),
    ("series_exp_rewrite", 3, "vm_nat_out = 0;"),
    ("series_coeff", 2, _call_gs("series_coeff", 2)),
    ("series_simp_full", 1, _call_gs("series_simp_full", 1)),
    ("series_quot", 4, "vm_nat_out = 0;"),
    ("series_composed", 2, "vm_nat_out = 0;"),
    ("series_ps", 4, "vm_nat_out = 0;"),
    # --- integer number theory
    ("nt_dec", 1, _call_gs("nt_dec", 1)),
    ("nt_node", 1, _call_gs("nt_node", 1)),
    ("nt_bool", 1, _call_gs("nt_bool", 1)),
    ("nt_err", 1, _call_gs("nt_err", 1)),
    ("nt_iszero", 1, _call_gs("nt_iszero", 1)),
    ("nt_isone", 1, _call_gs("nt_isone", 1)),
    ("nt_abs", 1, _call_gs("nt_abs", 1)),
    ("nt_cmp", 2, _call_gs("nt_cmp", 2)),
    ("nt_cmp_abs", 2, _call_gs("nt_cmp_abs", 2)),
    ("nt_add", 2, _call_gs("nt_add", 2)),
    ("nt_sub", 2, _call_gs("nt_sub", 2)),
    ("nt_mul", 2, _call_gs("nt_mul", 2)),
    ("nt_div", 2, _call_gs("nt_div", 2)),
    ("nt_mod", 2, _call_gs("nt_mod", 2)),
    ("nt_gcd", 2, _call_gs("nt_gcd", 2)),
    ("nt_half", 1, _call_gs("nt_half", 1)),
    ("nt_odd", 1, _call_gs("nt_odd", 1)),
    ("nt_modmul", 3, _call_gs("nt_modmul", 3)),
    ("nt_modadd", 3, _call_gs("nt_modadd", 3)),
    ("nt_modsub", 3, _call_gs("nt_modsub", 3)),
    ("nt_factor_reset", 0, _call_gs("nt_factor_reset", 0)),
    ("nt_factor_push", 1, _call_gs("nt_factor_push", 1)),
    ("nt_factor_expr", 1, _call_gs("nt_factor_expr", 1)),
    ("nt_trial_factor", 2, _call_gs("nt_trial_factor", 2)),
    ("nt_factor_push_open", 1, _call_gs("nt_factor_push_open", 1)),
    # --- simple symbolic integration
    ("integ_lin_prep", 2, _call_gs("integ_lin_prep", 2)),
    ("integ_a", 0, _call_gs("integ_a", 0)),
    ("integ_b", 0, _call_gs("integ_b", 0)),
    ("integ_monomial", 2, "vm_nat_out = 0;"),
    ("integ_monocoef", 0, "vm_nat_out = 0;"),
    ("integ_func", 2, _call_gs("integ_func", 2)),
    ("integ_abs", 1, _call_gs("integ_abs", 1)),
    ("integ_simp", 1, _call_gs("integ_simp", 1)),
    ("integ_expand", 1, _call_gs("integ_expand", 1)),
    ("integ_diff", 2, _call_gs("integ_diff", 2)),
    ("integ_div", 2, _call_gs("integ_div", 2)),
    ("integ_rational_partial", 2, "vm_nat_out = 0;"),
    ("integ_log_deriv_ext", 2, "vm_nat_out = 0;"),
    ("integ_exp_rat", 2, "vm_nat_out = 0;"),
    # --- general substitution helpers
    ("integ_subst", 3, _call_gs("integ_subst", 3)),
    ("integ_abs_to_var", 2, "vm_nat_out = 0;"),
    ("integ_getvar", 0, _call_gs("integ_getvar", 0)),
    ("integ_setvar", 1, _call_gs("integ_setvar", 1)),
    ("integ_depth_get", 0, _call_gs("integ_depth_get", 0)),
    ("integ_depth_inc", 0, _call_gs("integ_depth_inc", 0)),
    ("integ_depth_dec", 0, _call_gs("integ_depth_dec", 0)),
    ("integ_has_sqrt", 2, _call_gs("integ_has_sqrt", 2)),
    ("integ_has_exp", 1, _call_gs("integ_has_exp", 1)),
    ("integ_has_ln", 1, _call_gs("integ_has_ln", 1)),
    ("integ_rules", 1, _call_gs("integ_rules", 1)),
    ("integ_clear_err", 0, _call_gs("integ_clear_err", 0)),
    ("integ_combine", 1, _call_gs("integ_combine", 1)),
    ("integ_asin_form", 2, "vm_nat_out = 0;"),
    ("integ_sqrt_quad", 2, "vm_nat_out = 0;"),
    ("integ_atan_form", 2, "vm_nat_out = 0;"),
    ("integ_x_over_sqrt", 2, "vm_nat_out = 0;"),
    # --- lsolve augmented-matrix preparation
    ("lsolve_load", 1, _call_gs("lsolve_load", 1)),
    # --- v2 safety & math helpers
    ("sgn", 1, "sign_of a0;\nvm_nat_out = sign_of;"),
    ("is_finite", 1, "if is_finite_num(a0) { vm_nat_out = 1; } else { vm_nat_out = 0; }"),
    ("num_cmp_lt1", 1, (
        "local ck = nd_kind[a0];\n"
        "if ck == K.Num {\n"
        "    if abs(nd_num[a0]) < nd_den[a0] { vm_nat_out = 1; } else { vm_nat_out = 0; }\n"
        "} elif ck == K.Pi or ck == K.E {\n"
        "    vm_nat_out = 0;\n"
        "} elif ck == K.EulerGamma {\n"
        "    vm_nat_out = 1;\n"
        "} elif ck == K.Big {\n"
        '    if ("#" & nd_txt[a0]) == "#0" { vm_nat_out = 1; } else { vm_nat_out = 0; }\n'
        "} else {\n"
        "    local saved_err = err;\n"
        '    err = "";\n'
        "    eval_expr a0;\n"
        '    if err == "" and is_finite_num(eval_expr) {\n'
        "        local av = abs(eval_expr);\n"
        "        if av < 1 - 1e-12 { vm_nat_out = 1; }\n"
        "        elif av > 1 + 1e-12 { vm_nat_out = 0; }\n"
        "        else { vm_nat_out = -1; }\n"
        "    } else {\n"
        "        err = saved_err;\n"
        "        vm_nat_out = -1;\n"
        "    }\n"
        '    if saved_err != "" { err = saved_err; }\n'
        "}"
    )),
    ("is_unlimited", 0, "if unlimited_mode { vm_nat_out = 1; } else { vm_nat_out = 0; }"),
    ("nt_len", 1, "vm_nat_out = length(a0);"),
    ("sys_check_param", 1, "vm_nat_out = 0;"),
    ("eval_sgn", 1, (
        "sign_of a0;\n"
        "vm_nat_out = sign_of;\n"
        "if vm_nat_out == 4 {\n"
        "    local es_err = err;\n"
        '    err = "";\n'
        "    env_clear;\n"
        "    eval_expr a0;\n"
        '    if err == "" and is_finite_num(eval_expr) {\n'
        "        if eval_expr > 1e-12 { vm_nat_out = 1; }\n"
        "        elif eval_expr < -1e-12 { vm_nat_out = -1; }\n"
        "        else { vm_nat_out = 0; }\n"
        "    }\n"
        "    err = es_err;\n"
        "}"
    )),
    ("vm_node_budget", 2, (
        "if a0 <= 0 {\n"
        "    vm_nat_out = node_count;\n"
        "} elif unlimited_mode {\n"
        "    vm_nat_out = 0;\n"
        "} elif node_count - a0 > a1 or node_count > 24000 {\n"
        '    set_err "表达式过大";\n'
        "    vm_nat_out = 1;\n"
        "} else {\n"
        "    vm_nat_out = 0;\n"
        "}"
    )),
    ("nt_rho_fast", 2, _call_gs("nt_rho_fast", 2)),
    ("risch_integrate", 3, "vm_nat_out = 0;"),
    ("lim_expand_simp", 1, (
        "local les_cur = a0;\n"
        "local les_err = err;\n"
        'err = "";\n'
        "expand_expr les_cur;\n"
        'if err == "" and expand_expr != 0 { les_cur = expand_expr; } else { err = ""; }\n'
        "rules_simplify les_cur;\n"
        'if err == "" and rules_simplify != 0 { les_cur = rules_simplify; } else { err = ""; }\n'
        "err = les_err;\n"
        "vm_nat_out = les_cur;"
    )),
    ("is_zero_strong", 1, "if is_zero_strong(a0) { vm_nat_out = 1; } else { vm_nat_out = 0; }"),
    ("gb_op", 3, _call_gs("gb_op", 3)),
    ("sys_nl_op", 4, _call_gs("sys_nl_op", 4)),
    ("risch_op", 4, _call_gs("risch_op", 4)),
    ("alg_op", 4, _call_gs("alg_op", 4)),
    ("cs_op", 4, _call_gs("cs_op", 4)),
    ("ser_op", 4, _call_gs("ser_op", 4)),
    ("sx_op", 4, _call_gs("sx_op", 4)),
    ("la_op", 4, _call_gs("la_op", 4)),
    ("as_op", 4, _call_gs("as_op", 4)),
    ("sp_op", 4, _call_gs("sp_op", 4)),
]

NATIVES = {name: arity for name, arity, _ in NATIVE_SPECS}
NATIVE_ID = {name: idx + 1 for idx, (name, _, _) in enumerate(NATIVE_SPECS)}
NATIVE_BY_ID = {idx + 1: (name, arity, body) for idx, (name, arity, body) in enumerate(NATIVE_SPECS)}
assert len(NATIVES) == len(NATIVE_SPECS) == 191

KINDS = [
    "Num", "Var", "Add", "Mul", "Pow", "Sin", "Cos", "Tan", "Exp", "Ln",
    "Log", "Sqrt", "Abs", "Asin", "Acos", "Atan", "Pi", "E", "Float",
    "PowE", "UN", "Inf", "Unknown", "Sgn", "Big", "Vec", "List", "Approx",
    "BigFloat", "Length", "UnitV", "Transpose", "Det", "Cmp", "Bool", "Nil",
    "I", "Psi", "EulerGamma", "RootOf",
]
KIND = {k: i for i, k in enumerate(KINDS)}
KINDU = {k.upper(): i for i, k in enumerate(KINDS)}

OPMAP = {
    "+": OP_ADD, "-": OP_SUB, "*": OP_MUL, "/": OP_DIV, "%": OP_MOD,
    "==": OP_EQ, "!=": OP_NE, "<": OP_LT, "<=": OP_LE, ">": OP_GT,
    ">=": OP_GE,
}


MAX_SAFE = 9007199254740991

# Case-unique 66-character printable ASCII alphabet (ASCII 33..126 minus '"', '\\', and 'a'..'z').
# Safe for Scratch case-insensitive data_itemnumoflist (`ch in vm_bc_tab`) with zero collisions.
BC_ALPHA = "!#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[]^_`{|}~"
BC_INDEX = {ch: idx for idx, ch in enumerate(BC_ALPHA)}
BC_CHUNK_SIZE = 8192
assert len(BC_ALPHA) == 66 and len(BC_INDEX) == 66

RESERVED_IDENTS = frozenset(["true", "false"])


def is_reserved_kind(name):
    return name.startswith("K_") and name[2:] in KINDU


def is_reserved_ident(name):
    return name in RESERVED_IDENTS or is_reserved_kind(name)


def fail(msg):
    sys.stderr.write("dslc: error: " + msg + "\n")
    sys.exit(1)


# ---------------------------------------------------------------- Base-66 bytecode codec
def encode_bc_val(v):
    if not isinstance(v, int) or isinstance(v, bool) or abs(v) > MAX_SAFE:
        fail("vm_bc value %r out of safe integer range" % (v,))
    if v < 0:
        return BC_ALPHA[65] + encode_bc_val(-v)
    if v <= 53:
        return BC_ALPHA[v]
    if v <= 581:
        u = v - 54
        return BC_ALPHA[54 + u // 66] + BC_ALPHA[u % 66]
    if v <= 4937:
        u = v - 582
        return BC_ALPHA[62] + BC_ALPHA[u // 66] + BC_ALPHA[u % 66]
    if v <= 287495:
        return (BC_ALPHA[63] + BC_ALPHA[v // 4356] +
                BC_ALPHA[(v // 66) % 66] + BC_ALPHA[v % 66])
    digs = []
    x = v
    while x > 0:
        digs.append(BC_ALPHA[x % 66])
        x //= 66
    digs.reverse()
    if len(digs) >= 66:
        fail("vm_bc value %r digit length overflow" % (v,))
    return BC_ALPHA[64] + BC_ALPHA[len(digs)] + "".join(digs)


def encode_bc_chunks(code):
    packed = "".join(encode_bc_val(v) for v in code)
    return [packed[i:i + BC_CHUNK_SIZE] for i in range(0, len(packed), BC_CHUNK_SIZE)]


def decode_bc_chunks(chunks):
    out = []
    st = 0
    rem = 0
    acc = 0
    off = 0
    neg = 0
    for seg in chunks:
        for ch in seg:
            d = BC_INDEX.get(ch, -1)
            if d < 0:
                fail("internal: invalid Base-66 char %r in vm_bc_pk" % (ch,))
            if st == 0:
                if d <= 53:
                    out.append(-d if neg else d)
                    neg = 0
                elif d <= 61:
                    acc = d - 54
                    off = 54
                    rem = 1
                    st = 1
                elif d == 62:
                    acc = 0
                    off = 582
                    rem = 2
                    st = 1
                elif d == 63:
                    acc = 0
                    off = 0
                    rem = 3
                    st = 1
                elif d == 64:
                    st = 2
                else:
                    neg = 1 - neg
            elif st == 1:
                acc = acc * 66 + d
                rem -= 1
                if rem == 0:
                    val = acc + off
                    out.append(-val if neg else val)
                    neg = 0
                    st = 0
            else:
                if d <= 0:
                    fail("internal: non-positive Base-66 multi-digit length %d" % d)
                acc = 0
                off = 0
                rem = d
                st = 1
    if st != 0 or neg != 0:
        fail("internal: truncated Base-66 stream (st=%d, neg=%d)" % (st, neg))
    return out


# ---------------------------------------------------------------- lexer
class Tok:
    __slots__ = ("t", "v", "line", "col")

    def __init__(self, t, v, line, col):
        self.t, self.v, self.line, self.col = t, v, line, col

    def __repr__(self):
        return "Tok(%s,%r)" % (self.t, self.v)


PUNCT = ["==", "!=", "<=", ">=", "&&", "||", "+", "-", "*", "/", "%",
         "<", ">", "=", "!", "(", ")", "{", "}", ",", ";"]


def lex(src, path):
    toks = []
    i, n, line, col = 0, len(src), 1, 1
    while i < n:
        c = src[i]
        if c in " \t\r":
            i += 1
            col += 1
        elif c == "\n":
            i += 1
            line += 1
            col = 1
        elif c == "#":
            while i < n and src[i] != "\n":
                i += 1
        elif c.isalpha() or c == "_":
            j = i
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            toks.append(Tok("id", src[i:j], line, col))
            col += j - i
            i = j
        elif c.isdigit():
            j = i
            while j < n and src[j].isdigit():
                j += 1
            val = int(src[i:j])
            if val > MAX_SAFE:
                fail("%s:%d:%d: integer literal %d exceeds IEEE-754 MAX_SAFE (%d); use string literal" % (path, line, col, val, MAX_SAFE))
            toks.append(Tok("num", val, line, col))
            col += j - i
            i = j
        elif c == '"':
            j = i + 1
            out = []
            while j < n and src[j] != '"':
                if src[j] == "\\" and j + 1 < n:
                    j += 1
                    out.append({"n": "\n", "r": "\r", "t": "\t", '"': '"', "\\": "\\"}.get(src[j], src[j]))
                else:
                    out.append(src[j])
                j += 1
            if j >= n:
                fail("%s:%d:%d: unterminated string" % (path, line, col))
            toks.append(Tok("str", "".join(out), line, col))
            col += j - i + 1
            i = j + 1
        else:
            for op in PUNCT:
                if src.startswith(op, i):
                    toks.append(Tok("op", op, line, col))
                    i += len(op)
                    col += len(op)
                    break
            else:
                fail("%s:%d:%d: unexpected character %r" % (path, line, col, c))
    toks.append(Tok("eof", None, line, col))
    return toks


# ---------------------------------------------------------------- parser
class Parser:
    def __init__(self, toks, path):
        self.toks, self.i, self.path = toks, 0, path

    def peek(self, k=0):
        return self.toks[min(self.i + k, len(self.toks) - 1)]

    def next(self):
        t = self.toks[self.i]
        self.i += 1
        return t

    def at(self, v):
        t = self.peek()
        return t.t in ("id", "op") and t.v == v

    def expect(self, v):
        t = self.next()
        if t.v != v:
            self.err(t, "expected %r, got %r" % (v, t.v))
        return t

    def err(self, t, msg):
        fail("%s:%d:%d: %s" % (self.path, t.line, t.col, msg))

    def ident(self):
        t = self.next()
        if t.t != "id":
            self.err(t, "expected identifier")
        return t.v

    def program(self):
        funcs, natives = [], []
        while self.peek().t != "eof":
            if self.at("native"):
                self.next()
                name = self.ident()
                self.expect("(")
                args = []
                if not self.at(")"):
                    args.append(self.ident())
                    while self.at(","):
                        self.next()
                        args.append(self.ident())
                self.expect(")")
                self.expect(";")
                natives.append((name, len(args)))
            elif self.at("fn"):
                self.next()
                name = self.ident()
                if is_reserved_ident(name):
                    self.err(self.toks[self.i - 1], "cannot use reserved identifier %r as function name" % (name,))
                self.expect("(")
                params = []
                if not self.at(")"):
                    p = self.ident()
                    if is_reserved_ident(p):
                        self.err(self.toks[self.i - 1], "cannot use reserved identifier %r as parameter" % (p,))
                    params.append(p)
                    while self.at(","):
                        self.next()
                        p = self.ident()
                        if is_reserved_ident(p):
                            self.err(self.toks[self.i - 1], "cannot use reserved identifier %r as parameter" % (p,))
                        params.append(p)
                self.expect(")")
                body = self.block()
                funcs.append((name, params, body))
            else:
                t = self.peek()
                self.err(t, "expected 'fn' or 'native'")
        return funcs, natives

    def block(self):
        self.expect("{")
        out = []
        while not self.at("}"):
            out.append(self.stmt())
        self.expect("}")
        return out

    def stmt(self):
        t = self.peek()
        if self.at("let"):
            self.next()
            name = self.ident()
            if is_reserved_ident(name):
                self.err(self.toks[self.i - 1], "cannot declare reserved identifier %r" % (name,))
            self.expect("=")
            e = self.expr()
            self.expect(";")
            return ("let", name, e)
        if self.at("if"):
            self.next()
            self.expect("(")
            c = self.expr()
            self.expect(")")
            a = self.block()
            b = None
            if self.at("else"):
                self.next()
                b = self.block()
            return ("if", c, a, b)
        if self.at("while"):
            self.next()
            self.expect("(")
            c = self.expr()
            self.expect(")")
            b = self.block()
            return ("while", c, b)
        if self.at("return"):
            self.next()
            e = self.expr()
            self.expect(";")
            return ("return", e)
        if self.at("print"):
            self.next()
            e = self.expr()
            self.expect(";")
            return ("print", e)
        if t.t == "id" and self.peek(1).t == "op" and self.peek(1).v == "=":
            name = self.next().v
            if is_reserved_ident(name):
                self.err(t, "cannot assign to reserved identifier %r" % (name,))
            self.next()
            e = self.expr()
            self.expect(";")
            return ("assign", name, e)
        e = self.expr()
        self.expect(";")
        return ("exprstmt", e)

    def expr(self):
        return self.or_expr()

    def or_expr(self):
        l = self.and_expr()
        while self.at("||"):
            self.next()
            l = ("bin", "||", l, self.and_expr())
        return l

    def and_expr(self):
        l = self.eq_expr()
        while self.at("&&"):
            self.next()
            l = ("bin", "&&", l, self.eq_expr())
        return l

    def eq_expr(self):
        l = self.rel_expr()
        while self.at("==") or self.at("!="):
            op = self.next().v
            l = ("bin", op, l, self.rel_expr())
        return l

    def rel_expr(self):
        l = self.add_expr()
        while self.at("<") or self.at("<=") or self.at(">") or self.at(">="):
            op = self.next().v
            l = ("bin", op, l, self.add_expr())
        return l

    def add_expr(self):
        l = self.mul_expr()
        while self.at("+") or self.at("-"):
            op = self.next().v
            l = ("bin", op, l, self.mul_expr())
        return l

    def mul_expr(self):
        l = self.unary()
        while self.at("*") or self.at("/") or self.at("%"):
            op = self.next().v
            l = ("bin", op, l, self.unary())
        return l

    def unary(self):
        if self.at("-"):
            self.next()
            return ("un", "-", self.unary())
        if self.at("!"):
            self.next()
            return ("un", "!", self.unary())
        return self.primary()

    def primary(self):
        t = self.next()
        if t.t == "num":
            return ("num", t.v)
        if t.t == "str":
            return ("str", t.v)
        if t.t == "id":
            if t.v == "true":
                return ("num", 1)
            if t.v == "false":
                return ("num", 0)
            if self.at("("):
                self.next()
                args = []
                if not self.at(")"):
                    args.append(self.expr())
                    while self.at(","):
                        self.next()
                        args.append(self.expr())
                self.expect(")")
                return ("call", t.v, args)
            return ("var", t.v)
        if t.t == "op" and t.v == "(":
            e = self.expr()
            self.expect(")")
            return e
        self.err(t, "unexpected token %r" % (t.v,))


# ---------------------------------------------------------------- compiler
class Compiler:
    def __init__(self, funcs, natives, path, entries):
        self.funcs = funcs
        self.path = path
        self.entries = entries
        self.entry_addrs = []
        self.fidx = {}
        for i, (name, params, _) in enumerate(funcs):
            if name in self.fidx:
                fail("%s: duplicate function %r" % (path, name))
            if name in NATIVES:
                fail("%s: function %r collides with VM native" % (path, name))
            if is_reserved_ident(name):
                fail("%s: function %r uses reserved identifier" % (path, name))
            self.fidx[name] = i + 1
        for name, arity in natives:
            if name not in NATIVES:
                fail("%s: native %r has no VM implementation" % (path, name))
            if NATIVES[name] != arity:
                fail("%s: native %r arity %d != VM arity %d" %
                     (path, name, arity, NATIVES[name]))
        seen_entries = set()
        seen_safe = {}
        for entry in entries:
            if entry in seen_entries:
                fail("%s: duplicate --entry %r" % (path, entry))
            seen_entries.add(entry)
            if entry not in self.fidx:
                fail("%s: entry function %r not found" % (path, entry))
            safe = "".join(c.upper() if c.isalnum() else "_" for c in entry)
            if not safe:
                fail("%s: entry %r produces empty VM_ENTRY suffix" % (path, entry))
            if safe in seen_safe:
                fail("%s: --entry %r collides with %r as VM_ENTRY_%s" %
                     (path, entry, seen_safe[safe], safe))
            seen_safe[safe] = entry
        self.code = []
        self.consts = []
        self.cdict = {}
        self.fn_addr = [0] * len(funcs)
        self.fn_argc = [0] * len(funcs)
        self.fn_lc = [0] * len(funcs)

    def const(self, v):
        key = (type(v).__name__, v)
        if key in self.cdict:
            return self.cdict[key]
        self.consts.append(v)
        idx = len(self.consts)
        self.cdict[key] = idx
        return idx

    def emit(self, op, arg=0):
        self.code.append(op)
        self.code.append(arg)
        return len(self.code) - 1

    def here(self):
        return len(self.code) // 2 + 1

    def patch(self, pos, label):
        self.code[pos] = label

    def slot(self, name):
        for scope in reversed(self.scope_stack):
            if name in scope:
                return scope[name]
        fail("%s: undeclared variable %r" % (self.path, name))

    def compile_block(self, stmts):
        self.scope_stack.append({})
        for x in stmts:
            self.stmt(x)
        self.scope_stack.pop()

    def compile(self):
        for fi, (name, params, body) in enumerate(self.funcs):
            self.fn_addr[fi] = self.here()
            self.fn_argc[fi] = len(params)
            self.scope_stack = [{}]
            self.next_slot = 0
            self.max_slots = 0
            for p in params:
                if is_reserved_ident(p):
                    fail("%s: function %r param %r shadows reserved identifier" % (self.path, name, p))
                if p in self.scope_stack[-1]:
                    fail("%s: function %r duplicate param %r" % (self.path, name, p))
                self.scope_stack[-1][p] = self.next_slot
                self.next_slot += 1
            self.max_slots = self.next_slot
            for s in body:
                self.stmt(s)
            self.fn_lc[fi] = self.max_slots
            self.emit(OP_PUSH_I, 0)
            self.emit(OP_RET)
        self.entry_addrs = [(name, self.fidx[name]) for name in self.entries]
        return self.entry_addrs

    def stmt(self, s):
        k = s[0]
        if k == "let":
            name, e = s[1], s[2]
            if is_reserved_ident(name):
                fail("%s: cannot declare reserved identifier %r" % (self.path, name))
            if name in self.scope_stack[-1]:
                fail("%s: duplicate declaration %r in same block" % (self.path, name))
            self.expr(e)
            slot_idx = self.next_slot
            self.next_slot += 1
            if self.next_slot > self.max_slots:
                self.max_slots = self.next_slot
            self.scope_stack[-1][name] = slot_idx
            self.emit(OP_STORE_L, slot_idx)
        elif k == "assign":
            name, e = s[1], s[2]
            if is_reserved_ident(name):
                fail("%s: cannot assign to reserved identifier %r" % (self.path, name))
            slot_idx = self.slot(name)
            self.expr(e)
            self.emit(OP_STORE_L, slot_idx)
        elif k == "return":
            self.expr(s[1])
            self.emit(OP_RET)
        elif k == "print":
            self.expr(s[1])
            self.emit(OP_PRINT)
        elif k == "exprstmt":
            self.expr(s[1])
            self.emit(OP_POP)
        elif k == "if":
            self.expr(s[1])
            jz = self.emit(OP_JZ)
            self.compile_block(s[2])
            if s[3] is not None:
                jmp = self.emit(OP_JMP)
                self.patch(jz, self.here())
                self.compile_block(s[3])
                self.patch(jmp, self.here())
            else:
                self.patch(jz, self.here())
        elif k == "while":
            start = self.here()
            self.expr(s[1])
            jz = self.emit(OP_JZ)
            self.compile_block(s[2])
            self.emit(OP_JMP, start)
            self.patch(jz, self.here())
        else:
            fail("internal: bad statement %r" % (k,))

    def expr(self, e):
        k = e[0]
        if k == "num":
            if abs(e[1]) > MAX_SAFE:
                fail("%s: integer literal %d exceeds IEEE-754 MAX_SAFE (%d)" % (self.path, e[1], MAX_SAFE))
            self.emit(OP_PUSH_I, e[1])
        elif k == "str":
            self.emit(OP_PUSH_K, self.const(e[1]))
        elif k == "var":
            name = e[1]
            if is_reserved_kind(name):
                self.emit(OP_PUSH_I, KINDU[name[2:]])
            else:
                self.emit(OP_LOAD_L, self.slot(name))
        elif k == "un":
            self.expr(e[2])
            self.emit(OP_NEG if e[1] == "-" else OP_NOT)
        elif k == "bin":
            op = e[1]
            if op == "&&":
                self.expr(e[2])
                self.emit(OP_DUP)
                jz = self.emit(OP_JZ)
                self.emit(OP_POP)
                self.expr(e[3])
                self.emit(OP_NOT)
                self.emit(OP_NOT)
                self.patch(jz, self.here())
            elif op == "||":
                self.expr(e[2])
                self.emit(OP_DUP)
                jnz = self.emit(OP_JNZ)
                self.emit(OP_POP)
                self.expr(e[3])
                self.emit(OP_NOT)
                self.emit(OP_NOT)
                jmp = self.emit(OP_JMP)
                self.patch(jnz, self.here())
                self.emit(OP_POP)
                self.emit(OP_PUSH_I, 1)
                self.patch(jmp, self.here())
            else:
                self.expr(e[2])
                self.expr(e[3])
                self.emit(OPMAP[op])
        elif k == "call":
            name, args = e[1], e[2]
            for a in args:
                self.expr(a)
            if name in self.fidx:
                fi = self.fidx[name] - 1
                if len(args) != len(self.funcs[fi][1]):
                    fail("%s: function %r expects %d args, got %d" %
                         (self.path, name, len(self.funcs[fi][1]), len(args)))
                self.emit(OP_CALL, self.fidx[name])
            elif name in NATIVES:
                if len(args) != NATIVES[name]:
                    fail("%s: native %r expects %d args, got %d" %
                         (self.path, name, NATIVES[name], len(args)))
                self.emit(OP_NATIVE, NATIVE_ID[name])
            else:
                fail("%s: unknown function %r" % (self.path, name))
        else:
            fail("internal: bad expression %r" % (k,))


# ---------------------------------------------------------------- output
def gs_list(name, items, per_line=40):
    rows = []
    chunk = []
    for it in items:
        if isinstance(it, str):
            s = it.replace("\\", "\\\\").replace('"', '\\"').replace("\r", "\\r").replace("\n", "\\n").replace("\t", "\\t")
            chunk.append('"%s"' % s)
        else:
            chunk.append(str(it))
        if len(chunk) >= per_line:
            rows.append(",".join(chunk))
            chunk = []
    if chunk:
        rows.append(",".join(chunk))
    if not rows:
        return "list %s = [];" % name
    return "list %s = [\n%s\n];" % (name, ",\n".join(rows))


def _emit_dispatch_tree(sub_ids, indent, lines):
    pad = "    " * indent
    if len(sub_ids) == 1:
        nid = sub_ids[0]
        name, _, body = NATIVE_BY_ID[nid]
        lines.append("%s# %s (%d)" % (pad, name, nid))
        for bl in body.splitlines():
            lines.append(pad + bl)
        return
    mid = (len(sub_ids) - 1) // 2
    pivot = sub_ids[mid]
    lines.append("%sif $id <= %d {" % (pad, pivot))
    _emit_dispatch_tree(sub_ids[:mid + 1], indent + 1, lines)
    lines.append("%s} else {" % pad)
    _emit_dispatch_tree(sub_ids[mid + 1:], indent + 1, lines)
    lines.append("%s}" % pad)


def emit_dispatch(comp, dispatch_path):
    active_ids = sorted({
        comp.code[i + 1]
        for i in range(0, len(comp.code), 2)
        if comp.code[i] == OP_NATIVE
    })
    out = ["# generated by tools/dslc.py - do not edit"]
    out.append("proc vm_native id, base {")
    if not active_ids:
        out.append("    vm_nat_out = 0;")
    else:
        tree_lines = []
        _emit_dispatch_tree(active_ids, 1, tree_lines)
        tree_text = "\n".join(tree_lines)
        for k in range(4):
            if re.search(r"\ba%d\b" % k, tree_text):
                if k == 0:
                    out.append("    local a0 = vm_st[$base];")
                else:
                    out.append("    local a%d = vm_st[$base + %d];" % (k, k))
        out.extend(tree_lines)
    out.append("}")
    with open(dispatch_path, "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")
    return len(active_ids)


def emit_files(comp, out, ids_path, dispatch_path=None):
    chunks = encode_bc_chunks(comp.code)
    decoded = decode_bc_chunks(chunks)
    if decoded != comp.code:
        fail("internal: vm_bc Base-66 roundtrip verification failed "
             "(got %d items, expected %d)" % (len(decoded), len(comp.code)))
    if len(comp.code) // 2 > 200000:
        fail("instruction count %d exceeds Scratch 200,000 list limit" % (len(comp.code) // 2))
    prog = []
    prog.append("# generated by tools/dslc.py - do not edit")
    prog.append("list vm_bc;")
    prog.append("list vm_arg;")
    prog.append(gs_list("vm_bc_tab", list(BC_ALPHA), per_line=66))
    prog.append(gs_list("vm_bc_pk", chunks, per_line=1))
    prog.append(gs_list("vm_k", comp.consts))
    prog.append(gs_list("vm_fn_addr", comp.fn_addr))
    prog.append(gs_list("vm_fn_argc", comp.fn_argc))
    prog.append(gs_list("vm_fn_lc", comp.fn_lc))
    for name, addr in comp.entry_addrs:
        safe = "".join(c.upper() if c.isalnum() else "_" for c in name)
        prog.append("var VM_ENTRY_%s = %d;" % (safe, addr))
    prog.append("var VM_ENTRY = %d;" % comp.entry_addrs[0][1])
    with open(out, "w", encoding="utf-8") as f:
        f.write("\n".join(prog) + "\n")
    idl = ["# generated by tools/dslc.py - do not edit"]
    for k in KINDS:
        idl.append("var K_%s = %d;" % (k.upper(), KIND[k]))
    if dispatch_path is None:
        for name in NATIVES:
            idl.append("var NAT_%s = %d;" % (name.upper(), NATIVE_ID[name]))
    ops = {
        "OP_HALT": OP_HALT, "OP_PUSH_K": OP_PUSH_K, "OP_PUSH_I": OP_PUSH_I,
        "OP_LOAD_L": OP_LOAD_L, "OP_STORE_L": OP_STORE_L, "OP_ADD": OP_ADD,
        "OP_SUB": OP_SUB, "OP_MUL": OP_MUL, "OP_DIV": OP_DIV, "OP_MOD": OP_MOD,
        "OP_NEG": OP_NEG, "OP_EQ": OP_EQ, "OP_NE": OP_NE, "OP_LT": OP_LT,
        "OP_LE": OP_LE, "OP_GT": OP_GT, "OP_GE": OP_GE, "OP_NOT": OP_NOT,
        "OP_AND": OP_AND, "OP_OR": OP_OR, "OP_JMP": OP_JMP, "OP_JZ": OP_JZ,
        "OP_JNZ": OP_JNZ, "OP_CALL": OP_CALL, "OP_RET": OP_RET,
        "OP_NATIVE": OP_NATIVE, "OP_POP": OP_POP, "OP_DUP": OP_DUP,
    }
    if dispatch_path is None:
        ops["OP_PRINT"] = OP_PRINT
    for name, val in ops.items():
        idl.append("var %s = %d;" % (name, val))
    idl.append(gs_list("vm_nat_argc", [arity for _, arity, _ in NATIVE_SPECS]))
    with open(ids_path, "w", encoding="utf-8") as f:
        f.write("\n".join(idl) + "\n")
    active_cnt = None
    if dispatch_path is not None:
        active_cnt = emit_dispatch(comp, dispatch_path)
    return sum(len(c) for c in chunks), len(chunks), active_cnt


def dump(comp):
    for i in range(0, len(comp.code), 2):
        op, arg = comp.code[i], comp.code[i + 1]
        print("%5d  %-8s %s" % (i + 1, OPNAMES.get(op, "?"), arg))


def main(argv):
    srcs = []
    out = None
    ids = None
    dispatch = None
    entries = []
    show = False
    i = 1
    while i < len(argv):
        a = argv[i]
        if a in ("-o", "--out"):
            if i + 1 >= len(argv):
                fail("option %s requires an argument" % a)
            i += 1; out = argv[i]
        elif a == "--ids":
            if i + 1 >= len(argv):
                fail("option %s requires an argument" % a)
            i += 1; ids = argv[i]
        elif a == "--dispatch":
            if i + 1 >= len(argv):
                fail("option %s requires an argument" % a)
            i += 1; dispatch = argv[i]
        elif a == "--entry":
            if i + 1 >= len(argv):
                fail("option %s requires an argument" % a)
            i += 1; entries.append(argv[i])
        elif a == "--dump":
            show = True
        elif a.startswith("-"):
            fail("unknown option %s" % a)
        else:
            srcs.append(a)
        i += 1
    if not srcs or not out or not ids:
        fail("usage: dslc.py <source.sl> [...] -o <out.gs> --ids <ids.gs> "
             "[--dispatch <dispatch.gs>] [--entry name]... [--dump]")
    if not entries:
        entries = ["main"]
    funcs, natives = [], []
    for src in srcs:
        text = open(src, encoding="utf-8").read()
        toks = lex(text, src)
        f, n = Parser(toks, src).program()
        funcs += f
        natives += n
    comp = Compiler(funcs, natives, ",".join(srcs), entries)
    comp.compile()
    if show:
        dump(comp)
    pk_chars, pk_segs, active_cnt = emit_files(comp, out, ids, dispatch)
    extra = ""
    if active_cnt is not None:
        extra = " (%d/%d active natives -> %s)" % (active_cnt, len(NATIVE_SPECS), dispatch)
    print("dslc: %d instructions (%d packed chars in %d chunks), %d constants, %d functions -> %s%s" %
          (len(comp.code) // 2, pk_chars, pk_segs, len(comp.consts), len(comp.funcs), out, extra))


if __name__ == "__main__":
    main(sys.argv)
