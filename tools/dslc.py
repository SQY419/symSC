#!/usr/bin/env python3
"""dslc.py - compile the symSC .sl DSL into Scratch bytecode lists.

The DSL is deliberately small: functions, let/assign, if/else, while,
return, arithmetic/comparisons, native calls.  The compiler runs at
build time (Python); the Scratch project only carries the bytecode and
the VM in lib/vm.gs.

Usage:
  python3 tools/dslc.py lang/limit.sl [more.sl ...] -o lib/vmprog.gs \
      --ids lib/vmids.gs --entry lim [--entry solve]
"""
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

# name -> arity.  IDs are 1-based and stable; lib/vm.gs dispatches on them.
NATIVES = {
    "nk": 1, "na": 1, "nb": 1, "nnum": 1, "nden": 1, "ntxt": 1,
    "isvar": 2, "islimvar": 1, "iskind": 2, "hasx": 1, "hasexplog": 1, "same": 2,
    "isnum": 1, "isinf": 1, "iszero": 1, "isone": 1, "isnode": 1,
    "simp": 1, "alg": 1, "sign": 1, "pr": 1,
    "mknum": 2, "mkvar": 1, "mkadd": 2, "mkmul": 2, "mkpow": 2, "mkbig": 1,
    "mkpowexpr": 2, "mkln": 1, "mkexp": 1, "mksqrt": 1, "mkneg": 1,
    "ln1p": 2, "mkinf": 1, "const_e": 0, "const_pi": 0,
    "dbg": 1, "lim_alg": 1, "mkfactor": 2, "div_alg": 2,
    # --- solve: accessors for the equations / unknown names prepared by lib/solve.gs
    "solve_n": 0, "solve_eq": 1, "solve_var_n": 0, "solve_var": 1,
    "poly_prep": 2, "poly_deg": 0, "poly_coef": 1,
    "sys_prep": 0, "sys_rows": 0, "sys_cols": 0,
    "sys_get": 2, "sys_set": 3, "sys_rhs": 1, "sys_set_rhs": 2,
    "sys_x_set": 2, "sys_x_get": 1,
    "list_begin": 0, "list_add": 1, "list_end": 0,
    "solve_simp": 1, "solve_err": 1,
    "solve_factor_prep": 2, "solve_factor_count": 0, "solve_factor": 1,
    "solve_merge": 2, "solve_sort": 1, "solve_root": 2,
    "solve_begin": 1, "solve_prep": 3,
    "solve_branch_count": 1, "solve_branch": 2,
    "solve_u": 0, "solve_submode": 0, "solve_uval": 0, "solve_ru": 0, "solve_poly_expr": 0, "solve_atom_count": 0, "solve_atom_subst": 1, "solve_poly_reset": 0, "solve_numeric": 2, "solve_numeric_list": 0, "solve_unsupported": 0, "solve_direct_count": 0, "solve_direct_list": 0,
    "solve_invert_one": 4, "solve_invert_list": 4,
    "solve_filter": 3,
    # --- 2x2 nonlinear system primitives
    "sys_subst": 3, "sys_eval": 5, "sys_eval_ok": 0, "sys_list_at": 2, "sys_mk_float": 1, "sys_iso": 2, "sys_has_float": 1,
    "sys_has_trig": 1,
    # --- symbolic polynomial summation
    "sym_prep": 2, "sym_deg": 0, "sym_coef": 1,
    "sym_faul_coef": 2, "sym_simp": 1, "sym_pow": 2,
    # --- series (Taylor/asymptotic)
    "series_diff": 2, "series_at": 3, "series_simp": 1,
    "series_subst": 3, "series_has_exp": 1, "series_exp_rewrite": 3, "series_coeff": 2, "series_simp_full": 1,
    "series_quot": 4, "series_composed": 2, "series_ps": 4,
    # --- integer number theory
    "nt_dec": 1, "nt_node": 1, "nt_bool": 1, "nt_err": 1,
    "nt_iszero": 1, "nt_isone": 1, "nt_abs": 1, "nt_cmp": 2, "nt_cmp_abs": 2,
    "nt_add": 2, "nt_sub": 2, "nt_mul": 2, "nt_div": 2, "nt_mod": 2,
    "nt_gcd": 2, "nt_half": 1, "nt_odd": 1,
    "nt_modmul": 3, "nt_modadd": 3, "nt_modsub": 3,
    "nt_factor_reset": 0, "nt_factor_push": 1, "nt_factor_expr": 1, "nt_trial_factor": 2, "nt_factor_push_open": 1,
    # --- simple symbolic integration
    "integ_lin_prep": 2, "integ_a": 0, "integ_b": 0, "integ_monomial": 2, "integ_monocoef": 0,
    "integ_func": 2, "integ_abs": 1, "integ_simp": 1, "integ_expand": 1,
    "integ_diff": 2, "integ_div": 2,
    "integ_rational_partial": 2, "integ_log_deriv_ext": 2, "integ_exp_rat": 2,
    # --- general substitution helpers
    "integ_subst": 3, "integ_abs_to_var": 2, "integ_getvar": 0, "integ_setvar": 1,
    "integ_depth_get": 0, "integ_depth_inc": 0, "integ_depth_dec": 0,
    "integ_has_sqrt": 2, "integ_has_exp": 1, "integ_has_ln": 1, "integ_rules": 1, "integ_clear_err": 0, "integ_combine": 1,
    "integ_asin_form": 2, "integ_sqrt_quad": 2, "integ_atan_form": 2, "integ_x_over_sqrt": 2,
    # --- lsolve augmented-matrix preparation
    "lsolve_load": 1,
    # --- v2 safety & math helpers (aligned with lib/vm.gs)
    "sgn": 1, "is_finite": 1, "num_cmp_lt1": 1, "is_unlimited": 0, "nt_len": 1, "sys_check_param": 1,
    "eval_sgn": 1, "vm_node_budget": 2,
    "nt_rho_fast": 2, "risch_integrate": 3,
    "lim_expand_simp": 1, "is_zero_strong": 1, "gb_op": 3, "sys_nl_op": 4,
    "risch_op": 4, "alg_op": 4, "cs_op": 4, "ser_op": 4, "sx_op": 4,
    "la_op": 4, "as_op": 4, "sp_op": 4,
}

KINDS = [
    "Num", "Var", "Add", "Mul", "Pow", "Sin", "Cos", "Tan", "Exp", "Ln",
    "Log", "Sqrt", "Abs", "Asin", "Acos", "Atan", "Pi", "E", "Float",
    "PowE", "UN", "Inf", "Unknown", "Sgn", "Big", "Vec", "List", "Approx",
    "BigFloat", "Length", "UnitV", "Transpose", "Det", "Cmp", "Bool", "Nil",
    "I", "Psi", "EulerGamma",
]
KIND = {k: i for i, k in enumerate(KINDS)}
KINDU = {k.upper(): i for i, k in enumerate(KINDS)}

OPMAP = {
    "+": OP_ADD, "-": OP_SUB, "*": OP_MUL, "/": OP_DIV, "%": OP_MOD,
    "==": OP_EQ, "!=": OP_NE, "<": OP_LT, "<=": OP_LE, ">": OP_GT,
    ">=": OP_GE,
}


MAX_SAFE = 9007199254740991


RESERVED_IDENTS = frozenset(["true", "false"])


def is_reserved_kind(name):
    return name.startswith("K_") and name[2:] in KINDU


def is_reserved_ident(name):
    return name in RESERVED_IDENTS or is_reserved_kind(name)


def fail(msg):
    sys.stderr.write("dslc: error: " + msg + "\n")
    sys.exit(1)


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
        return len(self.code) + 1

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
                self.emit(OP_NATIVE, list(NATIVES).index(name) + 1)
            else:
                fail("%s: unknown function %r" % (self.path, name))
        else:
            fail("internal: bad expression %r" % (k,))


# ---------------------------------------------------------------- output
def gs_list(name, items, per_line=40):
    out = ["list %s = [" % name]
    chunk = []
    for it in items:
        if isinstance(it, str):
            s = it.replace("\\", "\\\\").replace('"', '\\"').replace("\r", "\\r").replace("\n", "\\n").replace("\t", "\\t")
            chunk.append('"%s"' % s)
        else:
            chunk.append(str(it))
        if len(chunk) >= per_line:
            out.append(",".join(chunk) + ",")
            chunk = []
    if chunk:
        out.append(",".join(chunk))
    out.append("];")
    return "\n".join(out)


def emit_files(comp, out, ids_path):
    prog = []
    prog.append("# generated by tools/dslc.py - do not edit")
    prog.append(gs_list("vm_bc", comp.code))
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
    for name in NATIVES:
        idl.append("var NAT_%s = %d;" % (name.upper(), list(NATIVES).index(name) + 1))
    ops = {
        "OP_HALT": OP_HALT, "OP_PUSH_K": OP_PUSH_K, "OP_PUSH_I": OP_PUSH_I,
        "OP_LOAD_L": OP_LOAD_L, "OP_STORE_L": OP_STORE_L, "OP_ADD": OP_ADD,
        "OP_SUB": OP_SUB, "OP_MUL": OP_MUL, "OP_DIV": OP_DIV, "OP_MOD": OP_MOD,
        "OP_NEG": OP_NEG, "OP_EQ": OP_EQ, "OP_NE": OP_NE, "OP_LT": OP_LT,
        "OP_LE": OP_LE, "OP_GT": OP_GT, "OP_GE": OP_GE, "OP_NOT": OP_NOT,
        "OP_AND": OP_AND, "OP_OR": OP_OR, "OP_JMP": OP_JMP, "OP_JZ": OP_JZ,
        "OP_JNZ": OP_JNZ, "OP_CALL": OP_CALL, "OP_RET": OP_RET,
        "OP_NATIVE": OP_NATIVE, "OP_POP": OP_POP, "OP_DUP": OP_DUP,
        "OP_PRINT": OP_PRINT,
    }
    for name, val in ops.items():
        idl.append("var %s = %d;" % (name, val))
    idl.append(gs_list("vm_nat_argc", list(NATIVES.values())))
    with open(ids_path, "w", encoding="utf-8") as f:
        f.write("\n".join(idl) + "\n")


def dump(comp):
    for i in range(0, len(comp.code), 2):
        op, arg = comp.code[i], comp.code[i + 1]
        print("%5d  %-8s %s" % (i + 1, OPNAMES.get(op, "?"), arg))


def main(argv):
    srcs = []
    out = None
    ids = None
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
             "[--entry name]... [--dump]")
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
    emit_files(comp, out, ids)
    print("dslc: %d instructions, %d constants, %d functions -> %s" %
          (len(comp.code) // 2, len(comp.consts), len(comp.funcs), out))


if __name__ == "__main__":
    main(sys.argv)
