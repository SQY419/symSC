# Trigonometric rewriting commands (AST walkers in lang/alg.sl; big-int even
# power reduction stays native here).

var tt_fast_even = false;

proc tt_even_pow kind, arg, n {
    tt_even_pow = vm_ineq(48, $arg, $kind * 1000000 + $n);
}

func tt_has_sym_den(root) {
    if $root == 0 { return false; }
    return vm_alg_run(3, $root, 0, 0) == 1;
}

proc tt_apply root, mode {
    tt_fast_even = false;
    tt_apply = vm_alg_run(2, $root, $mode, 0);
}

# ---------------------------------------------------------------------------
# Collapse tan(u/2) rational forms back to sin/cos of 2*u when that lowers
# the number of trigonometric nodes.  This is used by simplify, trigcos and
# the integration command (never by the explicit halftan transformation).
# ---------------------------------------------------------------------------

func tt_trig_count(root) {
    if $root == 0 { return 0; }
    return vm_ineq(41, $root, 0);
}

func tt_has_half_tan(root) {
    if $root == 0 { return 0; }
    return vm_ineq(41, $root, 1);
}

func trig_half_tidy(root) {
    if $root == 0 or err != "" { return 0; }
    if not unlimited_mode and MAX_NODES - node_count < 8192 { return 0; }
    if tt_has_half_tan($root) == 0 { return 0; }
    local cap = node_count + 4096;
    if not unlimited_mode and cap > MAX_NODES - 4096 { cap = MAX_NODES - 4096; }
    local oc = tt_trig_count($root);
    local cand = vm_alg_run(2, $root, 10, 0);
    if cand == 0 or err != "" or (not unlimited_mode and node_count > cap) { err = ""; return 0; }
    local c7 = vm_alg_run(2, cand, 7, 0);
    if c7 == 0 or err != "" or (not unlimited_mode and node_count > cap) { err = ""; return 0; }
    cand = c7;
    trig_simplify cand;
    if err == "" and trig_simplify != 0 { cand = trig_simplify; }
    if err != "" or (not unlimited_mode and node_count > cap) { err = ""; return 0; }
    expand_expr cand;
    if err == "" and expand_expr != 0 { cand = expand_expr; }
    if err != "" or (not unlimited_mode and node_count > cap) { err = ""; return 0; }
    if tt_has_sym_den(cand) == 1 {
        combine_fractions cand;
        if err == "" and combine_fractions != 0 { cand = combine_fractions; }
        if err != "" or (not unlimited_mode and node_count > cap) { err = ""; return 0; }
    }
    rules_simplify cand;
    if err == "" and rules_simplify != 0 { cand = rules_simplify; }
    if err != "" or (not unlimited_mode and node_count > cap) { err = ""; return 0; }
    local c2 = vm_alg_run(2, cand, 2, 0);
    if c2 == 0 or err != "" or (not unlimited_mode and node_count > cap) { err = ""; return 0; }
    rules_simplify c2;
    if err == "" and rules_simplify != 0 { cand = rules_simplify; }
    if err != "" or (not unlimited_mode and node_count > cap) { err = ""; return 0; }
    local nc = tt_trig_count(cand);
    if nc < oc { return cand; }
    return 0;
}
