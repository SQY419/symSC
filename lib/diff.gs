proc diff_expr root, var_name {
    if $root == 0 or err != "" {
        diff_expr = 0;
    } else {
        diff_expr = vm_alg_run(65, $root, norm_ident($var_name), 0);
    }
}
