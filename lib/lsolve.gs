# Native preparation for the DSL lsolve solver.
#
# The matrix is validated and copied into the same row-major coefficient
# storage used by the solve system.  Gauss-Jordan itself lives in
# lang/lsolve.sl.

func lsolve_load(mat) {
    if $mat == 0 or is_container($mat) == false {
        set_err "lsolve 输入必须是矩阵";
        return 0;
    }
    local n = nd_den[$mat];
    if n < 1 {
        set_err "lsolve 矩阵为空";
        return 0;
    }
    local row1 = ct_elems[nd_num[$mat]];
    if is_container(row1) == false {
        set_err "lsolve 输入必须是矩阵";
        return 0;
    }
    local m = nd_den[row1];
    if m < 2 {
        set_err "lsolve 矩阵至少需要系数列和右端列";
        return 0;
    }

    delete solve_mat;
    delete solve_rhs;
    delete solve_x;
    solve_rows = n;
    solve_cols = m - 1;

    local i = 1;
    until i > n {
        local row = ct_elems[nd_num[$mat] + i - 1];
        if is_container(row) == false or nd_den[row] != m {
            set_err "lsolve 矩阵行长度不一致";
            return 0;
        }
        local j = 1;
        until j > solve_cols {
            local cell = ct_elems[nd_num[row] + j - 1];
            if not is_scalar_node(cell) {
                set_err "lsolve 输入必须是矩阵";
                return 0;
            }
            add cell to solve_mat;
            j++;
        }
        local rcell = ct_elems[nd_num[row] + m - 1];
        if not is_scalar_node(rcell) {
            set_err "lsolve 输入必须是矩阵";
            return 0;
        }
        add rcell to solve_rhs;
        i++;
    }

    i = 1;
    until i > solve_cols {
        add 0 to solve_x;
        i++;
    }
    return 1;
}
