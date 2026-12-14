# Augmented-matrix solver for the lsolve(...) command.
#
# Native preparation validates the matrix and copies the coefficient columns
# into solve_mat/solve_rhs; the Gauss-Jordan strategy below lives in the DSL.

native lsolve_load(mat);
native sys_rows();
native sys_cols();
native sys_get(i, j);
native sys_set(i, j, v);
native sys_rhs(i);
native sys_set_rhs(i, v);
native list_begin();
native list_add(x);
native list_end();
native solve_simp(e);
native mkadd(a, b);
native mkmul(a, b);
native mkpow(a, b);
native mkneg(a);
native iszero(a);
native is_zero_strong(a);
native solve_err(msg);

fn ls_empty() {
    list_begin();
    return list_end();
}

fn ls_divq(a, b) {
    return solve_simp(mkmul(a, mkpow(b, -1)));
}

fn lsolve(mat) {
    if (lsolve_load(mat) == 0) {
        return 0;
    }
    let n = sys_rows();
    let m = sys_cols();
    let r = 1;
    let c = 1;
    let rank = 0;
    while (r <= n && c <= m) {
        let p = r;
        while (p <= n && is_zero_strong(sys_get(p, c))) {
            p = p + 1;
        }
        if (p <= n) {
            if (p != r) {
                let js = 1;
                while (js <= m) {
                    let tmp = sys_get(r, js);
                    sys_set(r, js, sys_get(p, js));
                    sys_set(p, js, tmp);
                    js = js + 1;
                }
                let tr = sys_rhs(r);
                sys_set_rhs(r, sys_rhs(p));
                sys_set_rhs(p, tr);
            }
            let pivot = sys_get(r, c);
            let j = c;
            while (j <= m) {
                sys_set(r, j, ls_divq(sys_get(r, j), pivot));
                j = j + 1;
            }
            sys_set_rhs(r, ls_divq(sys_rhs(r), pivot));
            let ri = 1;
            while (ri <= n) {
                if (ri != r && !is_zero_strong(sys_get(ri, c))) {
                    let f = sys_get(ri, c);
                    let jc = c;
                    while (jc <= m) {
                        sys_set(ri, jc, solve_simp(mkadd(sys_get(ri, jc), mkneg(mkmul(f, sys_get(r, jc))))));
                        jc = jc + 1;
                    }
                    sys_set_rhs(ri, solve_simp(mkadd(sys_rhs(ri), mkneg(mkmul(f, sys_rhs(r))))));
                }
                ri = ri + 1;
            }
            r = r + 1;
            rank = rank + 1;
        }
        c = c + 1;
    }

    let i = rank + 1;
    while (i <= n) {
        let nz = 0;
        let jz = 1;
        while (jz <= m) {
            if (!is_zero_strong(sys_get(i, jz))) {
                nz = 1;
            }
            jz = jz + 1;
        }
        if (nz == 0 && !is_zero_strong(sys_rhs(i))) {
            return ls_empty();
        }
        i = i + 1;
    }
    if (rank < m) {
        return solve_err("lsolve 方程组有无穷多解");
    }

    list_begin();
    i = 1;
    while (i <= m) {
        list_add(sys_rhs(i));
        i = i + 1;
    }
    return list_end();
}
