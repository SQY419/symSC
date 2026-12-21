# Combine factors with equal bases, including general (rational) powers.

proc combine_powers root {
    if $root == 0 or err != "" {
        combine_powers = 0;
    } else {
        combine_powers = vm_alg_run(66, $root, 0, 0);
    }
}
