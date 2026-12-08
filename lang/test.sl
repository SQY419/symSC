fn add3(a, b, c) { return a + b + c; }
fn sum(n) {
    let s = 0;
    let i = 1;
    while (i <= n) { s = s + i; i = i + 1; }
    return s;
}
fn fib(n) {
    if (n < 2) { return n; }
    return fib(n - 1) + fib(n - 2);
}
fn main() { return sum(100) + add3(1, 2, 3) + fib(10); }
