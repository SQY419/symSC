<div align="center">

<p>
  <img alt="logo" src="/assets/logo.svg" />
</p>

<h3>sym Scratch</h3>

CAS in Scratch

[Scratch](https://scratch.mit.edu) · [turbowarp](https://turbowarp.org)

</div>


用 [GoboScript](https://github.com/aspizu/goboscript) 实现的、可编译到原版 Scratch 3.0 的符号计算。
无**第三方扩展**。


以前的版本是 [symSc](https://github.com/SQY419/Beta-Math/tree/main/symSC)，有数学输出。本实现也有数学输出，但不如旧版的美观。旧版本不支持 Vector ，不定积分等内容。

支持有理数、任意精度整数、BigFloat 科学计数法、多项式、根式、三角、微积分、极限、向量、矩阵、嵌套列表、变量定义。

**欢迎反馈 bug。**

更多信息请参阅[文档](https://sqy419.axolotlpower.com/symsc)。
***

**示例**

```text
simplify(2*x + 3*x - x)
> 4*x

diff(x^x, x)
> x^x + ln(x)*x^x

sqrt(8/9)
> 2/3*sqrt(2)

8^(1/3)
> 2

12^(1/2)
> 2*sqrt(3)

sqrt(x)-x^(1/2)
> 0

limit(sqrt(1+x^2)/x, x, oo)
> 1

series(1/(e^(-x)+1), x=oo, 5)
> -e^(-x) - e^(-3*x) - e^(-5*x) + e^(-2*x) + e^(-4*x) + 1

1+1/x-(x+1)/x
> 0

1/x+1/y
> (x + y)/(x*y)

limit(1/x, x, oo)
> 0

approx(2^(2^100))
> 1e381600854690000000000000000000

(1+sqrt(2))^50
> 4866752642924153522*sqrt(2) + 6882627592338442563

10^20*x + 10^20*x
> 200000000000000000000*x

(10^20+1)*(10^20-1)
> 9999999999999999999999999999999999999999
```

对每个输入先解析成节点树，再做化简、规则匹配和结构重写。


**算法**

- 有理数：约分 + 安全整数运算
- 高精度整数：十进制压位，平方-乘幂
- 多项式 GCD：一元精确除法、二元 modular GCD、n 元 Kronecker/网格插值
- 幂与根式：同底合并、指数律等模式匹配
- 极限：有限点洛必达或者级数，无穷远用 Gruntz: leading-term 比较
- BigFloat：尾数 + 十进制指数两个 double，例如`1.14514e+1919810`
- 不定积分：换元法、分部积分、Risch-Norman
- 方程求解：求根公式，因式分解，结式消元、简易 Gröbner 基

***

**语法**

函数式命令：

```text
simplify(expr)          expand(expr)
diff(expr[, var])       subst(expr, var=expr)
eval(expr, var=value)   approx(expr)
gcd(a, b)               lcm(a, b)
series(expr, x=a, n)    limit(expr, x, a)    # x=oo / infinity 支持渐进展开
```

变量定义：

```text
a=1
b=x^2+1
a+b
> x^2 + 2

a=114514
purge(a)
> 114514

purge(a)
> nil
```

具名函数：

```text
f(x)=x^2+1
f(2)
> 5

f(y)
> y^2 + 1

g(x,y)=x+y
g(2,3)
> 5
```

函数参数优先于同名全局变量；重定义同名函数会直接覆盖。

容器：

```text
[1,2,3]                        向量
[[1,2],[3,4]]                  矩阵
{1, {2, 3}, [4, 5]}            普通列表，可任意嵌套
```

容器的一元标量函数会逐元素映射：

```text
sqrt([1,4,9])                  -> [1, 2, 3]
sin([0,pi/2])                  -> [0, 1]
approx([sqrt(2),pi])           -> [1.4142135624, 3.1415926536]
```

**按钮/快捷键**

`c` 清屏，`h` 显示帮助。终端文本可拖动滚动，最多保留 5000 行。

**鲁棒性**

```text
1+
> Error: Missing operator number @ func 'tokenizer'

[1,2,3][0]
> Error: Index out of range @ func 'index'
```

***

**构建**

需要 GoboScript 编译器：

```bash
# 在仓库根目录
GOBOSCRIPT=/path/to/goboscript ./tests/build.sh
```

**借物表**

- [GoboScript](https://github.com/aspizu/goboscript)
- Source Code Pro，Adobe，SIL Open Font License 1.1
- TurboWarp / Scratch 3.0 runtime

**快照**

![terminal](terminal-preview.png)
