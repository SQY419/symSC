# 构建与测试

本仓库只保存源码，`.sb3` 是从源码编译出来的产物，不纳入版本库。下面说明依赖、编译、测试和常见问题。

## 1. 依赖

| 工具 | 用途 | 说明 |
| --- | --- | --- |
| GoboScript | 把 `.gs` 编译成 `.sb3` | 上游：<https://github.com/aspizu/goboscript>，从 Releases 下载预编译包或按上游文档自行构建。需要能直接执行 `goboscript`，或用 `GOBOSCRIPT=` 指定路径 |
| Python 3 | `tools/dslc.py` 及 sb3 后处理脚本 | 只依赖标准库；已在 Python 3.13 上验证 |
| Node.js + npm | 运行 `tests/` 下的回归测试 | 测试依赖 `scratch-vm@5.0.300`；已在 Node 24 上验证 |

Windows 请在 WSL 或 Git Bash 中执行，构建脚本是 bash + Python。

## 2. 一次性准备

```bash
cd tests
npm ci
cd ..
```

`npm ci` 按 `tests/package-lock.json` 安装测试依赖，约 160 MB，装进被 `.gitignore` 忽略的 `tests/node_modules/`。

## 3. 一键编译并跑全部测试

```bash
GOBOSCRIPT=/path/to/goboscript ./tests/build.sh
```

`tests/build.sh` 依次做这些事：

1. 用 `tools/dslc.py` 把 `lang/*.sl` 编译成 `lib/vmprog.gs` 和 `lib/vmids.gs`；
2. 把 `lib/`、`assets/blank.svg` 复制进 `tests/project/`，并由 `tests/project/cases.txt` 生成 `tests/project/data/cases.gs`；
3. `goboscript build -o symSC.sb3` 编译主项目；
4. 后处理：`promote_target.py`（asker 角色）、`set_glyph_rotation.py`（字形旋转中心）、`stage_click_hat.py`（把舞台点击事件改写成 `event_whenstageclicked`）、`stamp_build.py`（写入构建时间）；
5. 编译测试专用项目 `tests/tests.sb3`；
6. 每个产物生成压缩版和 readable 版：默认版用 `shrink_sb3.py`（短名、体积小），readable 版用 `shrink_sb3.py --no-mangle`（保留函数/变量名）并用 `layout_columns.py` 把顶层脚本排成纵横矩形；
7. 依次运行第 5 节的 4 个测试脚本；任何一步失败，脚本以非零状态退出。

产物：

- `symSC.sb3` —— 可直接拖进 Scratch / TurboWarp 运行的项目；
- `symSC-readable.sb3` —— 同内容、保留源码函数名/参数名的可读版本；
- `tests/tests.sb3` —— 回归测试用的项目。
- `tests/tests-readable.sb3` —— 测试项目的可读版本。

两个文件都在 `.gitignore` 里，不要提交。

## 4. 只编译，不跑测试

可以手动执行第 3 节的 1–6 步：

```bash
python3 tools/dslc.py lang/limit.sl lang/solve.sl lang/sum.sl lang/integrate.sl \
  lang/series.sl lang/number.sl lang/lsolve.sl lang/groebner.sl lang/alg.sl \
  lang/linalg.sl lang/ineq.sl lang/laplace.sl \
  -o lib/vmprog.gs --ids lib/vmids.gs \
  --entry lim --entry solve --entry symsum --entry integrate \
  --entry series --entry number --entry lsolve --entry irr_int_quart \
  --entry groebner --entry alg_main --entry csolve --entry series_aux \
  --entry linalg_main --entry ineq_main --entry laplace_main

goboscript build -o symSC.sb3
python3 tools/promote_target.py symSC.sb3 asker
python3 tools/set_glyph_rotation.py symSC.sb3
python3 tools/stage_click_hat.py symSC.sb3
python3 tools/stamp_build.py symSC.sb3 "$(date '+%Y-%m-%d %H:%M:%S')"
cp -f symSC.sb3 symSC-readable.sb3
python3 tools/shrink_sb3.py symSC.sb3
python3 tools/shrink_sb3.py --no-mangle symSC-readable.sb3
python3 tools/layout_columns.py symSC-readable.sb3
```

几点注意：

- 改了 `lang/*.sl` 必须重跑第一步；单独 `goboscript build` 不会重新生成 `lib/vmprog.gs`。
- `tests/build.sh` 里的 `.sl` 列表是写死的，新增语言文件时要同步加进去。
- `stage_click_hat.py` 不能省：GoboScript 的 `onclick` 只能生成 `event_whenthisspriteclicked`，舞台上的点击需要这一步改写成 `event_whenstageclicked`。

积木统计（可选）：

```bash
python3 tools/blocks.py symSC.sb3 --top 20
```

## 5. 测试

测试都基于 headless 的 `scratch-vm`，不需要浏览器。

| 命令 | 内容 | 通过标志 |
| --- | --- | --- |
| `node tests/run_vm.js tests/tests.sb3 tests/project/cases.txt tests/expected.txt` | CAS 回归用例（当前 1239 条） | `1239/1239 passed` |
| `node tests/ui_smoke.js symSC.sb3` | 终端 UI 交互：输入、回车、滚动、结果 | `UI_SMOKE_OK` |
| `node tests/ui_api_smoke.js symSC.sb3` | UI 接口变量、LaTeX 输入/输出 | `UI_API_SMOKE_OK` |
| `node tests/defs_smoke.js symSC.sb3` | 变量、用户函数、`purge` 等 | `DEFS_SMOKE_OK` |

`run_vm.js` 的用例在 `tests/project/cases.txt`，一行一条；期望输出在 `tests/expected.txt`，按同样顺序一行一条。新增用例时两个文件在同一位置各加一行。

只打印实际输出、不比对（可用于更新期望值）：

```bash
node tests/run_vm.js tests/tests.sb3 tests/project/cases.txt
```

任意表达式快速试算：

```bash
node tests/ask.js symSC.sb3 "diff(x^x,x)" "integrate(ln(x),x)"
printf '1+1\nfactor(x^4-1)\n' | node tests/ask.js symSC.sb3
```

用例较多时可用并行 runner：

```bash
node tests/run_vm_parallel.js tests/tests.sb3 tests/project/cases.txt tests/expected.txt
```

## 6. 常见问题

- `goboscript: command not found`：用 `GOBOSCRIPT=/绝对路径 ./tests/build.sh`，或把编译器放进 `PATH`。脚本默认会找 `../goboscript-bin/goboscript`。
- `Cannot find module 'scratch-vm'`：还没执行 `cd tests && npm ci`。
- 构建时大量 `warning: unused variable ...`：GoboScript 对未使用变量/列表的提示，不影响产物。
- 修改 `tests/expected.txt` 后测试错位：该文件行数必须与 `tests/project/cases.txt` 一致。
- 改了 `main.gs` / `stage.gs` / `lib/` 但产物没变化：重跑 `tests/build.sh`；它每次都会重新生成 `lib/vmprog.gs` 并重新编译。

## 7. 目录速览（编译相关）

```text
main.gs        入口脚本与命令分发
stage.gs       舞台脚本
printer.gs     线性输出
asker.gs       交互角色
lib/           CAS 核心：解析、化简、求解、积分、打印等
lang/          DSL 源码，经 tools/dslc.py 编译进 lib/vmprog.gs
tools/         dslc 编译器、sb3 后处理与资源生成脚本
assets/        字形 SVG、舞台背景
tests/         回归用例、测试运行器、测试项目
```
