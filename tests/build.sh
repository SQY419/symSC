#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
GOBOSCRIPT="${GOBOSCRIPT:-../goboscript-bin/goboscript}"
python3 tools/dslc.py lang/limit.sl lang/solve.sl lang/sum.sl lang/integrate.sl lang/gosper.sl lang/series.sl lang/number.sl lang/lsolve.sl lang/groebner.sl lang/alg.sl lang/linalg.sl lang/ineq.sl lang/laplace.sl -o lib/vmprog.gs --ids lib/vmids.gs --dispatch lib/vm_dispatch.gs --entry lim --entry solve --entry symsum --entry integrate --entry series --entry number --entry lsolve --entry irr_int_quart --entry groebner --entry alg_main --entry csolve --entry series_aux --entry linalg_main --entry ineq_main --entry laplace_main
rm -rf tests/project/lib
cp -r lib tests/project/lib
cp assets/blank.svg tests/project/blank.svg
python3 - <<'PY'
import json, os
cases = [line for line in open('tests/project/cases.txt', encoding='utf-8').read().splitlines() if line != '']
os.makedirs('tests/project/data', exist_ok=True)
with open('tests/project/data/cases.gs', 'w', encoding='utf-8') as f:
    f.write('list cases = ' + json.dumps(cases, ensure_ascii=False) + ';\n')
PY
"$GOBOSCRIPT" build -o symSC.sb3
python3 tools/promote_target.py symSC.sb3 asker
python3 tools/set_glyph_rotation.py symSC.sb3
python3 tools/stage_click_hat.py symSC.sb3
STAMP="$(TZ="${BUILD_TZ:-Asia/Shanghai}" date '+%Y-%m-%d %H:%M:%S')"
python3 tools/stamp_build.py symSC.sb3 "$STAMP"
cp -f symSC.sb3 symSC-readable.sb3
"$GOBOSCRIPT" build tests/project -o tests/tests.sb3
cp -f tests/tests.sb3 tests/tests-readable.sb3
python3 tools/shrink_sb3.py symSC.sb3
python3 tools/shrink_sb3.py tests/tests.sb3
python3 tools/shrink_sb3.py --no-mangle symSC-readable.sb3
python3 tools/shrink_sb3.py --no-mangle tests/tests-readable.sb3
python3 tools/layout_columns.py symSC-readable.sb3
python3 tools/layout_columns.py tests/tests-readable.sb3
node tests/run_vm.js tests/tests.sb3 tests/project/cases.txt tests/expected.txt
node tests/ui_smoke.js symSC.sb3
node tests/ui_api_smoke.js symSC.sb3
node tests/defs_smoke.js symSC.sb3
