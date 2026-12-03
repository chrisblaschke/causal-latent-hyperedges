#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

mode=${1:---quick}
if [[ $# -gt 1 || ( $mode != --quick && $mode != --full ) ]]; then
    printf 'Usage: bash verify/run_all.sh [--quick|--full]\n' >&2
    exit 2
fi

export CUDA_VISIBLE_DEVICES="" HIP_VISIBLE_DEVICES="" ROCR_VISIBLE_DEVICES=""
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUNBUFFERED=1
unset PYTHONOPTIMIZE
SECONDS=0
passed=0
failed=0
python=(uv run --no-project --python 3.12 --with python-sat==1.9.dev25 python -O)

run() {
    local start=$SECONDS
    printf '\n== %s ==\n' "$*"
    if ( ulimit -S -v 8000000 && "${python[@]}" "verify/$1" "${@:2}" ); then
        printf 'PASS: %s (%ss)\n' "$*" "$((SECONDS - start))"
        passed=$((passed + 1))
    else
        local code=$?
        printf 'FAIL: %s (exit %s, %ss)\n' "$*" "$code" "$((SECONDS - start))" >&2
        failed=$((failed + 1))
    fi
}

for script in witnesses constructions thm4 supports thm10; do
    run "62/$script.py"
done
for script in test_gg test_ge test_mut; do
    run "65/$script.py"
done
if [[ $mode == --full ]]; then
    run 65/exh_331.py
fi
for script in t_core t_lift t_sec2 t_sec3 t_e1 t_sec4 t_pure; do
    run "73/$script.py"
done
run 75/sec1_prover.py
run 75/sec1_sat.py
run 75/sec2_protocol.py 75
if [[ $mode == --full ]]; then
    run 75/sec2_protocol.py 7501
fi
run 93-m1-expansion/verify_m1_additions.py
run 96-audit-report93/audit96.py

printf '\nSummary (%s): %s PASS, %s FAIL, %ss\n' "$mode" "$passed" "$failed" "$SECONDS"
(( failed == 0 ))
