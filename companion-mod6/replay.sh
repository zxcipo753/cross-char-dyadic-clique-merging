#!/bin/sh
# Run from any directory. Generated inputs and binaries stay in a temporary directory.
set -eu
cd "$(dirname "$0")"
run_dir=$(mktemp -d)
trap 'rm -rf "$run_dir"' EXIT
if [ -n "${PYTHON:-}" ]; then py="$PYTHON"
elif command -v python3.12 >/dev/null; then py=python3.12
else py=python3
fi
export PYTHONDONTWRITEBYTECODE=1
"$py" src/fixtures.py > "$run_dir/tables.txt"
"$py" src/three_labels.py > "$run_dir/all3.txt"
awk '$1=="sixSlotBase3" || $1=="rootedTree" || $1=="tensorSquare" || $1=="allFive"' "$run_dir/tables.txt" > "$run_dir/table1.txt"
cmp data/table1.txt "$run_dir/table1.txt"
"${CXX:-c++}" -std=c++20 -O2 src/check.cpp -o "$run_dir/check"
"$py" src/count.py < "$run_dir/tables.txt" > "$run_dir/python.txt"
"$run_dir/check" < "$run_dir/tables.txt" > "$run_dir/cpp.txt"
"$py" src/count.py < "$run_dir/all3.txt" > "$run_dir/all3-python.txt"
"$run_dir/check" < "$run_dir/all3.txt" > "$run_dir/all3-cpp.txt"
cmp results/counts.txt "$run_dir/python.txt"
"$py" src/audit.py "$run_dir" > "$run_dir/audit.txt"
diff -u results/numerical-audit.txt "$run_dir/audit.txt"
cat "$run_dir/audit.txt"
"$py" src/check_examples.py
