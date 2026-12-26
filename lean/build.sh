#!/bin/sh
# Checks the whole development with Lean 4.19.0 (no other library). Takes about one minute.
# Usage: sh build.sh        (LEAN=/path/to/lean sh build.sh to choose the program)
set -e
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
mkdir -p build/Pmu
LEAN_PATH="$PWD/build"
export LEAN_PATH
if grep -n -w -E 'sorry|admit|axiom|unsafe|native_decide|implemented_by|extern' Pmu/*.lean; then
  echo "forbidden word found"; exit 1
fi
for m in Model Sums Fort Rounds Check Lists Lower Order Small Diagonal Rows Weights Flow Free \
    Window Slab Large Main Extras Audit; do
  echo "$m"
  "$LEAN" -o "build/Pmu/$m.olean" "Pmu/$m.lean"
done
echo "all files checked"
