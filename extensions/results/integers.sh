#!/usr/bin/env bash
# Separate arithmetic checks on the new certificates. No Lean installation needed.
set -euo pipefail
cd "$(dirname "$0")/../.."
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
for d in floor rise; do
  bash "extensions/$d/check.sh" "$PWD"
done
for d in count depth lift credit band front arc peak field localized twin interval98 finite; do
  python3 -B "extensions/$d/verify.py" --jobs 1
done
for d in long wide scale step large nine cut138 cut144 trial precision envelope; do
  python3 -B "extensions/$d/verify.py"
done
echo 'The independent checks of the new certificates passed.'
