#!/usr/bin/env bash
# Run from any directory. The full build expects the project's Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_NUM_THREADS=1 LEAN_NAT_MAX_SIZE=268435456
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
jobs=${JOBS:-1}
if [[ ! $jobs =~ ^[1-9][0-9]*$ ]]; then
  echo 'JOBS must be a positive integer.' >&2
  exit 2
fi

# The three chains of dependencies end at Interval98Bracket, EnvelopeBound
# and Cut144. RiseTotal depends only on the base lower bound and FloorTotal.
cut=(count depth lift credit band front arc peak field localized twin interval98)
trial=(trial precision envelope)
finite=(finite long wide scale step large nine cut138 cut144)

if [[ $# == 0 ]]; then
  lake build
  lake env lean -j1 checks/Audit.lean
  lake env lean -j1 checks/Negative.lean
  lake env python3 -B checks/theorem1.py --jobs "$jobs" --resume
  for d in floor rise; do
    lake env python3 -B "extensions/$d/check.py" --jobs "$jobs"
  done
  for d in "${cut[@]}" "${trial[@]}" "${finite[@]}"; do
    args=(--jobs "$jobs")
    if [[ $d == trial ]]; then args=(); fi
    if [[ $d == precision ]]; then args=(--jobs 1 --width 12); fi
    lake env python3 -B "extensions/$d/check.py" "${args[@]}" --resume
  done
elif [[ $# != 1 || $1 != --assemble ]]; then
  echo 'Usage: bash extensions/results/check.sh [--assemble]' >&2
  exit 2
fi

# Lake supplies the library and Mathlib. Only explicitly built proof
# directories below are added to the search path for the final two files.
modules=(theorem1 floor rise "${cut[@]}" "${trial[@]}" "${finite[@]}")
for d in "${modules[@]}"; do
  if [[ ! -d .lake/$d/out ]]; then
    echo "Missing .lake/$d/out. Run check.sh without --assemble." >&2
    exit 1
  fi
done
lake env bash extensions/results/assemble.sh "${modules[@]}"
