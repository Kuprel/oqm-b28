#!/usr/bin/env bash
# Called by check.sh with Lake's environment and the checked directories.
set -euo pipefail
root=$PWD
out=$root/.lake/results
mkdir -p "$out"
for d in "$@"; do
  export LEAN_PATH="$root/.lake/$d/out:$LEAN_PATH"
done
export LEAN_PATH="$out:$LEAN_PATH"
for module in B28Return B28Bounds; do
  cp "$root/extensions/results/$module.lean" "$out/"
  (
    cd "$out"
    lean -j1 -o "$module.olean" "$module.lean"
    lean -j1 --run "$root/checks/Replay.lean" --module "$module"
  )
done
printf '%s\n' 'Verified Theory.B28.bounds, Theory.B28.cuts503 and Theory.B28.cuts2662.'
