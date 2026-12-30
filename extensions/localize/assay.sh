#!/usr/bin/env bash
set -euo pipefail
# Optional first and last bit counts. Both are inclusive.
lo=${1:-2}
hi=${2:-30}
dir=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cxx=${CXX:-g++}
nice -n 19 "$cxx" -std=c++17 -O3 -march=native -fno-math-errno -ffp-contract=fast "$dir/proposal.cpp" -o "$tmp/proposal"
nice -n 19 "$cxx" -std=c++17 -O3 -march=native -ftrapv "$dir/verify.cpp" -o "$tmp/verify"
seed=(0 0 .577 .502 .453 .417 .390 .369 .351 .337 .325 .315 .306 .298 .291 .285 .279 .274 .270 .266 .262 .258 .255 .252 .249 .246 .244 .242 .240 .2375 .2355)
for ((n=lo; n<=hi; ++n)); do
    nice -n 19 "$tmp/proposal" "$n" "${seed[n]}" | nice -n 19 "$tmp/verify"
done
