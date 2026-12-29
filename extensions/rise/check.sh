set -euo pipefail
src="$1/checks/spin"
dir=$(dirname "$0")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
c++ -std=c++17 -O3 -ftrapv -Wall -Wextra -I"$src" "$dir/check.cpp" -o "$tmp/check"
cat "$dir"/block.txt.gz.00{1,2,3} | gzip -dc | "$tmp/check" |
    tee "$tmp/report"
grep -q '^  460130/1000000  scale [0-9]*  row slack at least 1073741823$' "$tmp/report"
grep -q '^  460135/1000000  scale [0-9]*  row slack at least 1073741823$' "$tmp/report"
grep -q '^Verified both endpoints at local margin 1$' "$tmp/report"
