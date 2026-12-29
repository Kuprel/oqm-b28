set -euo pipefail
src=$1/checks/spin
dir=$(dirname "$0")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
c++ -std=c++17 -O3 -ftrapv -Wall -Wextra -I"$src" "$dir/endpoint.cpp" -o "$tmp/check"
gzip -dc "$dir/correction.gz" > "$tmp/correction.bin"
cat "$src"/block_46010.txt.gz.00{1,2,3} | gzip -dc | "$tmp/check" "$tmp/correction.bin"
