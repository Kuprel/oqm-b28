#!/bin/bash
set -eu
export LEAN_PATH=.lake/nine/out:.lake/large/out:.lake/step/out:.lake/band/out:.lake/credit/out:.lake/scale/out:.lake/wide/out:.lake/long/out:.lake/finite/out:.lake/lift/out:.lake/depth/out:.lake/count/out:.lake/theorem1/out:$LEAN_PATH
export LEAN_NAT_MAX_SIZE=1073741824 LEAN_NUM_THREADS=1
mkdir -p .lake/windowsites
export LEAN_PATH=.lake/windowsites:$LEAN_PATH
lean -j1 -R extensions/windowsites -o .lake/windowsites/WindowSites.olean extensions/windowsites/WindowSites.lean
lean --run checks/Replay.lean --module WindowSites
