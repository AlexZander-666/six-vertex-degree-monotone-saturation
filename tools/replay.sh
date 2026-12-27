#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../Lean"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
test ! -e .lake/build
while read -r dep pin; do
    test "$(git -C ".lake/packages/$dep" rev-parse HEAD)" = "$pin"
done < dependencies.lock
out=.lake/build/lib/lean
mkdir -p "$out/Sat54"
lean --version | grep 'version 4.33.1'
paths="$PWD/$out"
while read -r dep pin; do paths="$paths:$PWD/.lake/packages/$dep/.lake/build/lib/lean"; done < dependencies.lock
export LEAN_PATH="$paths"
while read -r m; do
    f=${m//.//}
    echo "BUILD $m"
    lean -j1 -DwarningAsError=true -o "$out/$f.olean" "$f.lean"
done < modules.txt
lean -j1 -DwarningAsError=true ../tools/Replay.lean | tee .lake/build/kernel.log
sed -n 's/^REPLAY OK //p' .lake/build/kernel.log | cmp modules.txt -
python3 -IB ../tools/audit.py | lean -j1 -DwarningAsError=true --stdin > .lake/build/types.log
python3 -IB ../tools/audit.py .lake/build/types.log
