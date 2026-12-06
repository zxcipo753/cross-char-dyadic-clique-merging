#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build
CROSS_BUILD_DIR=$(mktemp -d "$(pwd -P)/.build/clean.XXXXXXXX")
export CROSS_BUILD_DIR
. ./env.sh
pinned=56a005855ea17e0b0958f73ec801ae140b0a1679
actual=$(git -C "$cc_mathlib" rev-parse HEAD)
test "$actual" = "$pinned"
modules="FifthRank SixthCube SixthMerge SixthTerminal SixthMoment SixthFlags DyadicChoice Master SharpSupport OrderedMerge OrderedEnergy ExactEnergy SharpLog LogTen GroupSharp PrimeVectors AffineCover SetAlgebra BoxFeatures SetSystems ExactFlags PrimePowers Consequences Extensions Witnesses CrossChar"
log="$cc_out/build.log"
lean --version > "$log"
rg -q 'version 4\.35\.0' "$log"
if rg -n '\b(sorry|admit|axiom|native_decide|unsafe)\b' ./*.lean; then exit 1; fi
for m in $modules; do
    cc_build "$m" >> "$log" 2>&1 || { cat "$log"; exit 1; }
done
python3 - "$log" "$cc_out/axioms.txt" <<'PY'
from pathlib import Path
import re,sys
lines=Path(sys.argv[1]).read_text().splitlines()
names=re.findall(r'^#print axioms (\S+)',Path('CrossChar.lean').read_text(),re.M)
entries={}
for line in lines:
    hit=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
    if hit:
        assert set(hit[2].split(', '))<={'propext','Classical.choice','Quot.sound'},line
        entries[hit[1]]=line
    pure=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
    if pure: entries[pure[1]]=line
assert len(names)==len(set(names)) and all(n in entries for n in names)
assert not any('error:' in s or 'sorryAx' in s for s in lines)
Path(sys.argv[2]).write_text('\n'.join([lines[0],*(entries[n] for n in names)])+'\n')
PY
for m in $modules; do
    leanchecker -v "$m" >> "$cc_out/replay.log" 2>&1 || { cat "$cc_out/replay.log"; exit 1; }
    echo "$m exit 0" >> "$cc_out/replay.log"
done
cp "$cc_out/axioms.txt" ../results/lean-axioms.txt
cp "$cc_out/replay.log" ../results/lean-replay.txt
shasum -a 256 ./*.lean lakefile.toml lake-manifest.json lean-toolchain > ../results/source-sha256.txt
echo "Clean build, axiom closures, and per-module kernel replay passed."
