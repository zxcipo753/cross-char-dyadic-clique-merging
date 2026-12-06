# Source from the lean directory to reuse a matching, read-only Mathlib cache.
cc_root=$(pwd -P)
cc_mathlib=${CROSS_MATHLIB:-"$HOME/.cache/lean-research/4.35.0/mathlib4"}
cc_bin=${CROSS_LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"}
cc_out=${CROSS_BUILD_DIR:-"$cc_root/.build"}
export PATH="$cc_bin:$PATH"
export LEAN_PATH="$cc_out:$cc_mathlib/.lake/build/lib/lean"
for cc_base in "$cc_mathlib/.lake/packages" "$cc_root/.lake/packages"; do
    [ -d "$cc_base" ] || continue
    for cc_pkg in "$cc_base"/*; do
        [ -d "$cc_pkg/.lake/build/lib/lean" ] || continue
        export LEAN_PATH="$LEAN_PATH:$cc_pkg/.lake/build/lib/lean"
    done
done
mkdir -p "$cc_out/tmp"
export TMPDIR="$cc_out/tmp" LEAN_NUM_THREADS=3
cc_build() { lean -o "$cc_out/$1.olean" "$1.lean"; }
