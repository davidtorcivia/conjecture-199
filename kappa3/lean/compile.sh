#!/bin/sh
# Compile one Lean file of this project against a built checkout of formal-conjectures (Lean 4.33.1 + Mathlib).
# Usage: FC=/path/to/formal-conjectures ./compile.sh K3/Foo.lean   -> writes build/K3/Foo.olean
# FC must be a checkout of https://github.com/google-deepmind/formal-conjectures at commit
# 9097e2f90e66d2f6244209cb1c07f7120d17ec53 on which `lake exe cache get && lake build` has been run.
: "${FC:?set FC to the formal-conjectures checkout}"
TC="${TC:-$(cd "$FC" && lean --print-prefix)}"
HERE="$(cd "$(dirname "$0")" && pwd)"
LP="$HERE/build"
for p in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do LP="$LP:$FC/.lake/packages/$p/.lake/build/lib/lean"; done
LP="$LP:$FC/.lake/build/lib/lean:$TC/lib/lean"
f="$1"; out="$HERE/build/${f%.lean}.olean"; mkdir -p "$(dirname "$out")"
LEAN_PATH="$LP" "$TC/bin/lean" -o "$out" "$HERE/$f"
