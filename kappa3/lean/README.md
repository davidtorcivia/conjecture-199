# Lean 4 formalisation: Conjecture 199 for connectivity three

A machine-checked proof of the case `kappa = 3` of Graffiti Conjecture 199, stated exactly as in
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean`) with one extra hypothesis:

```lean
namespace WrittenOnTheWallII.GraphConjecture199
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

theorem conjecture199_restricted (G : SimpleGraph V) (hc : G.Connected)
    (hk : vertexConnectivity G = 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian
```

`vertexConnectivity`, `largestInducedTreeSize` and `Walk.IsHamiltonian` are the library's definitions; nothing is redefined here. The general conjecture (`kappa >= 4`) is not proved.

## What is checked

- The whole argument of the paper in `../paper/`, in `K3/` (23 files, about 25,400 lines, 848 theorems).
- The two results that paper cites from the main paper are proved here as well, so nothing is taken on trust: the path-and-cycles cover theorem for connectivity at least three (`K3.Imported.path_cycles_cover`, derived from Mathlib's Tutte theorem through a matching gadget, `K3/TutteTwoFactor.lean` and `K3/CoverCounting.lean`) and the separation corollary (`K3.Imported.separation`).
- `AUDIT.txt` is the output of `#print axioms` (`K3/Audit.lean`): the main theorem and the key lemmas depend only on `propext`, `Classical.choice` and `Quot.sound`. The sources contain no `sorry`, no `axiom` declaration and no `native_decide`.
- `BUILD_REPORT.md` is the report of the final clean build, with the statement comparison.

## Reproducing

Lean `4.33.1`; formal-conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (which pins Mathlib).

```sh
git clone https://github.com/google-deepmind/formal-conjectures && cd formal-conjectures
git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53 && lake exe cache get && lake build
cd /path/to/kappa3/lean && FC=/path/to/formal-conjectures ./build_all.sh
```

`build_all.sh` deletes `build/`, compiles every file in `BUILD_ORDER.txt` in order and rewrites `AUDIT.txt`.

## Layout

| File | Content |
| --- | --- |
| `Defs`, `Forest` | Definitions; rooted induced forests and the forest inequalities |
| `TutteTwoFactor`, `CoverCounting`, `Imported` | 2-factor criterion from Tutte's theorem; the cover theorem and separation |
| `Factor`, `Closure` | The minimum 2-factor set-up; the rotation closure and its laws |
| `Budget`, `Shortfall*` | Interval inequalities and the counting theorem |
| `Lockdown`, `Transport` | Boundary classification, true-twin deletion, transport to a minimal counterexample |
| `Endgame*`, `Main` | The endgame and the main theorem |
| `Audit`, `StatementCheck` | Axiom audit; check of the final statement against the library's |

## Status

The formal proof was written with large language models under the author's direction (see the paper's disclosure) and checked by the Lean kernel. In a few places it takes a shorter route than the published paper (v1.1); the statements of the main theorem agree. It has not been reviewed by a human expert in Lean; the claim rests on the statement above being the intended one and on the build.
