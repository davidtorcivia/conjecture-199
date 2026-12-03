/- Main theorem interface: exact pinned GraphConjecture199 invariants.
We import the library invariants directly, without importing the open conjecture.
Original implementation; no copied proofs. -/
import K3.Endgame
namespace WrittenOnTheWallII.GraphConjecture199
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

-- thm:main, k3hand/sec0_intro.tex:4–6.
theorem conjecture199_connectivity_three (G : SimpleGraph V) (hc : G.Connected)
    (hk : vertexConnectivity G = 3) (ht : largestInducedTreeSize G ≤ 5) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  exact K3.traceability hc hk ht

-- The original conjecture's subtraction hypothesis, restricted to kappa = 3.
theorem conjecture199_restricted (G : SimpleGraph V) (hc : G.Connected)
    (hk : vertexConnectivity G = 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  apply conjecture199_connectivity_three G hc hk
  omega
end WrittenOnTheWallII.GraphConjecture199
