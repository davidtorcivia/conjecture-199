/- Degree-two and minimum-factor infrastructure for the cycle surgeries. -/
import K3.Defs
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem TwoFactor.isCycles (F : TwoFactor G) : F.graph.IsCycles := by
  intro v _
  exact F.regular v

theorem TwoFactor.neighbor_nonempty (F : TwoFactor G) (v : V) :
    (F.graph.neighborSet v).Nonempty := by
  apply Set.nonempty_of_ncard_ne_zero
  change Nat.card {w // F.graph.Adj v w} ≠ 0
  rw [F.regular]
  decide

theorem TwoFactor.exists_minimum (h : Nonempty (TwoFactor G)) :
    ∃ F : TwoFactor G, F.Minimum := by
  classical
  have hex : ∃ n : ℕ, ∃ F : TwoFactor G, F.count = n :=
    ⟨h.some.count, h.some, rfl⟩
  obtain ⟨F, hF⟩ := Nat.find_spec hex
  refine ⟨F, fun F' => ?_⟩
  rw [hF]
  exact Nat.find_min' hex ⟨F', rfl⟩

theorem TwoFactor.component_cycle (F : TwoFactor G)
    (C : F.graph.ConnectedComponent) {v : V} (hv : v ∈ C.supp) :
    ∃ p : F.graph.Walk v v, p.IsCycle ∧ p.toSubgraph.verts = C.supp := by
  exact F.isCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv
    (F.neighbor_nonempty v)

theorem TwoFactor.reachable_delete_edge (F : TwoFactor G) {v w : V}
    (h : F.graph.Adj v w) :
    (F.graph.deleteEdges {s(v, w)}).Reachable v w := by
  exact F.isCycles.reachable_deleteEdges h

-- Replace a union of old components by one cycle on exactly the same vertices.
-- The explicit adjacency description is also the interface for counting components.
theorem TwoFactor.replace_by_cycle (F : TwoFactor G) {v : V} (p : G.Walk v v)
    (hp : p.IsCycle)
    (hclosed : ∀ x ∈ p.support, ∀ y, F.graph.Adj x y → y ∈ p.support) :
    ∃ F' : TwoFactor G, ∀ x y, F'.graph.Adj x y ↔
      p.toSubgraph.Adj x y ∨ (F.graph.Adj x y ∧ x ∉ p.support) := by
  classical
  let H : SimpleGraph V := {
    Adj := fun x y => p.toSubgraph.Adj x y ∨ (F.graph.Adj x y ∧ x ∉ p.support)
    symm := ⟨by
      intro x y h
      rcases h with h | ⟨hxy, hx⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hxy.symm, fun hy => hx (hclosed y hy x hxy.symm)⟩⟩
    loopless := ⟨by
      intro x h
      rcases h with h | h
      · exact G.irrefl (p.toSubgraph.adj_sub h)
      · exact F.graph.irrefl h.1⟩ }
  have hsub : H ≤ G := by
    intro x y h
    exact h.elim p.toSubgraph.adj_sub (fun h => F.subgraph h.1)
  have hreg : ∀ x, Nat.card {y // H.Adj x y} = 2 := by
    intro x
    by_cases hx : x ∈ p.support
    · have heq : H.neighborSet x = p.toSubgraph.neighborSet x := by
        ext y
        change (_ ∨ (_ ∧ x ∉ p.support)) ↔ _
        simp [hx]
      change (H.neighborSet x).ncard = 2
      rw [heq]
      exact hp.ncard_neighborSet_toSubgraph_eq_two hx
    · have heq : H.neighborSet x = F.graph.neighborSet x := by
        ext y
        change (_ ∨ (_ ∧ x ∉ p.support)) ↔ _
        have hn : ¬ p.toSubgraph.Adj x y := fun he =>
          hx (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert he))
        simp [hx, hn]
      change (H.neighborSet x).ncard = 2
      rw [heq]
      exact F.regular x
  exact ⟨⟨H, hsub, hreg⟩, fun _ _ => Iff.rfl⟩

theorem cycle_replacement_reachable (F F' : TwoFactor G) {v : V} (p : G.Walk v v)
    (hclosed : ∀ x ∈ p.support, ∀ y, F.graph.Adj x y → y ∈ p.support)
    (hedges : ∀ x y, F'.graph.Adj x y ↔
      p.toSubgraph.Adj x y ∨ (F.graph.Adj x y ∧ x ∉ p.support)) (x y : V) :
    F'.graph.Reachable x y ↔ F.graph.Reachable x y ∨
      (x ∈ p.support ∧ y ∈ p.support) := by
  have hold : ∀ {x y}, F.graph.Reachable x y → x ∈ p.support → y ∈ p.support := by
    rintro x y ⟨w⟩ hx
    induction w with
    | nil => exact hx
    | cons he w ih => exact ih (hclosed _ hx _ he)
  have hnew : ∀ x ∈ p.support, ∀ y ∈ p.support, F'.graph.Reachable x y := by
    intro x hx y hy
    let f : p.toSubgraph.coe →g F'.graph := {
      toFun := Subtype.val
      map_rel' := fun he => (hedges _ _).mpr (Or.inl he) }
    exact (p.toSubgraph_connected.preconnected
      ⟨x, p.mem_verts_toSubgraph.mpr hx⟩ ⟨y, p.mem_verts_toSubgraph.mpr hy⟩).map f
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl .rfl
    | @cons x z y he w ih =>
      rcases (hedges x z).mp he with he | ⟨he, hx⟩
      · have hx := p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert he)
        have hz := p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert he.symm)
        exact Or.inr ⟨hx, ih.elim (fun h => hold h hz) And.right⟩
      · rcases ih with ih | ⟨hz, _⟩
        · exact Or.inl (he.reachable.trans ih)
        · exact (hx (hclosed z hz x he.symm)).elim
  · intro h
    rcases h with h | ⟨hx, hy⟩
    · obtain ⟨w⟩ := h
      induction w with
      | nil => exact .rfl
      | @cons x z y he w ih =>
        by_cases hx : x ∈ p.support
        · exact (hnew x hx z (hclosed x hx z he)).trans ih
        · exact ((hedges x z).mpr (Or.inr ⟨he, hx⟩)).reachable.trans ih
    · exact hnew x hx y hy

-- A quotient in which precisely two equivalence classes coalesce loses one class.
theorem component_count_single_merge (H K : SimpleGraph V) (a b : V)
    (hne : ¬ H.Reachable a b)
    (hr : ∀ x y, K.Reachable x y ↔ H.Reachable x y ∨
      (H.Reachable x a ∧ H.Reachable y b) ∨
      (H.Reachable x b ∧ H.Reachable y a)) :
    Nat.card K.ConnectedComponent + 1 = Nat.card H.ConnectedComponent := by
  classical
  let A := H.connectedComponentMk a
  let B := H.connectedComponentMk b
  have hAB : A ≠ B := fun h => hne (ConnectedComponent.exact h)
  let f : H.ConnectedComponent → K.ConnectedComponent :=
    ConnectedComponent.lift K.connectedComponentMk
      (fun x y p _ => ConnectedComponent.sound ((hr x y).mpr (Or.inl p.reachable)))
  have hf : ∀ C D, f C = f D ↔ C = D ∨ (C = A ∧ D = B) ∨ (C = B ∧ D = A) := by
    intro C D
    refine ConnectedComponent.ind₂ ?_ C D
    intro x y
    simpa only [f, A, B, ConnectedComponent.lift_mk, ConnectedComponent.eq] using hr x y
  have hsurj : Function.Surjective f := by
    intro C
    refine ConnectedComponent.ind ?_ C
    intro x
    exact ⟨H.connectedComponentMk x, rfl⟩
  let g : {C : H.ConnectedComponent // C ≠ B} → K.ConnectedComponent := fun C => f C
  have hg : Function.Bijective g := by
    constructor
    · intro C D he
      apply Subtype.ext
      rcases (hf C D).mp he with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (D.property h).elim
      · exact (C.property h).elim
    · intro D
      obtain ⟨C, rfl⟩ := hsurj D
      by_cases hC : C = B
      · refine ⟨⟨A, hAB⟩, ?_⟩
        exact (hf A C).mpr (Or.inr (Or.inl ⟨rfl, hC⟩))
      · exact ⟨⟨C, hC⟩, rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective g hg)
  letI := Fintype.ofFinite H.ConnectedComponent
  rw [← hcard]
  simp only [Nat.card_eq_fintype_card]
  have hc := Fintype.card_subtype_compl (fun C : H.ConnectedComponent => C = B)
  have hpos : 0 < Fintype.card H.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨B⟩
  rw [hc]
  simp only [Fintype.card_unique]
  omega

end K3

-- Package axiom audit.
#print axioms K3.TwoFactor.isCycles
#print axioms K3.TwoFactor.neighbor_nonempty
#print axioms K3.TwoFactor.exists_minimum
#print axioms K3.TwoFactor.component_cycle
#print axioms K3.TwoFactor.reachable_delete_edge
#print axioms K3.TwoFactor.replace_by_cycle
#print axioms K3.cycle_replacement_reachable
#print axioms K3.component_count_single_merge
