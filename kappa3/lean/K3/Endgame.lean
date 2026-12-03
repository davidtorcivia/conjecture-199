/- k3hand/sec3_endgame.tex:7–479. No copied Lean proofs.
The six steps and explicit surgery proofs are in EndgameSteps. -/
import K3.EndgameSteps
import K3.EndgameCases
namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem endgame_portals_subset (s : Setup G) (t : ℕ × ℕ) : s.portals t ⊆ s.W := by
  intro v hv
  have hvI : v ∈ s.interval t := by
    simp only [Setup.portals, List.mem_toFinset, List.mem_append, Option.mem_toList] at hv
    rcases hv with h | h
    · exact List.mem_of_mem_head? h
    · exact List.mem_of_mem_getLast? h
  exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hvI))

theorem endgame_cycle_avoids_boundary (s : Setup G) (c : List V)
    (hc : c ∈ s.cover.cycles) : c.toFinset ⊆ Finset.univ \ (s.P ∪ s.Sall) := by
  intro v hv
  have hvW : v ∉ s.W := by
    intro hw
    exact (List.nodup_append.mp s.cover.partition).2.2
      v (List.mem_toFinset.mp hw) v (List.mem_flatten.mpr ⟨c, hc, List.mem_toFinset.mp hv⟩) rfl
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact hvW (endSet_subset h)
  · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp h
    exact hvW (endgame_portals_subset s t ht)

-- Construction of D, sec1_foundations.tex:89–93; cover disjointness suffices.
theorem residual_component_exists (s : Setup G) : ∃ D, s.ResidualComponent D := by
  classical
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ s.residual
  have hpath := (s.cover.cycles_valid c hc).2.1
  obtain ⟨a, b, p, hp, _⟩ := pathList_to_walk hpath
  have hconn : ConnectedOn G c.toFinset := by
    have he : (↑c.toFinset : Set V) = {v | v ∈ p.support} := by ext v; simp [hp]
    rw [ConnectedOn, he]
    exact p.connected_induce_support
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hpath.1
  have hsub := endgame_cycle_avoids_boundary s c hc
  obtain ⟨D, hD, hvD⟩ := component_cover (Finset.univ \ (s.P ∪ s.Sall)) v
    (hsub (List.mem_toFinset.mpr hv))
  refine ⟨D, hD, c, hc, ?_⟩
  exact component_subset_of_meets hD hconn hsub
    ⟨v, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hv, hvD⟩⟩

-- The six steps of thm:e-main, sec3_endgame.tex:33–479.
-- Explicit classification argument records the architectural dependency.
theorem endgame_contradiction (s : Setup G) (hm : MinimumOrder G)
    (D H₁ : Finset V) (hD : s.ResidualComponent D)
    (hc : s.BoundaryClassification D H₁) : False := by
  classical
  have hp := endgame_step1_pairing s hm D H₁ hD hc
  obtain ⟨D₀, hmask⟩ := endgame_step2_common_mask s hm D H₁ hD hc hp
  have hint := interior_neighbors s hm D H₁ hD hc
  obtain ⟨hb, hn, hn₄⟩ := endgame_step3_boundary s hm D H₁ D₀ hD hc hp hmask hint
  have hl := endgame_step4_local s D D₀ hD hmask
  have hs := endgame_step4_singletons s hm D D₀ hD hmask hb hn₄ hl
  have hr := endgame_step4_cycles D D₀ hl hs
  obtain ⟨c, hc₁, hcD⟩ := hD.2
  have hi := endgame_step5_interiors s hm D H₁ D₀ hD hc hp hmask hr c hc₁ hcD hint
  have ho := endgame_step6_observation s D D₀ hr c (s.cover.cycles_valid c hc₁) hcD
  by_cases hall : s.allInteriorsInU D D₀ c
  · obtain ⟨j, hj, hne, hjD, y, hy, hyU, a, ha, hay⟩ :=
      EndgameCases.endgame_case6B_cycle s D D₀ hD hp hb c hc₁ hcD hi hall
    by_cases hjU : (j.toFinset ∩ s.endgameU D₀ c).Nonempty
    · obtain ⟨Lz, L₁, Lj, _, _, _, hred⟩ := EndgameCases.endgame_case6Bi s D D₀ hmask hr
        c j hc₁ hj hne hcD hjD hi hp hn ho ⟨y, hy, hyU⟩ hjU
      exact endgame_reduction_impossible s _ 2 (by omega) hred
    · rcases EndgameCases.endgame_case6Bii s D D₀ hmask hr c j hc₁ hj hne hcD hjD hi hp hn ho
        ⟨y, hy, a, ha, hay⟩ hjU with h | h
      · obtain ⟨L₁, Lj, _, _, hred⟩ := h
        exact endgame_reduction_impossible s _ 1 (by omega) hred
      · obtain ⟨Lz, L₁, Lj, _, _, _, hred⟩ := h
        exact endgame_reduction_impossible s _ 2 (by omega) hred
  · obtain ⟨Q₁, Q₂, L₁, _, _, hred⟩ :=
      EndgameCases.endgame_case6A s D D₀ hp hmask hr c hc₁ hcD hi hn ho hall
    exact endgame_reduction_impossible s _ 1 (by omega) hred

theorem no_minimum_counterexample (hm : MinimumOrder G) : False := by
  obtain ⟨s⟩ := setup_exists hm.1
  obtain ⟨D, hD⟩ := residual_component_exists s
  obtain ⟨H₁, hc⟩ := boundary_classification s hm D hD
  exact endgame_contradiction s hm D H₁ hD hc

-- Relabeling theorem. Preserves the exact two pinned numerical invariants.
theorem counterexample_on_fin (h : Counterexample G) :
    ∃ H : SimpleGraph (Fin (Fintype.card V)), Counterexample H :=
  Transport.counterexample_on_fin h

-- thm:e-main, sec3_endgame.tex:7–10; actual well-founded minimality argument.
theorem traceability (hc : G.Connected) (hk : vertexConnectivity G = 3)
    (ht : largestInducedTreeSize G ≤ 5) : Traceable G := by
  classical
  by_contra hn
  have hex : ∃ n, ∃ H : SimpleGraph (Fin n), Counterexample H :=
    ⟨Fintype.card V, counterexample_on_fin ⟨hc, hk, ht, hn⟩⟩
  obtain ⟨H, hH⟩ := Nat.find_spec hex
  apply no_minimum_counterexample (G := H)
  refine ⟨hH, ?_⟩
  intro n hn H' hH'
  have hn' : n < Nat.find hex := by simpa using hn
  exact Nat.find_min hex hn' ⟨H', hH'⟩
end K3

-- Package axiom audit.
#print axioms K3.endgame_portals_subset
#print axioms K3.endgame_cycle_avoids_boundary
#print axioms K3.residual_component_exists
#print axioms K3.endgame_contradiction
#print axioms K3.no_minimum_counterexample
#print axioms K3.counterexample_on_fin
#print axioms K3.traceability
