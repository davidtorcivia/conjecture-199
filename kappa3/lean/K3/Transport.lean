/- Relabeling for the pinned numerical invariants. -/
import K3.Defs
namespace K3.Transport
open SimpleGraph
open scoped Classical
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

noncomputable def induceIso (e : G ≃g H) (S : Set V) (T : Set W)
    (h : ∀ x, x ∈ S ↔ e x ∈ T) : G.induce S ≃g H.induce T where
  toEquiv := e.toEquiv.subtypeEquiv h
  map_rel_iff' := by intro a b; exact e.map_rel_iff

theorem connected_iff (e : G ≃g H) : G.Connected ↔ H.Connected := e.connected_iff

theorem traceable_iff (e : G ≃g H) : Traceable G ↔ Traceable H := by
  constructor
  · rintro ⟨a, b, p, hp⟩
    exact ⟨e a, e b, p.map e.toHom, hp.map e.toHom e.bijective⟩
  · rintro ⟨a, b, p, hp⟩
    exact ⟨e.symm a, e.symm b, p.map e.symm.toHom, hp.map e.symm.toHom e.symm.bijective⟩

private theorem tree_sizes_subset (e : G ≃g H) :
    {n | ∃ S : Finset V, S.card = n ∧ (G.induce (S : Set V)).IsTree} ⊆
    {n | ∃ T : Finset W, T.card = n ∧ (H.induce (T : Set W)).IsTree} := by
  rintro n ⟨S, rfl, hS⟩
  refine ⟨S.image e, Finset.card_image_of_injective S e.injective, ?_⟩
  exact (induceIso e (S : Set V) (↑(S.image e)) (by simp)).isTree_iff.mp hS

noncomputable def embeddingInduceIso (e : G ↪g H) (S : Finset V) :
    G.induce (S : Set V) ≃g H.induce (↑(S.image e) : Set W) where
  toEquiv := Equiv.ofBijective
    (fun x => ⟨e x, Finset.mem_image.mpr ⟨x, x.property, rfl⟩⟩)
    ⟨fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h)), by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨⟨x, hx⟩, rfl⟩⟩
  map_rel_iff' := by intro a b; exact e.map_rel_iff

theorem largestInducedTreeSize_le (e : G ↪g H) :
    largestInducedTreeSize G ≤ largestInducedTreeSize H := by
  apply csSup_le'
  rintro n ⟨S, rfl, hS⟩
  have ht := (embeddingInduceIso e S).isTree_iff.mp hS
  have hb := card_le_largestInducedTreeSize ht
  simpa only [Finset.card_image_of_injective S e.injective] using hb

theorem largestInducedTreeSize_eq (e : G ≃g H) :
    largestInducedTreeSize G = largestInducedTreeSize H := by
  unfold largestInducedTreeSize
  congr 1
  exact Set.Subset.antisymm (tree_sizes_subset e) (tree_sizes_subset e.symm)

private theorem cut_sizes_subset (e : G ≃g H) :
    {k | ∃ S : Finset V, S.card = k ∧
      (¬ (G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)} ⊆
    {k | ∃ T : Finset W, T.card = k ∧
      (¬ (H.induce ((T : Set W)ᶜ)).Connected ∨ T.card = Fintype.card W - 1)} := by
  rintro k ⟨S, rfl, hS⟩
  have hc := Finset.card_image_of_injective S e.injective
  refine ⟨S.image e, hc, ?_⟩
  rcases hS with hS | hS
  · left
    exact mt (induceIso e ((S : Set V)ᶜ) ((↑(S.image e) : Set W)ᶜ)
      (by simp)).connected_iff.mpr hS
  · right
    rw [hc, ← Fintype.card_congr e.toEquiv]
    exact hS

theorem vertexConnectivity_eq (e : G ≃g H) :
    vertexConnectivity G = vertexConnectivity H := by
  have hc := Fintype.card_congr e.toEquiv
  have hs := Set.Subset.antisymm (cut_sizes_subset e) (cut_sizes_subset e.symm)
  unfold vertexConnectivity
  rw [hs, hc]

theorem counterexample_iff (e : G ≃g H) : Counterexample G ↔ Counterexample H := by
  unfold Counterexample
  rw [connected_iff e, vertexConnectivity_eq e, largestInducedTreeSize_eq e, traceable_iff e]

-- Same statement as Endgame.counterexample_on_fin, in a separate namespace for integration.
theorem counterexample_on_fin (h : Counterexample G) :
    ∃ H : SimpleGraph (Fin (Fintype.card V)), Counterexample H := by
  let e := Fintype.equivFin V
  exact ⟨G.map e, (counterexample_iff (SimpleGraph.Iso.map e G)).mp h⟩
end K3.Transport

-- Package axiom audit.
#print axioms K3.Transport.connected_iff
#print axioms K3.Transport.traceable_iff
#print axioms K3.Transport.largestInducedTreeSize_le
#print axioms K3.Transport.largestInducedTreeSize_eq
#print axioms K3.Transport.vertexConnectivity_eq
#print axioms K3.Transport.counterexample_iff
#print axioms K3.Transport.counterexample_on_fin
