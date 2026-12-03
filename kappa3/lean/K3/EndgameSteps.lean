/- The six steps of k3hand/sec3_endgame.tex.
The data below record geometric conclusions, not a replacement counterexample assumption.
Cycle lists omit the repeated closing vertex in the paper's displayed sequences. -/
import K3.Lockdown
namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
noncomputable section

namespace Setup
/-- The intervals whose two portals belong to X₂. -/
def pairedIntervals (s : Setup G) (D : Finset V) : Finset (ℕ × ℕ) :=
  s.intervals.filter fun t => s.type2 t ∧ s.portals t ⊆ s.X₂ D

/-- Step 1, including the disjoint-pair decomposition used in Steps 3 and 6. -/
structure EndgamePairing (s : Setup G) (D : Finset V) : Prop where
  partner : ∀ x ∈ s.X₂ D, ∀ t, s.type2 t → x ∈ s.portals t →
    ∀ u ∈ s.portals t, u ≠ x →
      u ∈ s.X₂ D ∧ G.Adj x u ∧ mask G D x = mask G D u
  cover : s.X₂ D = (s.pairedIntervals D).biUnion s.portals
  two : ∀ t ∈ s.pairedIntervals D, (s.portals t).card = 2
  disjoint : ∀ t ∈ s.pairedIntervals D, ∀ r ∈ s.pairedIntervals D,
    t ≠ r → Disjoint (s.portals t) (s.portals r)

structure EndgameMask (s : Setup G) (D D₀ : Finset V) : Prop where
  nonempty : D₀.Nonempty
  subset : D₀ ⊆ D
  clique : Clique G (s.X₂ D)
  common : ∀ x ∈ s.X₂ D, mask G D x = D₀
  value : forestNumber G D D₀ = 2

/-- Local conclusions (i)--(iv); these do not assume D is a non-join. -/
structure EndgameLocal (G : SimpleGraph V) (D D₀ : Finset V) : Prop where
  independence : independenceNumber G D₀ ≤ 2
  cliques : ∀ K ∈ components G (D \ D₀), Clique G K ∧
    CompleteTo G K (boundary G K ∩ D₀) ∧
    Anticomplete G K (D \ (K ∪ (boundary G K ∩ D₀)))
  collars : ∀ K ∈ components G (D \ D₀), (boundary G K ∩ D₀).Nonempty ∧
    CompleteTo G (boundary G K ∩ D₀) (D₀ \ (boundary G K ∩ D₀))
  disjoint : ∀ K ∈ components G (D \ D₀), ∀ L ∈ components G (D \ D₀),
    K ≠ L → Disjoint (boundary G K ∩ D₀) (boundary G L ∩ D₀)

structure EndgameResidual (G : SimpleGraph V) (D D₀ : Finset V) : Prop where
  geometry : EndgameLocal G D D₀
  singleton : ∀ K ∈ components G (D \ D₀), K.card = 1
  independent : Independent G (D \ D₀)
  cycle_neighbor : ∀ c, CycleList G c → c.toFinset ⊆ D →
    ∀ v ∈ c, ∃ w ∈ c, w ∈ D₀ ∧ CycleEdge c v w
  cycle_edge : ∀ c, CycleList G c → c.toFinset ⊆ D →
    ∃ a ∈ D₀, ∃ b ∈ D₀, CycleEdge c a b

/-- The clique missing the selected outside cycle, Step 5. -/
def endgameU (_s : Setup G) (D₀ : Finset V) (c : List V) : Finset V :=
  (D₀ \ c.toFinset).filter fun v => ∀ w ∈ c, ¬ G.Adj v w

/-- The interior is stored as a nonempty list, retaining its order on Q₀. -/
structure EndgameInteriors (s : Setup G) (D D₀ : Finset V) (c : List V) : Prop where
  nonempty : (s.endgameU D₀ c).Nonempty
  clique : Clique G (s.endgameU D₀ c)
  intervals : ∀ t ∈ s.pairedIntervals D, ∃ x u : V, ∃ l : List V,
    s.interval t = x :: (l ++ [u]) ∧ l ≠ [] ∧ l.toFinset ⊆ D ∧
    x ∈ s.X₂ D ∧ u ∈ s.X₂ D ∧
    (∀ v, l.head? = some v → v ∈ s.endgameU D₀ c) ∧
    (∀ v, l.getLast? = some v → v ∈ s.endgameU D₀ c)

def allInteriorsInU (s : Setup G) (D D₀ : Finset V) (c : List V) : Prop :=
  ∀ t ∈ s.pairedIntervals D,
    (s.interval t).toFinset \ s.portals t ⊆ s.endgameU D₀ c
end Setup

/-- The combinatorial part of Step 1: partner closure gives a disjoint union
of two-element portal sets. -/
theorem endgame_pairing_of_partner (s : Setup G) (D : Finset V)
    (hforms : ∀ x ∈ s.X₂ D, ∃ t, s.type2 t ∧ x ∈ s.portals t)
    (hpartner : ∀ x ∈ s.X₂ D, ∀ t, s.type2 t → x ∈ s.portals t →
      ∀ u ∈ s.portals t, u ≠ x →
        u ∈ s.X₂ D ∧ G.Adj x u ∧ mask G D x = mask G D u) :
    s.EndgamePairing D := by
  refine ⟨hpartner, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨t, ht, hxt⟩ := hforms x hx
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨ht.1, ht, ?_⟩, hxt⟩
      intro u hu
      by_cases he : u = x
      · simpa [he] using hx
      · exact (hpartner x hx t ht hxt u hu he).1
    · intro hx
      obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp ht).2.2 hx
  · intro t ht
    have hl := (Finset.mem_filter.mp ht).2.1.2
    have hpos : 0 < (s.interval t).length := by omega
    have hlast : (s.interval t).length - 1 < (s.interval t).length := by omega
    have he : Ends (s.interval t) (s.interval t)[0] (s.interval t)[(s.interval t).length-1] := by
      constructor
      · simp [List.head?_eq_getElem?, hpos]
      · simp [List.getLast?_eq_getElem?, hlast]
    have hne : (s.interval t)[0] ≠ (s.interval t)[(s.interval t).length-1] := by
      intro hh
      have hh' := (List.getElem_inj ((interval_infix s t).sublist.nodup
        s.cover.path_valid.2.1)).mp hh
      omega
    simp [Setup.portals, he.1, he.2, hne]
  · intro t ht r hr hne
    exact (intervals_disjoint s (Finset.mem_filter.mp ht).1
      (Finset.mem_filter.mp hr).1 hne).mono
      (fun _ hx => List.mem_toFinset.mpr (portal_mem_interval s hx))
      (fun _ hx => List.mem_toFinset.mpr (portal_mem_interval s hx))

/-- Equal nonempty D-masks transfer X₂ membership to an opposite portal. -/
theorem endgame_partner_mem (s : Setup G) (D : Finset V)
    (hD : s.ResidualComponent D) {x u : V} (hx : x ∈ s.X₂ D)
    {t : ℕ × ℕ} (ht : t ∈ s.intervals) (hu : u ∈ s.portals t)
    (he : mask G D x = mask G D u) : u ∈ s.X₂ D := by
  obtain ⟨hxB,hxval⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,_,d,hd,hxd⟩ := Finset.mem_filter.mp hxB
  have hdu : d ∈ mask G D u := he ▸ Finset.mem_filter.mpr ⟨hd,hxd⟩
  have huD : u ∉ D := by
    intro huD
    exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hD.1).2.1 huD)).2
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,ht,hu⟩))
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,huD,d,hd,(Finset.mem_filter.mp hdu).2⟩, ?_⟩
  simpa only [attachment, ← he] using hxval

/-- Assembly of Step 2 from the cross-portal induced-tree exclusions. -/
theorem endgame_mask_of_pairwise (s : Setup G) (D : Finset V)
    (hne : (s.X₂ D).Nonempty)
    (hvalue : ∀ x ∈ s.X₂ D, attachment G D x = 2)
    (hpair : ∀ x ∈ s.X₂ D, ∀ y ∈ s.X₂ D, x ≠ y →
      G.Adj x y ∧ mask G D x = mask G D y) :
    ∃ D₀, s.EndgameMask D D₀ := by
  obtain ⟨x,hx⟩ := hne
  refine ⟨mask G D x, ?_⟩
  have hnon : (mask G D x).Nonempty := by
    obtain ⟨_,_,d,hd,he⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
    exact ⟨d,Finset.mem_filter.mpr ⟨hd,he⟩⟩
  refine ⟨hnon,Finset.filter_subset _ _,fun a ha b hb hn => (hpair a ha b hb hn).1, ?_, hvalue x hx⟩
  intro y hy
  by_cases he : y = x
  · subst y; rfl
  · exact (hpair y hy x hx he).2

-- Local forest witnesses reuse the attachment argument from Lockdown, with
-- their root and support retained for the pendant interior vertex.
private theorem endgame_residual_anticomplete (s : Setup G) {D : Finset V}
    (hD : s.ResidualComponent D) : Anticomplete G D s.P := by
  have hd := (Finset.mem_filter.mp hD.1).2.1
  refine ⟨Finset.disjoint_left.mpr (fun x hx hp => ?_), ?_⟩
  · have := hd hx
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at this
    exact this.2.1 hp
  · intro d hdm p hp he
    have hdp : d ∉ s.P := by
      have := hd hdm
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at this
      exact this.2.1
    have hbd : d ∈ boundary G s.P := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hdp, p, hp, he⟩
    have hds := (endpoint_confinement s).2.2.2.1 hbd
    exact (Finset.mem_sdiff.mp (hd hdm)).2 hds

private theorem endgame_residual_boundary (s : Setup G) {D : Finset V}
    (hD : s.ResidualComponent D) : boundary G D ⊆ s.Sall := by
  intro x hx
  obtain ⟨_, hxD, d, hd, he⟩ := Finset.mem_filter.mp hx
  have hxP : x ∉ s.P := fun hp => (endgame_residual_anticomplete s hD).2 d hd x hp he.symm
  by_contra hn
  apply hxD
  exact (Finset.mem_filter.mp hD.1).2.2.2 d hd x
    (by simp [hxP, hn]) he.symm


private theorem endgame_rooted_family_tree (A : Finset (Finset V)) (x : V)
    (hx : ∀ H ∈ A, x ∉ H)
    (hanti : ∀ H ∈ A, ∀ K ∈ A, H ≠ K → Anticomplete G H K) :
    ∃ T, TreeOn G T ∧ T.card = 1 + ∑ H ∈ A, attachment G H x ∧
      x ∈ T ∧ T ⊆ insert x (A.biUnion id) := by
  let E := fun H => optimalForest G H (mask G H x)
  have hs H := optimalForest_spec (G := G) H (mask G H x)
  have hdis : ∀ H ∈ A, Disjoint {x} (E H) := by
    intro H hH
    simpa using fun he => hx H hH ((hs H).1 he)
  have hp : ∀ H ∈ A, ∀ K ∈ A, H ≠ K → Anticomplete G (E H) (E K) := by
    intro H hH K hK hn
    exact ⟨(hanti H hH K hK hn).1.mono (hs H).1 (hs K).1,
      fun a ha b hb => (hanti H hH K hK hn).2 a ((hs H).1 ha) b ((hs K).1 hb)⟩
  have hc : ∀ H ∈ A, ∀ K ∈ components G (E H),
      ((K.product {x}).filter fun xy => G.Adj xy.1 xy.2).card = 1 := by
    intro H _ K hK
    have hKH := ((Finset.mem_filter.mp hK).2.1).trans (hs H).1
    have he : ((K.product {x}).filter fun xy => G.Adj xy.1 xy.2) =
        (K ∩ mask G H x).product {x} := by
      ext ⟨a,b⟩
      simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_inter, mask]
      constructor
      · rintro ⟨⟨ha, rfl⟩, hadj⟩
        exact ⟨⟨ha, hKH ha, hadj.symm⟩, rfl⟩
      · rintro ⟨⟨ha, _, hadj⟩, rfl⟩
        exact ⟨⟨ha, rfl⟩, hadj.symm⟩
    rw [he, Finset.product_eq_sprod, Finset.card_product, (hs H).2.1.2 K hK]
    simp
  have ht := backbone_attachment {x} (A.image E) (singleton_tree x)
    (by intro F hF; obtain ⟨H,hH,rfl⟩ := Finset.mem_image.mp hF; exact hdis H hH)
    (by intro F hF F' hF' hn
        obtain ⟨H,hH,rfl⟩ := Finset.mem_image.mp hF
        obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hF'
        exact hp H hH K hK (fun he => hn (congrArg E he)))
    (by intro F hF; obtain ⟨H,_,rfl⟩ := Finset.mem_image.mp hF; exact (hs H).2.1.1)
    (by intro F hF; obtain ⟨H,hH,rfl⟩ := Finset.mem_image.mp hF; exact hc H hH)
  have he : (A.image E).biUnion id = A.biUnion E := by ext v; simp
  rw [he] at ht
  refine ⟨{x} ∪ A.biUnion E, ht, ?_, by simp, ?_⟩
  · rw [Finset.card_union_of_disjoint, Finset.card_biUnion]
    · simp only [Finset.card_singleton]
      congr 1
      exact Finset.sum_congr rfl (fun H _ => (hs H).2.2)
    · intro H hH K hK hn
      exact (hp H hH K hK hn).1
    · apply Finset.disjoint_left.mpr
      intro v hv hu
      obtain ⟨H,hH,hvH⟩ := Finset.mem_biUnion.mp hu
      exact Finset.disjoint_left.mp (hdis H hH) hv hvH
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hv))
    · obtain ⟨H, hH, hv⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨H, hH, (hs H).1 hv⟩)

private theorem endgame_residual_root_tree (s : Setup G) {D : Finset V}
    (hD : s.ResidualComponent D) {x : V} (hx : x ∈ boundary G D) :
    ∃ T, TreeOn G T ∧ T.card = 1 + attachment G D x + s.F x ∧
      x ∈ T ∧ T ⊆ insert x (D ∪ s.P) ∧
      (∀ H ∈ s.Hs, mask G H x = ∅ → Anticomplete G T H) := by
  have hxs := endgame_residual_boundary s hD hx
  have hxD := (Finset.mem_filter.mp hx).2.1
  have hxP : x ∉ s.P := by
    obtain ⟨_, _, d, hd, he⟩ := Finset.mem_filter.mp hx
    exact fun hp => (endgame_residual_anticomplete s hD).2 d hd x hp he.symm
  have hdH : ∀ H ∈ s.Hs, Anticomplete G D H := by
    intro H hH
    have hHP := (Finset.mem_filter.mp hH).2.1
    exact ⟨(endgame_residual_anticomplete s hD).1.mono_right hHP,
      fun d hd y hy => (endgame_residual_anticomplete s hD).2 d hd y (hHP hy)⟩
  have hDH : ∀ H ∈ s.Hs, D ≠ H := by
    intro H hH he
    obtain ⟨d, hd⟩ := component_nonempty hD.1
    exact Finset.disjoint_left.mp (hdH H hH).1 hd (he ▸ hd)
  have ha : ∀ H ∈ insert D (s.support x), ∀ K ∈ insert D (s.support x),
      H ≠ K → Anticomplete G H K := by
    intro H hH K hK hn
    rcases Finset.mem_insert.mp hH with hHD | hH
    · subst H
      rcases Finset.mem_insert.mp hK with hKD | hK
      · exact (hn hKD.symm).elim
      · exact hdH K (Finset.mem_filter.mp hK).1
    · rcases Finset.mem_insert.mp hK with hKD | hK
      · subst K
        have hh := hdH H (Finset.mem_filter.mp hH).1
        exact ⟨hh.1.symm, fun a ha b hb he => hh.2 b hb a ha he.symm⟩
      · exact components_anticomplete (Finset.mem_filter.mp hH).1 (Finset.mem_filter.mp hK).1 hn
  obtain ⟨T, ht, hc, hxT, hsub⟩ := endgame_rooted_family_tree (insert D (s.support x)) x
    (by intro H hH; rcases Finset.mem_insert.mp hH with rfl | hH
        · exact hxD
        · exact fun hh => hxP ((Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2.1 hh)) ha
  have hdS : D ∉ s.support x := fun hh => hDH D (Finset.mem_filter.mp hh).1 rfl
  have hsum : (∑ H ∈ s.support x, attachment G H x) = s.F x := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro H hH hn
    have he : mask G H x = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun hm => hn (Finset.mem_filter.mpr ⟨hH, hm⟩))
    simp only [attachment, he, forest_empty_mask]
  refine ⟨T, ht, ?_, hxT, ?_, ?_⟩
  · rw [Finset.sum_insert hdS, hsum] at hc
    omega
  · intro y hy
    rcases Finset.mem_insert.mp (hsub hy) with rfl | hy
    · simp
    · obtain ⟨K, hK, hyK⟩ := Finset.mem_biUnion.mp hy
      rcases Finset.mem_insert.mp hK with rfl | hK
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hyK)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          ((Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).2.1 hyK))
  · intro H hH hmiss
    have hm : ∀ K ∈ insert D (s.support x), Anticomplete G K H := by
      intro K hK
      rcases Finset.mem_insert.mp hK with rfl | hK
      · exact hdH H hH
      · apply components_anticomplete (Finset.mem_filter.mp hK).1 hH
        intro he
        subst K
        have := (Finset.mem_filter.mp hK).2
        simpa [hmiss] using this
    have hroot : ∀ y ∈ H, ¬ G.Adj x y := by
      intro y hy he
      have hh : y ∈ mask G H x := Finset.mem_filter.mpr ⟨hy, he⟩
      simpa [hmiss] using hh
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro y hy hyH
      rcases Finset.mem_insert.mp (hsub hy) with rfl | hy
      · exact hxP ((Finset.mem_filter.mp hH).2.1 hyH)
      · obtain ⟨K,hK,hy⟩ := Finset.mem_biUnion.mp hy
        exact Finset.disjoint_left.mp (hm K hK).1 hy hyH
    · intro y hy z hz
      rcases Finset.mem_insert.mp (hsub hy) with rfl | hy
      · exact hroot z hz
      · obtain ⟨K,hK,hy⟩ := Finset.mem_biUnion.mp hy
        exact (hm K hK).2 y hy z hz


private theorem endgame_separated_tree_bound (s : Setup G) {S T : Finset V}
    (hs : TreeOn G S) (ht : TreeOn G T) (ha : Anticomplete G S T) :
    (S.card + 1) / 2 + (T.card + 1) / 2 + 1 ≤ 5 := by
  have hnS : S.Nonempty := by obtain ⟨x,hx⟩ := hs.connected.nonempty; exact ⟨x,hx⟩
  have hnT : T.Nonempty := by obtain ⟨x,hx⟩ := ht.connected.nonempty; exact ⟨x,hx⟩
  obtain ⟨⟨x,y⟩, hxy, hmin⟩ := Finset.exists_min_image (S.product T)
    (fun p => G.dist p.1 p.2) (hnS.product hnT)
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  have hdist := s.bad.1.one_lt_dist_of_ne_of_not_adj
    (show x ≠ y from fun he => Finset.disjoint_left.mp ha.1 hx (he.symm ▸ hy)) (ha.2 x hx y hy)
  have hh := tree_separation s.bad.1 S T hs ht ha (G.dist x y)
    ⟨x,hx,y,hy,rfl⟩ (fun a ha b hb => hmin (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩))
  have hb := s.bad.2.2.1
  omega

private theorem endgame_treeNumber_witness (H : Finset V) (hn : H.Nonempty) :
    ∃ T ⊆ H, TreeOn G T ∧ T.card = treeNumber G H := by
  let J := G.induce (H : Set V)
  obtain ⟨x,hx⟩ := hn
  let x' : ↥(H : Set V) := ⟨x,hx⟩
  have hh := Nat.sSup_mem (s := {n | ∃ U : Finset ↥(H : Set V), U.card = n ∧ TreeOn J U})
    ⟨1, {x'}, by simp, singleton_tree x'⟩
    ⟨Fintype.card ↥(H : Set V), by rintro n ⟨U,rfl,_⟩; exact Finset.card_le_univ U⟩
  obtain ⟨U, hcard, ht⟩ := hh
  refine ⟨U.image Subtype.val, ?_, ?_, ?_⟩
  · intro y hy; obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy; exact z.property
  · exact (Transport.embeddingInduceIso (SimpleGraph.Embedding.induce (G := G) (H : Set V)) U).isTree_iff.mp ht
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hcard


-- Attach an optimal forest when the backbone has only one contact root.
private theorem endgame_attach (B H : Finset V) (x : V)
    (hB : TreeOn G B) (hx : x ∈ B) (hd : Disjoint B H)
    (hc : ∀ b ∈ B, ∀ h ∈ H, G.Adj b h → b = x) :
    ∃ T, TreeOn G T ∧ T.card = B.card + attachment G H x ∧
      B ⊆ T ∧ T ⊆ B ∪ H := by
  let E := optimalForest G H (mask G H x)
  have hE := optimalForest_spec (G := G) H (mask G H x)
  have hdis := hd.mono_right hE.1
  have ht := backbone_attachment B {E} hB
    (by intro F hF; obtain rfl := Finset.mem_singleton.mp hF; exact hdis)
    (by intro F hF F' hF' hn
        exact (hn ((Finset.mem_singleton.mp hF).trans (Finset.mem_singleton.mp hF').symm)).elim)
    (by intro F hF; obtain rfl := Finset.mem_singleton.mp hF; exact hE.2.1.1)
    (by
      intro F hF K hK
      obtain rfl := Finset.mem_singleton.mp hF
      have hKH := ((Finset.mem_filter.mp hK).2.1).trans hE.1
      have he : ((K.product B).filter fun ab => G.Adj ab.1 ab.2) =
          (K ∩ mask G H x).product {x} := by
        ext ⟨a,b⟩
        simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_inter,
          Finset.mem_singleton, mask]
        constructor
        · rintro ⟨⟨ha,hb⟩,hab⟩
          obtain rfl := hc b hb a (hKH ha) hab.symm
          exact ⟨⟨ha,hKH ha,hab.symm⟩,rfl⟩
        · rintro ⟨⟨ha,_,hab⟩,rfl⟩
          exact ⟨⟨ha,hx⟩,hab.symm⟩
      rw [he,Finset.product_eq_sprod,Finset.card_product,hE.2.1.2 K hK]
      simp)
  refine ⟨B ∪ E, by simpa using ht, ?_, Finset.subset_union_left, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis,hE.2.2]
    rfl
  · exact Finset.union_subset_union Finset.Subset.rfl hE.1

private theorem endgame_pair_edge_count (P H E B : Finset V) (w u : V)
    (hHP : H ⊆ P) (hEH : E ⊆ H) (hw : w ∈ B) (hu : u ∈ B)
    (hint : Anticomplete G (B \ {w, u}) P)
    (hm : Disjoint (mask G P w) (mask G P u))
    (hf : RootedForest G (mask G H w ∪ mask G H u) E)
    (K : Finset V) (hK : K ∈ components G E) :
    ((K.product B).filter fun xy => G.Adj xy.1 xy.2).card = 1 := by
  have hKH := ((Finset.mem_filter.mp hK).2.1).trans hEH
  have contact : ∀ a ∈ K, ∀ b ∈ B, G.Adj a b → b = w ∨ b = u := by
    intro a ha b hb he
    by_contra hn
    have hb' : b ∈ B \ {w, u} := by simp only [Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]; tauto
    exact hint.2 b hb' a (hHP (hKH ha)) he.symm
  have unique : ∀ a ∈ K, ∀ b ∈ B, ∀ c ∈ B,
      G.Adj a b → G.Adj a c → b = c := by
    intro a ha b hb c hc hab hac
    rcases contact a ha b hb hab with rfl | rfl <;>
      rcases contact a ha c hc hac with rfl | rfl
    · rfl
    · exact (Finset.disjoint_left.mp hm
        (Finset.mem_filter.mpr ⟨hHP (hKH ha), hab.symm⟩)
        (Finset.mem_filter.mpr ⟨hHP (hKH ha), hac.symm⟩)).elim
    · exact (Finset.disjoint_left.mp hm
        (Finset.mem_filter.mpr ⟨hHP (hKH ha), hac.symm⟩)
        (Finset.mem_filter.mpr ⟨hHP (hKH ha), hab.symm⟩)).elim
    · rfl
  rw [← hf.2 K hK, Finset.product_eq_sprod]
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    refine Finset.mem_inter.mpr ⟨ha, ?_⟩
    rcases contact p.1 ha p.2 hb he with hh | hh
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hKH ha, hh ▸ he.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hKH ha, hh ▸ he.symm⟩)
  · intro p hp q hq heq
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨hq, he'⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, hc⟩ := Finset.mem_product.mp hq
    exact Prod.ext heq (unique p.1 ha p.2 hb q.2 hc he (heq.symm ▸ he'))
  · intro a ha
    obtain ⟨ha, hm⟩ := Finset.mem_inter.mp ha
    rcases Finset.mem_union.mp hm with hm | hm
    · exact ⟨(a, w), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hw⟩, (Finset.mem_filter.mp hm).2.symm⟩, rfl⟩
    · exact ⟨(a, u), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hu⟩, (Finset.mem_filter.mp hm).2.symm⟩, rfl⟩

private theorem endgame_attach_family (A : Finset (Finset V)) (B : Finset V) (x : V)
    (hB : TreeOn G B) (hx : x ∈ B)
    (hd : ∀ H ∈ A, Disjoint B H)
    (ha : ∀ H ∈ A, ∀ K ∈ A, H ≠ K → Anticomplete G H K)
    (hc : ∀ H ∈ A, ∀ b ∈ B, ∀ h ∈ H, G.Adj b h → b = x) :
    ∃ T, TreeOn G T ∧ T.card = B.card + ∑ H ∈ A, attachment G H x ∧
      B ⊆ T ∧ T ⊆ B ∪ A.biUnion id := by
  induction A using Finset.induction_on with
  | empty => exact ⟨B,hB,by simp,Finset.Subset.rfl,by simp⟩
  | @insert H A hn ih =>
    obtain ⟨T,hT,hTc,hBT,hTsub⟩ := ih
      (fun K hK => hd K (Finset.mem_insert_of_mem hK))
      (fun K hK L hL => ha K (Finset.mem_insert_of_mem hK) L (Finset.mem_insert_of_mem hL))
      (fun K hK => hc K (Finset.mem_insert_of_mem hK))
    have hTH : Disjoint T H := by
      apply Finset.disjoint_left.mpr
      intro v hv hvH
      rcases Finset.mem_union.mp (hTsub hv) with hv | hv
      · exact Finset.disjoint_left.mp (hd H (by simp)) hv hvH
      · obtain ⟨K,hK,hv⟩ := Finset.mem_biUnion.mp hv
        exact Finset.disjoint_left.mp
          (ha K (by simp [hK]) H (by simp) (fun he => hn (he ▸ hK))).1 hv hvH
    obtain ⟨U,hU,hUc,hTU,hUsub⟩ := endgame_attach T H x hT (hBT hx) hTH (by
      intro b hb h hh he
      rcases Finset.mem_union.mp (hTsub hb) with hb | hb
      · exact hc H (by simp) b hb h hh he
      · obtain ⟨K,hK,hb⟩ := Finset.mem_biUnion.mp hb
        exact ((ha K (by simp [hK]) H (by simp) (fun he => hn (he ▸ hK))).2 b hb h hh he).elim)
    refine ⟨U,hU,?_,hBT.trans hTU,?_⟩
    · rw [hUc,hTc,Finset.sum_insert hn]; omega
    · intro v hv
      rcases Finset.mem_union.mp (hUsub hv) with hv | hv
      · rcases Finset.mem_union.mp (hTsub hv) with hv | hv
        · exact Finset.mem_union_left _ hv
        · obtain ⟨K,hK,hv⟩ := Finset.mem_biUnion.mp hv
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K,by simp [hK],hv⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨H,by simp,hv⟩)

private theorem endgame_support_sum (s : Setup G) (x : V) :
    (∑ H ∈ s.support x, attachment G H x) = s.F x := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro H hH hn
  have he : mask G H x = ∅ := Finset.not_nonempty_iff_eq_empty.mp
    (fun hm => hn (Finset.mem_filter.mpr ⟨hH,hm⟩))
  simp [attachment,he,forest_empty_mask]

-- Each classified portal has one supporting component. Distinct portals have
-- distinct supports, including the possible exceptional component.
private theorem endgame_classified_support (s : Setup G) (D H₁ : Finset V)
    (hc : s.BoundaryClassification D H₁) {x : V} (hx : x ∈ s.X₂ D) :
    ∃ H ∈ s.Hs, mask G s.P x = mask G H x ∧
      ((H = H₁ ∧ attachment G H x = 2) ∨
       (H ≠ H₁ ∧ attachment G H x = 1 ∧ mask G s.P x = H)) := by
  have hf := (hc.2.2.2.2.2.2.2.1 x hx).2.2
  by_cases hn : (mask G H₁ x).Nonempty
  · have hh := if_pos hn ▸ hf
    exact ⟨H₁,hc.2.1,hh.2.2.1,Or.inl ⟨rfl,hh.1⟩⟩
  · obtain ⟨hF,K,hK,hcl,hm⟩ := if_neg hn ▸ hf
    have hKP := (Finset.mem_filter.mp hK).2.1
    have hfull : mask G K x = K := by
      ext k
      simp only [mask,Finset.mem_filter]
      constructor
      · exact And.left
      · intro hk
        exact ⟨hk,(Finset.mem_filter.mp (hm.symm ▸ hk)).2⟩
    have hne : K ≠ H₁ := by
      intro he
      rw [he] at hfull hK
      exact hn (hfull.symm ▸ component_nonempty hK)
    have hv : attachment G K x = 1 := by
      exact (forest_value_one_iff K (mask G K x) (Finset.mem_filter.mp hK).2.2.1
        (hfull.symm ▸ component_nonempty hK) (Finset.filter_subset _ _)).mpr ⟨hcl,hfull⟩
    exact ⟨K,hK,hm.trans hfull.symm,Or.inr ⟨hne,hv,hm⟩⟩

private theorem endgame_supports_distinct (s : Setup G) (D H₁ : Finset V)
    (hc : s.BoundaryClassification D H₁) {x y : V}
    (hx : x ∈ s.X₂ D) (hy : y ∈ s.X₂ D) (hne : x ≠ y)
    {H K : Finset V}
    (hxH : (H = H₁ ∧ attachment G H x = 2) ∨
       (H ≠ H₁ ∧ attachment G H x = 1 ∧ mask G s.P x = H))
    (hyK : (K = H₁ ∧ attachment G K y = 2) ∨
       (K ≠ H₁ ∧ attachment G K y = 1 ∧ mask G s.P y = K)) : H ≠ K := by
  intro he
  subst K
  rcases hxH with ⟨rfl,hfx⟩ | ⟨hn,hfx,hmx⟩
  · rcases hyK with ⟨_,hfy⟩ | ⟨hn,_,_⟩
    · apply hne
      apply hc.2.2.2.2.2.2.2.2.1 x hx y hy
      all_goals
        apply Finset.nonempty_iff_ne_empty.mpr
        intro hh
        simp [attachment,hh,forest_empty_mask] at *
    · exact hn rfl
  · rcases hyK with ⟨he,_⟩ | ⟨_,_,hmy⟩
    · exact hn he
    · exact hne (boundary_portal_injective s D
        (fun z hz => (hc.2.2.2.2.2.2.2.1 z hz).1) x hx y hy (hmx.trans hmy.symm))

-- A three-vertex (or longer) tree through two classified roots in D
-- acquires enough private P-attachments to violate the tree bound.
private theorem endgame_two_root_tree_impossible (s : Setup G) (D H₁ : Finset V)
    (hD : s.ResidualComponent D) (hc : s.BoundaryClassification D H₁)
    {x y : V} (hx : x ∈ s.X₂ D) (hy : y ∈ s.X₂ D) (hne : x ≠ y)
    {B : Finset V} (hB : TreeOn G B) (hxB : x ∈ B) (hyB : y ∈ B)
    (hBD : B ⊆ insert x (insert y D)) (hcard : 3 ≤ B.card) : False := by
  obtain ⟨H,hH,hmx,hvx⟩ := endgame_classified_support s D H₁ hc hx
  obtain ⟨K,hK,hmy,hvy⟩ := endgame_classified_support s D H₁ hc hy
  have hHK := endgame_supports_distinct s D H₁ hc hx hy hne hvx hvy
  have hanti := components_anticomplete hH hK hHK
  have hHP := (Finset.mem_filter.mp hH).2.1
  have hKP := (Finset.mem_filter.mp hK).2.1
  have hDP := endgame_residual_anticomplete s hD
  have outside {z : V} (hz : z ∈ s.X₂ D) : z ∉ s.P := by
    obtain ⟨_,_,d,hd,he⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
    exact fun hzP => hDP.2 d hd z hzP he.symm
  have hBP : Disjoint B s.P := by
    apply Finset.disjoint_left.mpr
    intro z hz hzP
    rcases Finset.mem_insert.mp (hBD hz) with rfl | hz
    · exact outside hx hzP
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact outside hy hzP
    · exact Finset.disjoint_left.mp hDP.1 hz hzP
  have miss {a : V} {L M : Finset V} (hLP : L ⊆ s.P)
      (hm : mask G s.P a = mask G M a) (hd : Disjoint L M) :
      ∀ l ∈ L, ¬ G.Adj a l := by
    intro l hl he
    have hh : l ∈ mask G M a := hm ▸ Finset.mem_filter.mpr ⟨hLP hl,he⟩
    exact Finset.disjoint_left.mp hd hl (Finset.mem_filter.mp hh).1
  have hxK := miss hKP hmx hanti.1.symm
  have hyH := miss hHP hmy hanti.1
  obtain ⟨T,hT,hTc,hBT,hTsub⟩ := endgame_attach B H x hB hxB (hBP.mono_right hHP) (by
    intro b hb h hh he
    rcases Finset.mem_insert.mp (hBD hb) with rfl | hb
    · rfl
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hyH h hh he).elim
    · exact (hDP.2 b hb h (hHP hh) he).elim)
  have hTK : Disjoint T K := by
    apply Finset.disjoint_left.mpr
    intro z hz hzK
    rcases Finset.mem_union.mp (hTsub hz) with hz | hz
    · exact Finset.disjoint_left.mp hBP hz (hKP hzK)
    · exact Finset.disjoint_left.mp hanti.1 hz hzK
  obtain ⟨U,hU,hUc,hTU,hUsub⟩ := endgame_attach T K y hT (hBT hyB) hTK (by
    intro b hb k hk he
    rcases Finset.mem_union.mp (hTsub hb) with hb | hb
    · rcases Finset.mem_insert.mp (hBD hb) with rfl | hb
      · exact (hxK k hk he).elim
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rfl
      · exact (hDP.2 b hb k (hKP hk) he).elim
    · exact (hanti.2 b hb k hk he).elim)
  have hbound := (card_le_largestInducedTreeSize hU).trans s.bad.2.2.1
  rcases hvx with ⟨hHH,hvalx⟩ | ⟨hHH,hvalx,_⟩
  · rcases hvy with ⟨hKH,hvaly⟩ | ⟨hKH,hvaly,_⟩ <;> omega
  · rcases hvy with ⟨hKH,hvaly⟩ | ⟨hKH,hvaly,_⟩
    · omega
    obtain ⟨T₄,h₄sub,h₄,h₄card⟩ := endgame_treeNumber_witness H₁ (component_nonempty hc.2.1)
    have haH := components_anticomplete hH hc.2.1 hHH
    have haK := components_anticomplete hK hc.2.1 hKH
    have hxH₁ := miss (Finset.mem_filter.mp hc.2.1).2.1 hmx haH.1.symm
    have hyH₁ := miss (Finset.mem_filter.mp hc.2.1).2.1 hmy haK.1.symm
    have haB : Anticomplete G B H₁ := by
      refine ⟨hBP.mono_right (Finset.mem_filter.mp hc.2.1).2.1,?_⟩
      intro b hb a ha he
      rcases Finset.mem_insert.mp (hBD hb) with rfl | hb
      · exact hxH₁ a ha he
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hyH₁ a ha he
      · exact hDP.2 b hb a ((Finset.mem_filter.mp hc.2.1).2.1 ha) he
    have haU : Anticomplete G U H₁ := by
      refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
      · intro z hz hzH
        rcases Finset.mem_union.mp (hUsub hz) with hz | hz
        · rcases Finset.mem_union.mp (hTsub hz) with hz | hz
          · exact Finset.disjoint_left.mp haB.1 hz hzH
          · exact Finset.disjoint_left.mp haH.1 hz hzH
        · exact Finset.disjoint_left.mp haK.1 hz hzH
      · intro z hz a ha
        rcases Finset.mem_union.mp (hUsub hz) with hz | hz
        · rcases Finset.mem_union.mp (hTsub hz) with hz | hz
          · exact haB.2 z hz a ha
          · exact haH.2 z hz a ha
        · exact haK.2 z hz a ha
    have hh := endgame_separated_tree_bound s hU h₄
      ⟨haU.1.mono_right h₄sub,fun z hz a ha => haU.2 z hz a (h₄sub ha)⟩
    rw [hc.2.2.2.1] at h₄card
    omega

private theorem endgame_connected_insert {D : Finset V} (hc : ConnectedOn G D)
    {x d : V} (hd : d ∈ D) (he : G.Adj d x) : ConnectedOn G (insert x D) := by
  have hh := connected_induce_union hc.preconnected
    (singleton_tree (G := G) x).connected.preconnected hd (by simp) he
  have heq : (D : Set V) ∪ (({x} : Finset V) : Set V) =
      ((insert x D : Finset V) : Set V) := by ext z; simp [or_comm]
  rw [heq] at hh
  exact hh

private theorem endgame_shortest_tree {I : Finset V} (hc : ConnectedOn G I)
    {x y : V} (hx : x ∈ I) (hy : y ∈ I) (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    ∃ B, TreeOn G B ∧ B ⊆ I ∧ x ∈ B ∧ y ∈ B ∧ 3 ≤ B.card := by
  let e := SimpleGraph.Embedding.induce (G := G) (I : Set V)
  obtain ⟨p,hp,hd⟩ := hc.exists_path_of_dist ⟨x,hx⟩ ⟨y,hy⟩
  let B := p.support.toFinset.image Subtype.val
  have hdist := hc.one_lt_dist_of_ne_of_not_adj
    (show (⟨x,hx⟩ : ↥(I : Set V)) ≠ ⟨y,hy⟩ from fun he => hne (congrArg Subtype.val he)) hxy
  refine ⟨B,(Transport.embeddingInduceIso e p.support.toFinset).isTree_iff.mp
    (p.induce_support_isTree_of_length_eq_dist hd),?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    exact a.property
  · exact Finset.mem_image.mpr ⟨⟨x,hx⟩,List.mem_toFinset.mpr p.start_mem_support,rfl⟩
  · exact Finset.mem_image.mpr ⟨⟨y,hy⟩,List.mem_toFinset.mpr p.end_mem_support,rfl⟩
  · dsimp [B]
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support,hd]
    omega

/-- The shortest D-bridge and private attachments force every two classified
portals to be adjacent and to have identical D-masks. -/
theorem endgame_classified_pair (s : Setup G) (D H₁ : Finset V)
    (hD : s.ResidualComponent D) (hc : s.BoundaryClassification D H₁)
    {x y : V} (hx : x ∈ s.X₂ D) (hy : y ∈ s.X₂ D) (hne : x ≠ y) :
    G.Adj x y ∧ mask G D x = mask G D y := by
  obtain ⟨_,hxD,dx,hdx,hxd⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
  obtain ⟨_,hyD,dy,hdy,hyd⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hy).1
  have hxy : G.Adj x y := by
    by_contra hn
    have hconn := endgame_connected_insert
      (endgame_connected_insert (Finset.mem_filter.mp hD.1).2.2.1 hdy hyd.symm)
      (Finset.mem_insert_of_mem hdx) hxd.symm
    obtain ⟨B,hB,hsub,hxB,hyB,hcard⟩ := endgame_shortest_tree hconn
      (by simp) (by simp) hne hn
    exact endgame_two_root_tree_impossible s D H₁ hD hc hx hy hne hB hxB hyB hsub hcard
  refine ⟨hxy,?_⟩
  have inclusion {a b : V} (ha : a ∈ s.X₂ D) (hb : b ∈ s.X₂ D)
      (hab : G.Adj a b) (haD : a ∉ D) (hbD : b ∉ D) : mask G D a ⊆ mask G D b := by
    intro d hd
    have hdD := (Finset.mem_filter.mp hd).1
    have had := (Finset.mem_filter.mp hd).2
    by_contra hn
    have hbd : ¬ G.Adj b d := fun he => hn (Finset.mem_filter.mpr ⟨hdD,he⟩)
    have hda : d ≠ a := fun he => haD (he ▸ hdD)
    have hdb : d ≠ b := fun he => hbD (he ▸ hdD)
    have ht : TreeOn G {d,a,b} := (edge_tree hab).induce_insert_of_unique_adj
      (by simp [hda,hdb]) (by simp) had.symm (by
        intro z hz hdz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · rfl
        · exact (hbd ((Finset.mem_singleton.mp hz) ▸ hdz.symm)).elim)
    exact endgame_two_root_tree_impossible s D H₁ hD hc ha hb hab.ne ht
      (by simp) (by simp) (by intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz ⊢; aesop)
      (by simp [hda,hdb,hab.ne])
  exact Finset.Subset.antisymm (inclusion hx hy hxy hxD hyD)
    (inclusion hy hx hxy.symm hyD hxD)

private theorem endgame_path_support_connected {a b : V} (p : G.Walk a b) :
    ConnectedOn G p.support.toFinset := by
  have he : (↑p.support.toFinset : Set V) = {v | v ∈ p.support} := by ext v; simp
  change (G.induce (↑p.support.toFinset : Set V)).Connected
  rw [he]
  exact p.connected_induce_support

private theorem endgame_path_backbone {I : Finset V} (hc : ConnectedOn G I)
    {x u : V} (hx : x ∈ I) (hu : u ∈ I) (hne : x ≠ u) :
    ∃ B C : Finset V, TreeOn G B ∧ B ⊆ I ∧ B = insert x C ∧
      x ∉ C ∧ u ∈ C ∧ ConnectedOn G C := by
  obtain ⟨p,hp,hd⟩ := hc.exists_path_of_dist ⟨x,hx⟩ ⟨u,hu⟩
  let e := SimpleGraph.Embedding.induce (G := G) (I : Set V)
  let q := p.map e.toHom
  have hq : q.IsPath := hp.map e.injective
  have hn : ¬ q.Nil := Walk.not_nil_of_ne hne
  have he : q.support.toFinset = p.support.toFinset.image Subtype.val := by
    change (p.map e.toHom).support.toFinset = _
    rw [Walk.support_map]
    ext v
    simp [e]
  have ht : TreeOn G q.support.toFinset := by
    rw [he]
    exact (Transport.embeddingInduceIso e p.support.toFinset).isTree_iff.mp
      (p.induce_support_isTree_of_length_eq_dist hd)
  have hs : x :: q.tail.support = q.support := by
    rw [q.support_tail_of_not_nil hn]
    exact q.cons_tail_support
  refine ⟨q.support.toFinset,q.tail.support.toFinset,ht,?_,?_,?_,?_,endgame_path_support_connected q.tail⟩
  · rw [he]
    intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    exact z.property
  · rw [← hs]; simp
  · have hh := hq.support_nodup
    rw [← hs, List.nodup_cons] at hh
    simpa using hh.1
  · exact List.mem_toFinset.mpr q.tail.end_mem_support

private theorem endgame_attach_pair (P B H : Finset V) (x u : V)
    (hB : TreeOn G B) (hHP : H ⊆ P) (hBP : Disjoint B P)
    (hx : x ∈ B) (hu : u ∈ B)
    (hint : Anticomplete G (B \ {x,u}) P)
    (hm : Disjoint (mask G P x) (mask G P u))
    (hH : ConnectedOn G H) (hn : (mask G H x ∪ mask G H u).Nonempty) :
    ∃ T, TreeOn G T ∧ B.card + weight G H ≤ T.card := by
  let U := mask G H x ∪ mask G H u
  let E := optimalForest G H U
  have hE := optimalForest_spec (G := G) H U
  have hdis := (hBP.mono_right hHP).mono_right hE.1
  have ht := backbone_attachment B {E} hB
    (by intro F hF; obtain rfl := Finset.mem_singleton.mp hF; exact hdis)
    (by intro F hF F' hF' hn
        exact (hn ((Finset.mem_singleton.mp hF).trans (Finset.mem_singleton.mp hF').symm)).elim)
    (by intro F hF; obtain rfl := Finset.mem_singleton.mp hF; exact hE.2.1.1)
    (by intro F hF K hK; obtain rfl := Finset.mem_singleton.mp hF
        exact endgame_pair_edge_count P H E B x u hHP hE.1 hx hu hint hm hE.2.1 K hK)
  refine ⟨B ∪ E,by simpa using ht,?_⟩
  rw [Finset.card_union_of_disjoint hdis,hE.2.2]
  exact Nat.add_le_add_left (component_attachment H U hH hn
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))) _

/-- A partner missing D would leave room for a D-forest and a weight-two
forest on H₁ attached along the interval path. -/
private theorem endgame_partner_hits (s : Setup G) (D H₁ : Finset V)
    (hD : s.ResidualComponent D) (hc : s.BoundaryClassification D H₁)
    {x : V} (hx : x ∈ s.X₂ D) {t : ℕ × ℕ} (ht : s.type2 t)
    (hxt : x ∈ s.portals t) {u : V} (hu : u ∈ s.portals t) (hne : u ≠ x) :
    (mask G D u).Nonempty := by
  have hform := (hc.2.2.2.2.2.2.2.1 x hx).2
  by_cases hex : (mask G H₁ x).Nonempty
  swap
  · exact hc.2.2.2.2.2.2.2.2.2.2.1 x hx (if_neg hex ▸ hform.2).1 t ht hxt u hu hne
  by_contra hn
  have huD : ∀ d ∈ D, ¬ G.Adj u d := by
    intro d hd he
    exact hn ⟨d,Finset.mem_filter.mpr ⟨hd,he⟩⟩
  have hxD := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
  have hI : PathList G (s.interval t) :=
    ⟨by intro he; have := ht.2; rw [he] at this; simp at this,
      s.cover.path_valid.2.1.drop.take, (s.cover.path_valid.2.2.drop t.1).take _⟩
  obtain ⟨a,b,q,hq,hqpath⟩ := pathList_to_walk hI
  have he : Ends (s.interval t) a b := by
    rw [← hq]
    exact ⟨by simp [List.head?_eq_some_head],by simp [List.getLast?_eq_some_getLast]⟩
  have hpab : s.portals t = {a,b} := by simp [Setup.portals,he.1,he.2]
  have hpx : x = a ∨ x = b := by simpa [hpab] using hxt
  have hpu : u = a ∨ u = b := by simpa [hpab] using hu
  have hp : s.portals t = {x,u} := by
    rcases hpx with rfl | rfl <;> rcases hpu with rfl | rfl <;> simp_all [Finset.pair_comm]
  have hmasks : Disjoint (mask G s.P x) (mask G s.P u) := by
    have hh := (interval_rigidity s).2.2.1 t ht a b he
    rcases hpx with rfl | rfl <;> rcases hpu with rfl | rfl
    · exact (hne rfl).elim
    · exact hh
    · exact hh.symm
    · exact (hne rfl).elim
  have hIP : (s.interval t).toFinset ⊆ s.W \ s.P := by
    intro v hv
    have hr := (Finset.mem_filter.mp ht.1).2
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
    have hh : i < min (t.2 - t.1) (s.Q₀.length - t.1) := by simpa [Setup.interval] using hi
    simpa [Setup.interval] using hr.2.2.1 (t.1+i) (by omega) (by omega) (by omega)
  have hportI : ∀ v ∈ s.portals t, v ∈ (s.interval t).toFinset := by
    intro v hv
    simp only [Setup.portals,List.mem_toFinset,List.mem_append,Option.mem_toList] at hv
    rcases hv with hv | hv
    · exact List.mem_toFinset.mpr (List.mem_of_head? hv)
    · exact List.mem_toFinset.mpr (List.mem_of_getLast? hv)
  have hIc : ConnectedOn G (s.interval t).toFinset := by rw [← hq]; exact endgame_path_support_connected q
  obtain ⟨B,C,hB,hBI,hBC,hxC,huC,hC⟩ := endgame_path_backbone hIc (hportI x hxt) (hportI u hu) hne.symm
  have hCB : C ⊆ B := by rw [hBC]; exact Finset.subset_insert _ _
  have hxBin : x ∈ B := by simp [hBC]
  have huBin : u ∈ B := hCB huC
  have hBP : Disjoint B s.P := Finset.disjoint_left.mpr
    (fun v hv hp => (Finset.mem_sdiff.mp (hIP (hBI hv))).2 hp)
  have hCS : ∀ v ∈ C, v ∈ s.Sall → v = u := by
    intro v hv hvS
    have hvport : v ∈ s.portals t := by
      by_contra hn
      obtain ⟨p,hp⟩ := (interval_rigidity s).2.2.2 v hvS
      exact (interval_rigidity s).2.1 t ht.1 v
        (Finset.mem_sdiff.mpr ⟨hBI (hCB hv),hn⟩) p
        (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    rw [hp] at hvport
    rcases Finset.mem_insert.mp hvport with he | he
    · exact (hxC (he ▸ hv)).elim
    · exact Finset.mem_singleton.mp he
  have huNotD : u ∉ D := by
    intro hd
    have hh := (Finset.mem_filter.mp hD.1).2.1 hd
    exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨t,ht.1,hu⟩))
  have hCD : Anticomplete G C D := by
    have hnone : ∀ v ∈ C, v ∉ D := by
      intro v hv hvD
      obtain ⟨p⟩ := hC.preconnected ⟨v,hv⟩ ⟨u,huC⟩
      obtain ⟨d,_,hd,hd'⟩ := p.exists_boundary_dart {v | v.val ∈ D} hvD huNotD
      have hdB : d.snd.val ∈ boundary G D := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hd',d.fst.val,hd,d.adj.symm⟩
      have he := hCS d.snd.val d.snd.property (endgame_residual_boundary s hD hdB)
      exact huD d.fst.val hd (he ▸ d.adj.symm)
    refine ⟨Finset.disjoint_left.mpr hnone,?_⟩
    intro v hv d hd he
    have hvB : v ∈ boundary G D := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hnone v hv,d,hd,he⟩
    have hvu := hCS v hv (endgame_residual_boundary s hD hvB)
    exact huD d hd (hvu ▸ he)
  have hBD : Disjoint B D := by
    rw [hBC]
    exact Finset.disjoint_insert_left.mpr ⟨hxD,hCD.1⟩
  obtain ⟨T,hT,hTc,hBT,hTsub⟩ := endgame_attach B D x hB hxBin hBD (by
    intro b hb d hd he
    rw [hBC] at hb
    rcases Finset.mem_insert.mp hb with heq | hb
    · exact heq
    · exact (hCD.2 b hb d hd he).elim)
  have hDP := endgame_residual_anticomplete s hD
  have hTP : Disjoint T s.P := by
    apply Finset.disjoint_left.mpr
    intro v hv hvP
    rcases Finset.mem_union.mp (hTsub hv) with hv | hv
    · exact Finset.disjoint_left.mp hBP hv hvP
    · exact Finset.disjoint_left.mp hDP.1 hv hvP
  have hint : Anticomplete G (T \ {x,u}) s.P := by
    refine ⟨hTP.mono_left Finset.sdiff_subset,?_⟩
    intro v hv p hpP he
    rcases Finset.mem_union.mp (hTsub (Finset.mem_sdiff.mp hv).1) with hvB | hvD
    · exact interval_interior_no_contact s ht.1
        (Finset.mem_sdiff.mpr ⟨hBI hvB,by simpa [hp] using (Finset.mem_sdiff.mp hv).2⟩) hpP he
    · exact hDP.2 v hvD p hpP he
  obtain ⟨U,hU,hUc⟩ := endgame_attach_pair s.P T H₁ x u hT
    (Finset.mem_filter.mp hc.2.1).2.1 hTP (hBT hxBin) (hBT huBin) hint hmasks
    (Finset.mem_filter.mp hc.2.1).2.2.1 (hex.mono Finset.subset_union_left)
  have hb2 : 2 ≤ B.card := by
    have hh := Finset.card_le_card (Finset.insert_subset hxBin (Finset.singleton_subset_iff.mpr huBin))
    simpa [hne.symm] using hh
  have hw : weight G H₁ = 2 := by simp [weight,hc.2.2.2.1]
  have hh := (card_le_largestInducedTreeSize hU).trans s.bad.2.2.1
  rw [hform.1] at hTc
  omega

-- The value-one partner case: its P-forest is private from the classified
-- root's component. Three backbone vertices are already too many.
private theorem endgame_partner_backbone_impossible (s : Setup G) (D H₁ : Finset V)
    (hD : s.ResidualComponent D) (hc : s.BoundaryClassification D H₁)
    {x u : V} (hx : x ∈ s.X₂ D) (huP : u ∉ s.P) (hFu : 0 < s.F u)
    {H : Finset V} (hH : H ∈ s.Hs) (hmx : mask G s.P x = mask G H x)
    (hvx : (H = H₁ ∧ attachment G H x = 2) ∨
      (H ≠ H₁ ∧ attachment G H x = 1 ∧ mask G s.P x = H))
    (huH : ∀ h ∈ H, ¬ G.Adj u h)
    {B : Finset V} (hB : TreeOn G B) (hxB : x ∈ B) (huB : u ∈ B)
    (hsub : B ⊆ insert x (insert u D)) (hcard : 3 ≤ B.card) : False := by
  have hDP := endgame_residual_anticomplete s hD
  have hxP : x ∉ s.P := by
    obtain ⟨_,_,d,hd,he⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
    exact fun hp => hDP.2 d hd x hp he.symm
  have hHP := (Finset.mem_filter.mp hH).2.1
  have hBP : Disjoint B s.P := by
    apply Finset.disjoint_left.mpr
    intro b hb hp
    rcases Finset.mem_insert.mp (hsub hb) with rfl | hb
    · exact hxP hp
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact huP hp
    · exact Finset.disjoint_left.mp hDP.1 hb hp
  have hHK : ∀ K ∈ s.support u, H ≠ K := by
    intro K hK he
    obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hK).2
    rw [← he] at hk
    exact huH k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2
  have ha : ∀ K ∈ s.support u, Anticomplete G H K :=
    fun K hK => components_anticomplete hH (Finset.mem_filter.mp hK).1 (hHK K hK)
  have hxK : ∀ K ∈ s.support u, ∀ k ∈ K, ¬ G.Adj x k := by
    intro K hK k hk he
    have hh : k ∈ mask G H x := hmx ▸ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).2.1 hk,he⟩
    exact Finset.disjoint_left.mp (ha K hK).1 (Finset.mem_filter.mp hh).1 hk
  obtain ⟨T,hT,hTc,hBT,hTsub⟩ := endgame_attach B H x hB hxB (hBP.mono_right hHP) (by
    intro b hb h hh he
    rcases Finset.mem_insert.mp (hsub hb) with rfl | hb
    · rfl
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (huH h hh he).elim
    · exact (hDP.2 b hb h (hHP hh) he).elim)
  obtain ⟨U,hU,hUc,hTU,hUsub⟩ := endgame_attach_family (s.support u) T u hT (hBT huB)
    (by
      intro K hK
      apply Finset.disjoint_left.mpr
      intro v hv hvK
      rcases Finset.mem_union.mp (hTsub hv) with hv | hv
      · exact Finset.disjoint_left.mp hBP hv
          ((Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).2.1 hvK)
      · exact Finset.disjoint_left.mp (ha K hK).1 hv hvK)
    (fun K hK L hL => components_anticomplete (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hL).1)
    (by
      intro K hK b hb k hk he
      rcases Finset.mem_union.mp (hTsub hb) with hb | hb
      · rcases Finset.mem_insert.mp (hsub hb) with rfl | hb
        · exact (hxK K hK k hk he).elim
        rcases Finset.mem_insert.mp hb with rfl | hb
        · rfl
        · exact (hDP.2 b hb k ((Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).2.1 hk) he).elim
      · exact ((ha K hK).2 b hb k hk he).elim)
  rw [endgame_support_sum] at hUc
  have hbound := (card_le_largestInducedTreeSize hU).trans s.bad.2.2.1
  rcases hvx with ⟨hHH,hvalx⟩ | ⟨hHH,hvalx,_⟩
  · omega
  have hF : s.F u = 1 := by omega
  have hmiss : ∀ K ∈ s.support u, K ≠ H₁ := by
    intro K hK he
    subst K
    have hlow := component_attachment H₁ (mask G H₁ u)
      (Finset.mem_filter.mp hc.2.1).2.2.1 (Finset.mem_filter.mp hK).2 (Finset.filter_subset _ _)
    have hle : attachment G H₁ u ≤ s.F u :=
      Finset.single_le_sum (f := fun L => attachment G L u) (fun _ _ => Nat.zero_le _) hc.2.1
    have hw : weight G H₁ = 2 := by simp [weight,hc.2.2.2.1]
    change weight G H₁ ≤ attachment G H₁ u at hlow
    omega
  have huH₁ : ∀ a ∈ H₁, ¬ G.Adj u a := by
    intro a ha he
    exact hmiss H₁ (Finset.mem_filter.mpr ⟨hc.2.1,a,Finset.mem_filter.mpr ⟨ha,he⟩⟩) rfl
  have haH := components_anticomplete hH hc.2.1 hHH
  have hxH₁ : ∀ a ∈ H₁, ¬ G.Adj x a := by
    intro a ha he
    have hh : a ∈ mask G H x := hmx ▸ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hc.2.1).2.1 ha,he⟩
    exact Finset.disjoint_left.mp haH.1 (Finset.mem_filter.mp hh).1 ha
  have haB : Anticomplete G B H₁ := by
    refine ⟨hBP.mono_right (Finset.mem_filter.mp hc.2.1).2.1,?_⟩
    intro b hb a ha₁ he
    rcases Finset.mem_insert.mp (hsub hb) with rfl | hb
    · exact hxH₁ a ha₁ he
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact huH₁ a ha₁ he
    · exact hDP.2 b hb a ((Finset.mem_filter.mp hc.2.1).2.1 ha₁) he
  have haT : Anticomplete G T H₁ := by
    refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
    · intro b hb a
      rcases Finset.mem_union.mp (hTsub hb) with hb | hb
      · exact Finset.disjoint_left.mp haB.1 hb a
      · exact Finset.disjoint_left.mp haH.1 hb a
    · intro b hb a ha
      rcases Finset.mem_union.mp (hTsub hb) with hb | hb
      · exact haB.2 b hb a ha
      · exact haH.2 b hb a ha
  have haU : Anticomplete G U H₁ := by
    refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
    · intro b hb hbH
      rcases Finset.mem_union.mp (hUsub hb) with hb | hb
      · exact Finset.disjoint_left.mp haT.1 hb hbH
      · obtain ⟨K,hK,hb⟩ := Finset.mem_biUnion.mp hb
        exact Finset.disjoint_left.mp (components_anticomplete (Finset.mem_filter.mp hK).1
          hc.2.1 (hmiss K hK)).1 hb hbH
    · intro b hb a ha
      rcases Finset.mem_union.mp (hUsub hb) with hb | hb
      · exact haT.2 b hb a ha
      · obtain ⟨K,hK,hb⟩ := Finset.mem_biUnion.mp hb
        exact (components_anticomplete (Finset.mem_filter.mp hK).1 hc.2.1 (hmiss K hK)).2 b hb a ha
  obtain ⟨T₄,h₄sub,h₄,h₄card⟩ := endgame_treeNumber_witness H₁ (component_nonempty hc.2.1)
  have hh := endgame_separated_tree_bound s hU h₄
    ⟨haU.1.mono_right h₄sub,fun z hz a ha => haU.2 z hz a (h₄sub ha)⟩
  rw [hc.2.2.2.1] at h₄card
  omega

private theorem endgame_opposite_masks (s : Setup G) {t : ℕ × ℕ} (ht : s.type2 t)
    {x u : V} (hxt : x ∈ s.portals t) (hu : u ∈ s.portals t) (hne : u ≠ x) :
    Disjoint (mask G s.P x) (mask G s.P u) := by
  have hI : PathList G (s.interval t) :=
    ⟨by intro he; have := ht.2; rw [he] at this; simp at this,
      s.cover.path_valid.2.1.drop.take, (s.cover.path_valid.2.2.drop t.1).take _⟩
  obtain ⟨a,b,q,hq,hqpath⟩ := pathList_to_walk hI
  have he : Ends (s.interval t) a b := by
    rw [← hq]
    exact ⟨by simp [List.head?_eq_some_head],by simp [List.getLast?_eq_some_getLast]⟩
  have hpab : s.portals t = {a,b} := by simp [Setup.portals,he.1,he.2]
  have hpx : x = a ∨ x = b := by simpa [hpab] using hxt
  have hpu : u = a ∨ u = b := by simpa [hpab] using hu
  have hp : s.portals t = {x,u} := by
    rcases hpx with rfl | rfl <;> rcases hpu with rfl | rfl <;> simp_all [Finset.pair_comm]
  have hmasks : Disjoint (mask G s.P x) (mask G s.P u) := by
    have hh := (interval_rigidity s).2.2.1 t ht a b he
    rcases hpx with rfl | rfl <;> rcases hpu with rfl | rfl
    · exact (hne rfl).elim
    · exact hh
    · exact hh.symm
    · exact (hne rfl).elim
  exact hmasks

private theorem endgame_partner_classified (s : Setup G) (D H₁ : Finset V)
    (hD : s.ResidualComponent D) (hc : s.BoundaryClassification D H₁)
    {x : V} (hx : x ∈ s.X₂ D) {t : ℕ × ℕ} (ht : s.type2 t)
    (hxt : x ∈ s.portals t) {u : V} (hu : u ∈ s.portals t) (hne : u ≠ x) :
    u ∈ s.X₂ D := by
  have hmasks := endgame_opposite_masks s ht hxt hu hne
  have huP : u ∉ s.P := (Finset.mem_sdiff.mp
    (interval_mem s ht.1 (portal_mem_interval s hu))).2
  have huD : u ∉ D := by
    intro hh
    exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hD.1).2.1 hh)).2
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,ht.1,hu⟩))
  have hnu := endgame_partner_hits s D H₁ hD hc hx ht hxt hu hne
  obtain ⟨du,hdu⟩ := hnu
  have hnu : (mask G D u).Nonempty := ⟨du,hdu⟩
  have huB : u ∈ boundary G D := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,huD,du,(Finset.mem_filter.mp hdu).1,(Finset.mem_filter.mp hdu).2⟩
  by_contra hn
  have hpos := forest_pos (G := G) hnu (Finset.filter_subset _ _)
  have hlt : ¬ 2 ≤ attachment G D u := fun hh => hn (Finset.mem_filter.mpr ⟨huB,hh⟩)
  have hone : attachment G D u = 1 := by change 0 < attachment G D u at hpos; omega
  obtain ⟨hcl,hfull⟩ := (forest_value_one_iff D (mask G D u)
    (Finset.mem_filter.mp hD.1).2.2.1 hnu (Finset.filter_subset _ _)).mp hone
  have hux : ∀ d ∈ D, G.Adj u d := by
    intro d hd
    exact (Finset.mem_filter.mp (hfull.symm ▸ hd)).2
  have hxD := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
  have hxval := (hc.2.2.2.2.2.2.2.1 x hx).2.1
  obtain ⟨H,hH,hmx,hvx⟩ := endgame_classified_support s D H₁ hc hx
  have huH : ∀ h ∈ H, ¬ G.Adj u h := by
    rcases hvx with ⟨hHH,hval⟩ | ⟨hHH,hval,hfullH⟩
    · rw [hHH] at hH hval ⊢
      by_contra hh
      push_neg at hh
      obtain ⟨a,ha,hea⟩ := hh
      have hnuH : (mask G H₁ u).Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hea⟩⟩
      have hnxH : (mask G H₁ x).Nonempty := by
        apply Finset.nonempty_iff_ne_empty.mpr
        intro he
        simp [attachment,he,forest_empty_mask] at hval
      have hdis : Disjoint (mask G H₁ x) (mask G H₁ u) := hmasks.mono
        (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc.2.1).2.1 (Finset.mem_filter.mp ha).1,
          (Finset.mem_filter.mp ha).2⟩)
        (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc.2.1).2.1 (Finset.mem_filter.mp ha).1,
          (Finset.mem_filter.mp ha).2⟩)
      have hfour := disjoint_value_two_four (Finset.mem_filter.mp hc.2.1).2.2.1
        hc.2.2.2.2.2.1 hc.2.2.2.2.1 hnxH hnuH
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdis hval
      have hle : attachment G H₁ u ≤ s.F u :=
        Finset.single_le_sum (f := fun L => attachment G L u) (fun _ _ => Nat.zero_le _) hc.2.1
      obtain ⟨T,hT,hTc,_⟩ := endgame_residual_root_tree s hD huB
      have hb := (card_le_largestInducedTreeSize hT).trans s.bad.2.2.1
      change 4 ≤ attachment G H₁ u at hfour
      omega
    · intro h hh he
      exact Finset.disjoint_left.mp hmasks (hfullH.symm ▸ hh)
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hH).2.1 hh,he⟩)
  have hFu : 0 < s.F u := by
    obtain ⟨p,hp⟩ := interval_portal_contact s ht.1 hu
    obtain ⟨K,hK,hpK⟩ := component_cover (G := G) s.P p (Finset.mem_filter.mp hp).1
    have hlow := forest_pos (G := G)
      (show (mask G K u).Nonempty from ⟨p,Finset.mem_filter.mpr ⟨hpK,(Finset.mem_filter.mp hp).2⟩⟩)
      (Finset.filter_subset _ _)
    have hle : attachment G K u ≤ s.F u :=
      Finset.single_le_sum (f := fun L => attachment G L u) (fun _ _ => Nat.zero_le _) hK
    change 0 < attachment G K u at hlow
    omega
  have forbidden {B : Finset V} (hB : TreeOn G B) (hxB : x ∈ B) (huB : u ∈ B)
      (hsub : B ⊆ insert x (insert u D)) (hcard : 3 ≤ B.card) : False :=
    endgame_partner_backbone_impossible s D H₁ hD hc hx huP hFu hH hmx hvx huH
      hB hxB huB hsub hcard
  by_cases hxu : G.Adj x u
  · have hproper : mask G D x ≠ D := by
      intro he
      have hnx : (mask G D x).Nonempty := he.symm ▸ component_nonempty hD.1
      have hh := (forest_value_one_iff D (mask G D x) (Finset.mem_filter.mp hD.1).2.2.1
        hnx (Finset.filter_subset _ _)).mpr ⟨hcl,he⟩
      change attachment G D x = 1 at hh
      omega
    obtain ⟨d,hd,hdx⟩ : ∃ d ∈ D, ¬ G.Adj x d := by
      by_contra hh
      push_neg at hh
      exact hproper (Finset.filter_eq_self.mpr hh)
    have hdx' : d ≠ x := fun he => hxD (he ▸ hd)
    have hdu' : d ≠ u := fun he => huD (he ▸ hd)
    have htree : TreeOn G {d,x,u} := (edge_tree hxu).induce_insert_of_unique_adj
      (by simp [hdx',hdu']) (by simp) (hux d hd).symm (by
        intro a ha he
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact (hdx he.symm).elim
        · exact Finset.mem_singleton.mp ha)
    exact forbidden htree (by simp) (by simp)
      (by intro a ha; simp only [Finset.mem_insert,Finset.mem_singleton] at ha ⊢; aesop)
      (by simp [hdx',hdu',hne.symm])
  · obtain ⟨_,_,d,hd,hxd⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
    have hdx' : d ≠ x := fun he => hxD (he ▸ hd)
    have hdu' : d ≠ u := fun he => huD (he ▸ hd)
    have htree : TreeOn G {u,x,d} := (edge_tree hxd).induce_insert_of_unique_adj
      (by simp [hne,hdu'.symm]) (by simp) (hux d hd) (by
        intro a ha he
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact (hxu he.symm).elim
        · exact Finset.mem_singleton.mp ha)
    exact forbidden htree (by simp) (by simp)
      (by intro a ha; simp only [Finset.mem_insert,Finset.mem_singleton] at ha ⊢; aesop)
      (by simp [hne,hdu'.symm,hdx'.symm])

-- Step 1: all the induced-tree alternatives in lines 33--161.
theorem endgame_step1_pairing (s : Setup G) (hm : MinimumOrder G)
    (D H₁ : Finset V) (hD : s.ResidualComponent D)
    (hc : s.BoundaryClassification D H₁) : s.EndgamePairing D := by
  apply endgame_pairing_of_partner s D
    (fun x hx => (hc.2.2.2.2.2.2.2.1 x hx).1)
  intro x hx t ht hxt u hu hne
  have huX := endgame_partner_classified s D H₁ hD hc hx ht hxt hu hne
  exact ⟨huX,endgame_classified_pair s D H₁ hD hc hx huX hne.symm⟩

-- Step 2: cross-pair edges and equal masks, lines 164--220.
theorem endgame_step2_common_mask (s : Setup G) (hm : MinimumOrder G)
    (D H₁ : Finset V) (hD : s.ResidualComponent D)
    (hc : s.BoundaryClassification D H₁) (hp : s.EndgamePairing D) :
    ∃ D₀, s.EndgameMask D D₀ := by
  apply endgame_mask_of_pairwise s D hc.2.2.2.2.2.2.1
    (fun x hx => (hc.2.2.2.2.2.2.2.1 x hx).2.1)
  intro x hx y hy hne
  exact endgame_classified_pair s D H₁ hD hc hx hy hne

-- e:interior-neighbours, sec3_endgame.tex:228--245; public statement unchanged.
theorem interior_neighbors (s : Setup G) (hm : MinimumOrder G)
    (D H₁ : Finset V) (hD : s.ResidualComponent D)
    (hc : s.BoundaryClassification D H₁) (x : V) (hx : x ∈ s.X₂ D)
    (t : ℕ × ℕ) (ht : t ∈ s.intervals)
    (v : V) (hv : v ∈ (s.interval t).toFinset \ s.portals t) (he : G.Adj x v) : v ∈ D := by
  by_contra hvD
  have hvP : v ∉ s.P := (Finset.mem_sdiff.mp
    (interval_mem s ht (List.mem_toFinset.mp (Finset.mem_sdiff.mp hv).1))).2
  have hvS : v ∉ s.Sall := by
    intro h
    obtain ⟨p, hp⟩ := (interval_rigidity s).2.2.2 v h
    exact interval_interior_no_contact s ht hv (Finset.mem_filter.mp hp).1
      (Finset.mem_filter.mp hp).2
  have hvDP : ∀ d ∈ D ∪ s.P, ¬ G.Adj v d := by
    intro d hd h
    rcases Finset.mem_union.mp hd with hd | hd
    · exact hvD ((Finset.mem_filter.mp hD.1).2.2.2 d hd v
        (by simp [hvP, hvS]) h.symm)
    · exact interval_interior_no_contact s ht hv hd h
  obtain ⟨T, hT, hcard, hxT, hsub, hanti⟩ :=
    endgame_residual_root_tree s hD (Finset.mem_filter.mp hx).1
  have hvT : v ∉ T := by
    intro h
    rcases Finset.mem_insert.mp (hsub h) with hh | hh
    · exact he.ne hh.symm
    · rcases Finset.mem_union.mp hh with hh | hh
      · exact hvD hh
      · exact hvP hh
  have htree : TreeOn G (insert v T) := hT.induce_insert_of_unique_adj
    hvT hxT he.symm (by
      intro y hy hvy
      rcases Finset.mem_insert.mp (hsub hy) with hh | hh
      · exact hh
      · exact (hvDP y hh hvy).elim)
  have hsize : (insert v T).card = 2 + attachment G D x + s.F x := by
    rw [Finset.card_insert_of_notMem hvT, hcard]; omega
  have hform := (hc.2.2.2.2.2.2.2.1 x hx).2
  rw [hform.1] at hsize
  by_cases hmH : (mask G H₁ x).Nonempty
  · have hF := (if_pos hmH ▸ hform.2).2.1
    have hb := (card_le_largestInducedTreeSize htree).trans s.bad.2.2.1
    omega
  · have hF := (if_neg hmH ▸ hform.2).1
    obtain ⟨T₄, hT₄sub, hT₄, hT₄card⟩ :=
      endgame_treeNumber_witness H₁ (component_nonempty hc.2.1)
    have hTH := hanti H₁ hc.2.1 (Finset.not_nonempty_iff_eq_empty.mp hmH)
    have hsep : Anticomplete G (insert v T) T₄ := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro y hy hy₄
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hvP ((Finset.mem_filter.mp hc.2.1).2.1 (hT₄sub hy₄))
        · exact Finset.disjoint_left.mp hTH.1 hy (hT₄sub hy₄)
      · intro y hy z hz
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact interval_interior_no_contact s ht hv
            ((Finset.mem_filter.mp hc.2.1).2.1 (hT₄sub hz))
        · exact hTH.2 y hy z (hT₄sub hz)
    have hb := endgame_separated_tree_bound s htree hT₄ hsep
    rw [hc.2.2.2.1] at hT₄card
    omega

/-- Rotate a cycle at a cut between two nonempty lists. -/
private theorem endgame_cycle_rotate {A B : List V} (h : CycleList G (A ++ B))
    (ha : A ≠ []) (hb : B ≠ []) : CycleList G (B ++ A) := by
  have hp := List.perm_append_comm (l₁ := A) (l₂ := B)
  have chains := List.isChain_append.mp h.2.1.2.2
  refine ⟨by simpa [List.length_append, Nat.add_comm] using h.1,
    ⟨by simp [hb], hp.nodup_iff.mp h.2.1.2.1, ?_⟩, ?_⟩
  · apply List.isChain_append.mpr
    refine ⟨chains.2.1, chains.1, ?_⟩
    intro y hy x hx
    apply h.2.2 x y
    constructor
    · simpa [List.head?_append, List.head?_eq_none_iff, ha, hx]
    · simpa [List.getLast?_append, List.getLast?_eq_none_iff, hb, hy]
  · intro x y he
    have hx : B.head? = some x := by
      simpa [List.head?_append, List.head?_eq_none_iff, hb] using he.1
    have hy : A.getLast? = some y := by
      simpa [List.getLast?_append, List.getLast?_eq_none_iff, ha] using he.2
    exact chains.2.2 y hy x hx

private theorem endgame_cycle_reverse {q : List V} (hq : CycleList G q) :
    CycleList G q.reverse := by
  refine ⟨by simpa using hq.1, reverse_pathList hq.2.1, ?_⟩
  intro a b he
  exact (hq.2.2 b a (by simpa [Ends] using And.symm he)).symm

/-- The deleted-edge sequence L_C(a,b), with orientation and full support retained. -/
theorem endgame_deleted_edge {q : List V} (hq : CycleList G q) {a b : V}
    (he : CycleEdge q a b) :
    ∃ r, CycleList G r ∧ Ends r a b ∧ r.Perm q := by
  have forward {x y : V} (hh : (x,y) ∈ q.zip q.tail) :
      ∃ r, CycleList G r ∧ Ends r y x ∧ r.Perm q := by
    have split : ∀ l : List V, (x,y) ∈ l.zip l.tail →
        ∃ A B, l = A ++ x :: y :: B := by
      intro l
      induction l with
      | nil => simp
      | cons z l ih =>
        cases l with
        | nil => simp
        | cons w l =>
          intro hh
          simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons,
            Prod.mk.injEq] at hh
          rcases hh with ⟨rfl,rfl⟩ | hh
          · exact ⟨[], l, rfl⟩
          · obtain ⟨A,B,hAB⟩ := ih hh
            exact ⟨z :: A, B, by simp [hAB]⟩
    obtain ⟨A,B,rfl⟩ := split q hh
    let r := (y :: B) ++ (A ++ [x])
    have hh : CycleList G ((A ++ [x]) ++ (y :: B)) := by
      simpa [List.append_assoc] using hq
    refine ⟨r, endgame_cycle_rotate hh (by simp) (by simp), ?_, ?_⟩
    · constructor
      · simp [r]
      · change ((y :: B) ++ (A ++ [x])).getLast? = some x
        rw [List.getLast?_append, List.getLast?_append]
        simp
    · simpa [r, List.append_assoc] using
        (List.perm_append_comm (l₁ := y :: B) (l₂ := A ++ [x]))
  rcases he with (he | he) | he | he
  · obtain ⟨r, hr, he, hp⟩ := forward he
    exact ⟨r.reverse, endgame_cycle_reverse hr,
      by simpa [Ends] using And.symm he, (List.reverse_perm r).trans hp⟩
  · exact forward he
  · exact ⟨q, hq, he, List.Perm.refl _⟩
  · exact ⟨q.reverse, endgame_cycle_reverse hq,
      by simpa [Ends] using And.symm he, List.reverse_perm q⟩

/-- Two crossing edges at old factor edges contradict the minimum factor. -/
theorem endgame_no_cross_merge (s : Setup G) {c : List V}
    (hc : c ∈ s.cover.cycles) {x v a b : V}
    (hx : some x ∈ none :: s.Q₀.map some) (ha : a ∈ c)
    (hxv : s.factor.graph.Adj (some x) (some v))
    (hab : s.factor.graph.Adj (some a) (some b))
    (hxa : G.Adj x a) (hvb : G.Adj v b) : False := by
  obtain ⟨A, hA, heA, hpA⟩ := endgame_deleted_edge (setup_main_cycle s)
    ((factor_cycle_edges s.factor (setup_main_cycle s) hx _).mp hxv)
  obtain ⟨B, hB, heB, hpB⟩ := endgame_deleted_edge (setup_residual_cycle s hc)
    ((factor_cycle_edges s.factor (setup_residual_cycle s hc)
      (List.mem_map.mpr ⟨a, ha, rfl⟩) _).mp hab)
  have hd : Disjoint A.toFinset B.toFinset := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzB
    have hz₁ := hpA.mem_iff.mp (List.mem_toFinset.mp hzA)
    have hz₂ := hpB.mem_iff.mp (List.mem_toFinset.mp hzB)
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz₂
    have hwQ : w ∈ s.Q₀ := by simpa using hz₁
    exact Finset.disjoint_left.mp (setup_cycle_disjoint s hc)
      (List.mem_toFinset.mpr hwQ) (List.mem_toFinset.mpr hw)
  obtain ⟨F', hcount⟩ := two_cycle_merge s.factor A B.reverse
    (some x) (some v) (some b) (some a) hA (endgame_cycle_reverse hB)
    heA (by simpa [Ends] using And.symm heB)
    (by simpa using hd) hvb hxa.symm
  have := s.minimal F'
  omega

private theorem endgame_interval_factor_chain (s : Setup G) (t : ℕ × ℕ) :
    ((s.interval t).map some).IsChain s.factor.graph.Adj := by
  have h := ((setup_main_cycle s).2.1.2.2.tail.drop t.1).take (t.2-t.1)
  simpa [Setup.interval, List.map_take, List.map_drop] using h

private theorem endgame_cycleEdge_map {q : List V} {a b : V}
    (he : CycleEdge q a b) : CycleEdge (q.map some) (some a) (some b) := by
  have zip {x y : V} (h : (x,y) ∈ q.zip q.tail) :
      (some x,some y) ∈ (q.map some).zip (q.map some).tail := by
    rw [← List.map_tail, List.zip_map]
    exact List.mem_map.mpr ⟨(x,y), h, rfl⟩
  rcases he with (h | h) | h | h
  · exact Or.inl (Or.inl (zip h))
  · exact Or.inl (Or.inr (zip h))
  · exact Or.inr (Or.inl ⟨by simp [List.head?_map, h.1],
      by simp [List.getLast?_map, h.2]⟩)
  · exact Or.inr (Or.inr ⟨by simp [List.head?_map, h.1],
      by simp [List.getLast?_map, h.2]⟩)

private theorem endgame_interior_ambient (s : Setup G) {t : ℕ × ℕ}
    (ht : t ∈ s.intervals) {v : V}
    (hv : v ∈ (s.interval t).toFinset \ s.portals t) :
    v ∈ Finset.univ \ (s.P ∪ s.Sall) := by
  have hvP := (Finset.mem_sdiff.mp
    (interval_mem s ht (List.mem_toFinset.mp (Finset.mem_sdiff.mp hv).1))).2
  have hvS : v ∉ s.Sall := by
    intro h
    obtain ⟨p, hp⟩ := (interval_rigidity s).2.2.2 v h
    exact interval_interior_no_contact s ht hv (Finset.mem_filter.mp hp).1
      (Finset.mem_filter.mp hp).2
  simp [hvP, hvS]

/-- A reordered residual cycle can be used in the same merge; only its support matters. -/
private theorem endgame_no_cross_path (s : Setup G) {c r : List V}
    (hc : c ∈ s.cover.cycles) (hr : PathList G r) (hperm : r.Perm c)
    {x v a b : V} (hx : x ∈ s.Q₀) (he : Ends r a b)
    (hxv : s.factor.graph.Adj (some x) (some v))
    (hxa : G.Adj x a) (hvb : G.Adj v b) : False := by
  obtain ⟨A, hA, heA, hpA⟩ := endgame_deleted_edge (setup_main_cycle s)
    ((factor_cycle_edges s.factor (setup_main_cycle s) (by simp [hx]) _).mp hxv)
  let B := r.reverse.map some
  have hB := pathList_plus_map (reverse_pathList hr)
  have heB : Ends B (some b) (some a) := by
    simp [B, Ends, List.head?_map, List.getLast?_map, he.1, he.2]
  have hpb : B.Perm (c.map some) :=
    ((List.reverse_perm r).trans hperm).map some
  have disjoint {L M : List (Option V)}
      (hL : L.Perm (none :: s.Q₀.map some)) (hM : M.Perm (c.map some)) :
      Disjoint L.toFinset M.toFinset := by
    apply Finset.disjoint_left.mpr
    intro z hzL hzM
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (hM.mem_iff.mp (List.mem_toFinset.mp hzM))
    have hwQ : w ∈ s.Q₀ := by
      simpa using hL.mem_iff.mp (List.mem_toFinset.mp hzL)
    exact Finset.disjoint_left.mp (setup_cycle_disjoint s hc)
      (List.mem_toFinset.mpr hwQ) (List.mem_toFinset.mpr hw)
  have hseq := two_cycle_sequence A B (some x) (some v) (some b) (some a)
    ⟨hA.2.1.1, hA.2.1.2.1, hA.2.1.2.2.imp (fun _ _ h => s.factor.subgraph h)⟩
    hB heA heB hA.1 (by
      have hh := (s.cover.cycles_valid c hc).1
      have hl := hpb.length_eq
      rw [hl, List.length_map]
      exact hh)
    (disjoint hpA hpb) hvb hxa.symm
  obtain ⟨F',hF⟩ := two_cycle_replace s.factor (setup_main_cycle s)
    (setup_residual_cycle s hc) (disjoint (List.Perm.refl _) (List.Perm.refl _))
    hseq (by intro z; simp only [List.mem_append, hpA.mem_iff, hpb.mem_iff])
  have := s.minimal F'
  omega

private theorem endgame_clique_path {c : List V} (hn : c.Nodup)
    (hcl : Clique G c.toFinset) {a b : V} (ha : a ∈ c) (hb : b ∈ c) (hab : a ≠ b) :
    ∃ r, PathList G r ∧ Ends r a b ∧ r.Perm c := by
  let M := (c.toFinset.erase a).erase b
  let r := a :: (M.toList ++ [b])
  have hnd : r.Nodup := by
    simp only [r, List.nodup_cons, List.mem_append, Finset.mem_toList,
      List.mem_singleton, List.nodup_append]
    refine ⟨by simp [M, hab], M.nodup_toList, by simp, ?_⟩
    intro x hx y hy hxy
    have hyb : y = b := by simpa using hy
    exact (Finset.mem_erase.mp hx).1 (hxy.trans hyb)
  have hmem (v : V) : v ∈ r ↔ v ∈ c := by
    simp only [r, M, List.mem_cons, List.mem_append, Finset.mem_toList,
      Finset.mem_erase, List.mem_toFinset, List.mem_singleton, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | ⟨_,_,hv⟩ | rfl) <;> assumption
    · intro hv
      by_cases hva : v = a
      · exact Or.inl hva
      by_cases hvb : v = b
      · exact Or.inr (Or.inr hvb)
      · exact Or.inr (Or.inl ⟨hvb,hva,hv⟩)
  refine ⟨r, ⟨by simp [r], hnd, ?_⟩, ?_,
    (List.perm_ext_iff_of_nodup hnd hn).mpr hmem⟩
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    exact hcl _ (List.mem_toFinset.mpr ((hmem _).mp (List.getElem_mem (by omega))))
      _ (List.mem_toFinset.mpr ((hmem _).mp (List.getElem_mem hi)))
      (by intro hh; have := (List.getElem_inj hnd).mp hh; omega)
  · constructor
    · simp [r]
    · change ((a :: M.toList) ++ [b]).getLast? = some b
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]

private theorem endgame_unclassified_boundary (s : Setup G) {D : Finset V}
    (hD : s.ResidualComponent D) {y : V} (hy : y ∈ boundary G D)
    (hyn : y ∉ s.X₂ D) : Clique G D ∧ mask G D y = D := by
  have hu : (mask G D y).Nonempty := by
    obtain ⟨_,_,d,hd,he⟩ := Finset.mem_filter.mp hy
    exact ⟨d, Finset.mem_filter.mpr ⟨hd,he⟩⟩
  have hpos := forest_pos (G := G) hu (Finset.filter_subset (G.Adj y) D)
  have hlt : ¬ 2 ≤ attachment G D y := fun hh => hyn (Finset.mem_filter.mpr ⟨hy,hh⟩)
  have hone : attachment G D y = 1 := by change 0 < attachment G D y at hpos; omega
  exact (forest_value_one_iff D (mask G D y) (Finset.mem_filter.mp hD.1).2.2.1
    hu (Finset.filter_subset _ _)).mp hone

/-- The clique-cycle reordering argument in Step 3. -/
theorem endgame_clique_cycle_mask_card (s : Setup G) (D D₀ : Finset V)
    (hmask : s.EndgameMask D D₀) (hcl : Clique G D)
    (ht : ∃ t, t ∈ s.pairedIntervals D)
    (hi : ∀ x ∈ s.X₂ D, ∀ t ∈ s.intervals,
      ∀ v ∈ (s.interval t).toFinset \ s.portals t, G.Adj x v → v ∈ D)
    (c : List V) (hc : c ∈ s.cover.cycles) (hcD : c.toFinset ⊆ D) :
    (c.toFinset ∩ D₀).card ≤ 1 := by
  by_contra hn
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (c.toFinset ∩ D₀).card)
  obtain ⟨r,hr,her,hpr⟩ := endgame_clique_path (s.cover.cycles_valid c hc).2.1.2.1
    (fun x hx y hy => hcl x (hcD hx) y (hcD hy))
    (List.mem_toFinset.mp (Finset.mem_inter.mp ha).1)
    (List.mem_toFinset.mp (Finset.mem_inter.mp hb).1) hab
  obtain ⟨t,ht⟩ := ht
  have ht' := (Finset.mem_filter.mp ht).2.1
  obtain ⟨x,v,l,hq⟩ : ∃ x v l, s.interval t = x :: v :: l := by
    cases he : s.interval t with
    | nil => have := ht'.2; simp [he] at this
    | cons x tail =>
      cases tail with
      | nil => have := ht'.2; simp [he] at this
      | cons v l => exact ⟨x,v,l,rfl⟩
  have hxport : x ∈ s.portals t := by simp [Setup.portals, hq]
  have hxX := (Finset.mem_filter.mp ht).2.2 hxport
  have hxQ : x ∈ s.Q₀ := List.mem_toFinset.mp
    (Finset.mem_sdiff.mp (interval_mem s ht'.1 (by simp [hq]))).1
  have hvQ : v ∈ s.Q₀ := List.mem_toFinset.mp
    (Finset.mem_sdiff.mp (interval_mem s ht'.1 (by simp [hq]))).1
  have hxv : s.factor.graph.Adj (some x) (some v) := by
    have hh := endgame_interval_factor_chain s t
    simp only [hq, List.map_cons, List.isChain_cons_cons] at hh
    exact hh.1
  have hxa : G.Adj x a := (Finset.mem_filter.mp
    ((hmask.common x hxX).symm ▸ (Finset.mem_inter.mp ha).2)).2
  have hvb : G.Adj v b := by
    by_cases hvport : v ∈ s.portals t
    · have hvX := (Finset.mem_filter.mp ht).2.2 hvport
      exact (Finset.mem_filter.mp
        ((hmask.common v hvX).symm ▸ (Finset.mem_inter.mp hb).2)).2
    · have hvD := hi x hxX t ht'.1 v
        (Finset.mem_sdiff.mpr ⟨by simp [hq],hvport⟩) (s.factor.subgraph hxv)
      apply hcl v hvD b (hcD (Finset.mem_inter.mp hb).1)
      intro he
      exact Finset.disjoint_left.mp (setup_cycle_disjoint s hc)
        (List.mem_toFinset.mpr hvQ) (he.symm ▸ (Finset.mem_inter.mp hb).1)
  exact endgame_no_cross_path s hc hr hpr hxQ her hxv hxa hvb

/-- A disconnected induced graph cannot have a vertex joining all the vertices
of a set met by each component. This is the cut argument used twice in the paper. -/
theorem endgame_cut_no_hub (T N : Finset V) (hdis : ¬ ConnectedOn G T)
    (hmeet : ∀ K ∈ components G T, (K ∩ N).Nonempty)
    (x : V) (hx : x ∈ T) (hjoin : ∀ v ∈ N, v = x ∨ G.Adj x v) : False := by
  obtain ⟨C, hC, hxC⟩ := component_cover T x hx
  have hTC : T ⊆ C := by
    intro v hv
    obtain ⟨K, hK, hvK⟩ := component_cover T v hv
    obtain ⟨n, hn⟩ := hmeet K hK
    have hxK : x ∈ K := by
      rcases hjoin n (Finset.mem_inter.mp hn).2 with he | he
      · exact he ▸ (Finset.mem_inter.mp hn).1
      · exact (Finset.mem_filter.mp hK).2.2.2 n (Finset.mem_inter.mp hn).1 x hx he.symm
    have hKC := component_subset_of_meets hC (Finset.mem_filter.mp hK).2.2.1
      (Finset.mem_filter.mp hK).2.1 ⟨x, Finset.mem_inter.mpr ⟨hxK, hxC⟩⟩
    exact hKC hvK
  have he : C = T := Finset.Subset.antisymm (Finset.mem_filter.mp hC).2.1 hTC
  exact hdis (he ▸ (Finset.mem_filter.mp hC).2.2.1)

private theorem endgame_connected_of_component_hits {S B : Finset V}
    (hB : ConnectedOn G B) (hBS : B ⊆ S)
    (hh : ∀ K ∈ components G S, (K ∩ B).Nonempty) : ConnectedOn G S := by
  obtain ⟨b, hb⟩ := hB.nonempty
  obtain ⟨K, hK, hbK⟩ := component_cover S b (hBS hb)
  have hBK : B ⊆ K := connected_subset_closed hB
    ⟨b, Finset.mem_inter.mpr ⟨hb, hbK⟩⟩
    (fun x hx y hy he => (Finset.mem_filter.mp hK).2.2.2 x hx y (hBS hy) he)
  have hSK : S ⊆ K := by
    intro y hy
    obtain ⟨L, hL, hyL⟩ := component_cover S y hy
    obtain ⟨z, hz⟩ := hh L hL
    exact connected_subset_closed (Finset.mem_filter.mp hL).2.2.1
      ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hBK (Finset.mem_inter.mp hz).2⟩⟩
      (fun x hx w hw he => (Finset.mem_filter.mp hK).2.2.2 x hx w
        ((Finset.mem_filter.mp hL).2.1 hw) he) hyL
  have heq := Finset.Subset.antisymm (Finset.mem_filter.mp hK).2.1 hSK
  rw [← heq]
  exact (Finset.mem_filter.mp hK).2.2.1

-- Step 3: Y is empty, by clique-cycle reordering and true-twin deletion on C₁ \ D₀.
theorem endgame_step3_Y_empty (s : Setup G) (hm : MinimumOrder G)
    (D H₁ D₀ : Finset V) (hD : s.ResidualComponent D)
    (hc : s.BoundaryClassification D H₁) (hp : s.EndgamePairing D)
    (hmask : s.EndgameMask D D₀)
    (hi : ∀ x ∈ s.X₂ D, ∀ t ∈ s.intervals,
      ∀ v ∈ (s.interval t).toFinset \ s.portals t, G.Adj x v → v ∈ D) :
    boundary G D = s.X₂ D := by
  apply Finset.Subset.antisymm ?_ (Finset.filter_subset _ _)
  intro y hy
  by_contra hyn
  have hcl := (endgame_unclassified_boundary s hD hy hyn).1
  obtain ⟨x,hx⟩ := hc.2.2.2.2.2.2.1
  obtain ⟨t,ht,_⟩ := Finset.mem_biUnion.mp (hp.cover ▸ hx)
  obtain ⟨c,hcC,hcD⟩ := hD.2
  have hsmall := endgame_clique_cycle_mask_card s D D₀ hmask hcl ⟨t,ht⟩ hi c hcC hcD
  have hcsize : 3 ≤ c.toFinset.card := by
    rw [List.toFinset_card_of_nodup (s.cover.cycles_valid c hcC).2.1.2.1]
    exact (s.cover.cycles_valid c hcC).1
  have hout : 1 < (c.toFinset \ D₀).card := by
    have he := Finset.card_sdiff_add_card_inter c.toFinset D₀
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hout
  have haD := hcD (Finset.mem_sdiff.mp ha).1
  have hbD := hcD (Finset.mem_sdiff.mp hb).1
  let Y := boundary G D \ s.X₂ D
  have hfull : CompleteTo G D Y := by
    intro d hd z hz
    have hz' := Finset.mem_sdiff.mp hz
    have hh := (endgame_unclassified_boundary s hD hz'.1 hz'.2).2
    exact (Finset.mem_filter.mp (hh.symm ▸ hd)).2.symm
  have neigh (v : V) (hv : v ∈ D \ D₀) (z : V) (hz : z ≠ v) :
      G.Adj v z ↔ z ∈ D ∪ Y := by
    constructor
    · intro he
      by_cases hzD : z ∈ D
      · exact Finset.mem_union_left _ hzD
      · apply Finset.mem_union_right
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hzD,v,(Finset.mem_sdiff.mp hv).1,he.symm⟩, ?_⟩
        intro hzX
        have hvm : v ∈ mask G D z := Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hv).1,he.symm⟩
        rw [hmask.common z hzX] at hvm
        exact (Finset.mem_sdiff.mp hv).2 hvm
    · intro hzU
      rcases Finset.mem_union.mp hzU with hzD | hzY
      · exact hcl v (Finset.mem_sdiff.mp hv).1 z hzD hz.symm
      · exact hfull v (Finset.mem_sdiff.mp hv).1 z hzY
  have haout := Finset.mem_sdiff.mpr ⟨haD,(Finset.mem_sdiff.mp ha).2⟩
  have hbout := Finset.mem_sdiff.mpr ⟨hbD,(Finset.mem_sdiff.mp hb).2⟩
  have twins : Setup.TrueTwins (G := G) a b :=
    ⟨hab,hcl a haD b hbD hab,fun z hza hzb =>
      (neigh a haout z hza).trans (neigh b hbout z hzb).symm⟩
  obtain ⟨_,S,haS,hS,hdis,hmeet⟩ := true_twin_deletion hm a b twins
  have hsurv : D \ {a} ⊆ S := by
    intro d hd
    by_contra hdS
    have hdD := (Finset.mem_sdiff.mp hd).1
    have hda : d ≠ a := by simpa using (Finset.mem_sdiff.mp hd).2
    apply endgame_cut_no_hub _ _ hdis hmeet d (by simp [hda,hdS])
    intro z hz
    by_cases hzd : z = d
    · exact Or.inl hzd
    apply Or.inr
    have haz := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
    rcases Finset.mem_union.mp ((neigh a haout z haz.ne.symm).mp haz) with hzD | hzY
    · exact hcl d hdD z hzD (fun h => hzd h.symm)
    · exact hfull d hdD z hzY
  have hDsize : 3 ≤ D.card := hcsize.trans (Finset.card_le_card hcD)
  have hDS : D = insert a S := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      by_cases hda : d = a
      · simp [hda]
      · exact Finset.mem_insert_of_mem (hsurv (by simp [hd,hda]))
    · rw [Finset.card_insert_of_notMem haS,hS]
      exact hDsize
  have hcEq : c.toFinset = D := by
    apply Finset.eq_of_subset_of_card_le hcD
    rw [hDS, Finset.card_insert_of_notMem haS, hS]
    exact hcsize
  have hDW : Disjoint D s.W := by
    rw [← hcEq]
    exact (setup_cycle_disjoint s hcC).symm
  apply hdis
  rw [← hDS]
  have hWS : s.W ⊆ Finset.univ \ D := by
    intro z hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hd => Finset.disjoint_left.mp hDW hd hz⟩
  have hW : ConnectedOn G s.W := by
    obtain ⟨v,w,p,hp,_⟩ := pathList_to_walk s.cover.path_valid
    have hh := p.connected_induce_support
    change (G.induce {v | v ∈ p.support}).Connected at hh
    rw [hp] at hh
    have he : (↑s.W : Set V) = {v | v ∈ s.cover.path} := by ext v; simp [Setup.W,Setup.Q₀]
    change (G.induce (↑s.W : Set V)).Connected
    rw [he]
    exact hh
  apply endgame_connected_of_component_hits hW hWS
  intro K hK
  obtain ⟨z,hz⟩ := component_nonempty hK
  obtain ⟨p⟩ := s.bad.1 z a
  have haK : a ∉ K := fun h => (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hK).2.1 h)).2 haD
  obtain ⟨e,_,he,he'⟩ := p.exists_boundary_dart {v | v ∈ K} hz haK
  have heD : e.snd ∈ D := by
    by_contra hn
    exact he' ((Finset.mem_filter.mp hK).2.2.2 e.fst he e.snd (by simp [hn]) e.adj)
  have heB : e.fst ∈ boundary G D := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp ((Finset.mem_filter.mp hK).2.1 he)).2,
      e.snd,heD,e.adj⟩
  obtain ⟨r,hr,her⟩ := Finset.mem_biUnion.mp (endgame_residual_boundary s hD heB)
  exact ⟨e.fst, Finset.mem_inter.mpr ⟨he,
    (Finset.mem_sdiff.mp (interval_mem s hr (portal_mem_interval s her))).1⟩⟩

/-- The residual component is separated from the nonempty P-component by its boundary. -/
theorem endgame_boundary_card (s : Setup G) (D H₁ : Finset V)
    (hD : s.ResidualComponent D) (hH : H₁ ∈ s.Hs) : 3 ≤ (boundary G D).card := by
  classical
  obtain ⟨d, hd⟩ := component_nonempty hD.1
  obtain ⟨p, hp⟩ := component_nonempty hH
  have hpP := (Finset.mem_filter.mp hH).2.1 hp
  have hDout := (Finset.mem_filter.mp hD.1).2.1
  have hDP (v : V) (hv : v ∈ D) : v ∉ s.P ∪ s.Sall :=
    (Finset.mem_sdiff.mp (hDout hv)).2
  have hpD : p ∉ D := fun hh => hDP p hh (Finset.mem_union_left _ hpP)
  have hpB : p ∉ boundary G D := by
    intro h
    obtain ⟨v, hv, hpv⟩ := (Finset.mem_filter.mp h).2.2
    have hvB : v ∈ boundary G s.P := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h => hDP v hv (Finset.mem_union_left _ h), p, hpP, hpv.symm⟩
    exact hDP v hv ((endpoint_confinement s).2.2.2.1 hvB)
  by_contra hn
  letI : Nonempty V := ⟨d⟩
  have hk := (isKConnected_iff_le_vertexConnectivity G 3).mpr s.bad.2.1.ge
  have hconn := hk.2 (boundary G D) (by omega)
  have hconn' : ConnectedOn G (Finset.univ \ boundary G D) := by
    have he : (↑(Finset.univ \ boundary G D) : Set V) = (↑(boundary G D) : Set V)ᶜ := by
      ext v; simp
    rw [ConnectedOn, he]
    exact hconn
  have hdB : d ∉ boundary G D := fun h => (Finset.mem_filter.mp h).2.1 hd
  have hsub := connected_subset_closed hconn'
    ⟨d, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdB⟩, hd⟩⟩
    (C := D) (by
      intro x hx y hy hxy
      by_contra hyD
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hyD, x, hx, hxy.symm⟩))
  exact hpD (hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpB⟩))

theorem endgame_pair_card (s : Setup G) (D : Finset V) (hp : s.EndgamePairing D) :
    (s.X₂ D).card = 2 * (s.pairedIntervals D).card := by
  rw [hp.cover, Finset.card_biUnion hp.disjoint]
  calc
    ∑ t ∈ s.pairedIntervals D, (s.portals t).card = ∑ _t ∈ s.pairedIntervals D, 2 :=
      Finset.sum_congr rfl (fun t ht => hp.two t ht)
    _ = 2 * (s.pairedIntervals D).card := by simp [Nat.mul_comm]

-- Step 3 combines the twin-deletion boundary argument with the actual cut bound.
theorem endgame_step3_boundary (s : Setup G) (hm : MinimumOrder G)
    (D H₁ D₀ : Finset V) (hD : s.ResidualComponent D)
    (hc : s.BoundaryClassification D H₁) (hp : s.EndgamePairing D)
    (hmask : s.EndgameMask D D₀)
    (hi : ∀ x ∈ s.X₂ D, ∀ t ∈ s.intervals,
      ∀ v ∈ (s.interval t).toFinset \ s.portals t, G.Adj x v → v ∈ D) :
    boundary G D = s.X₂ D ∧ 2 ≤ (s.pairedIntervals D).card ∧ 4 ≤ (s.X₂ D).card := by
  have hb := endgame_step3_Y_empty s hm D H₁ D₀ hD hc hp hmask hi
  have hn := endgame_boundary_card s D H₁ hD hc.2.1
  have he := endgame_pair_card s D hp
  rw [hb] at hn
  exact ⟨hb, by omega, by omega⟩

-- Step 4 (i)--(iv) is exactly the local part of the value-two theorem.
theorem endgame_step4_local (s : Setup G) (D D₀ : Finset V)
    (hD : s.ResidualComponent D) (hmask : s.EndgameMask D D₀) :
    Setup.EndgameLocal G D D₀ := by
  have hd := (Finset.mem_filter.mp hD.1).2.2.1
  obtain ⟨hi, hk, ha, hj, _⟩ := value_two_structure D D₀ hd
    hmask.nonempty hmask.subset hmask.value
  exact ⟨hi, hk, ha, hj⟩

/-- With the boundary determined, a vertex outside D₀ has no exterior neighbor. -/
theorem endgame_outside_mask_neighbors (s : Setup G) (D D₀ : Finset V)
    (hm : s.EndgameMask D D₀) (hb : boundary G D = s.X₂ D)
    {a v : V} (ha : a ∈ D \ D₀) (hav : G.Adj a v) : v ∈ D := by
  by_contra hv
  have hvb : v ∈ boundary G D := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hv, a, (Finset.mem_sdiff.mp ha).1, hav.symm⟩
  have hvm := hm.common v (hb ▸ hvb)
  have ham : a ∈ mask G D v := Finset.mem_filter.mpr
    ⟨(Finset.mem_sdiff.mp ha).1, hav.symm⟩
  exact (Finset.mem_sdiff.mp ha).2 (hvm ▸ ham)

-- Step 4: the second application of true_twin_deletion, to a nonsingleton K.
theorem endgame_step4_singletons (s : Setup G) (hm : MinimumOrder G)
    (D D₀ : Finset V) (hD : s.ResidualComponent D) (hmask : s.EndgameMask D D₀)
    (hb : boundary G D = s.X₂ D) (hn : 4 ≤ (s.X₂ D).card)
    (hl : Setup.EndgameLocal G D D₀) :
    ∀ K ∈ components G (D \ D₀), K.card = 1 := by
  classical
  intro K hK
  by_contra hcard
  have hpos := (component_nonempty hK).card_pos
  have htwo : 1 < K.card := by omega
  obtain ⟨a, ha, b, hbK, hab⟩ := Finset.one_lt_card.mp htwo
  let A := boundary G K ∩ D₀
  have hKD := (Finset.mem_filter.mp hK).2.1
  have had := hKD ha
  have hbd := hKD hbK
  have neigh (u : V) (hu : u ∈ K) (v : V) (hvu : v ≠ u) :
      G.Adj u v ↔ v ∈ K ∪ A := by
    constructor
    · intro huv
      have hvD := endgame_outside_mask_neighbors s D D₀ hmask hb (hKD hu) huv
      by_contra hn
      exact (hl.cliques K hK).2.2.2 u hu v (Finset.mem_sdiff.mpr ⟨hvD, hn⟩) huv
    · intro hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact (hl.cliques K hK).1 u hu v hv hvu.symm
      · exact (hl.cliques K hK).2.1 u hu v hv
  have ht : Setup.TrueTwins (G := G) a b := by
    refine ⟨hab, (hl.cliques K hK).1 a ha b hbK hab, ?_⟩
    intro v hva hvb
    exact (neigh a ha v hva).trans (neigh b hbK v hvb).symm
  obtain ⟨_, S, haS, hS, hdis, hmeet⟩ := true_twin_deletion hm a b ht
  let T := Finset.univ \ insert a S
  let N := mask G Finset.univ a \ S
  have hNK (v : V) (hv : v ∈ N) : v ∈ K ∪ A := by
    have hav := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
    exact (neigh a ha v hav.ne.symm).mp hav
  have hremaining : K \ {a} ⊆ S := by
    intro d hd
    by_contra hdS
    have hdK := (Finset.mem_sdiff.mp hd).1
    have hda : d ≠ a := by simpa using (Finset.mem_sdiff.mp hd).2
    apply endgame_cut_no_hub T N hdis hmeet d
    · simp [T, hda, hdS]
    · intro v hv
      by_cases hvd : v = d
      · exact Or.inl hvd
      · exact Or.inr ((neigh d hdK v hvd).mpr (hNK v hv))
  obtain ⟨x, hx, hxS⟩ : ∃ x ∈ s.X₂ D, x ∉ S := by
    by_contra! h
    have := Finset.card_le_card h
    omega
  have hxD : x ∉ D := (Finset.mem_filter.mp (hb.symm ▸ hx)).2.1
  have hxa : x ≠ a := by intro he; exact hxD (he ▸ (Finset.mem_sdiff.mp had).1)
  apply endgame_cut_no_hub T N hdis hmeet x
  · simp [T, hxa, hxS]
  · intro v hv
    have hvA : v ∈ A := by
      rcases Finset.mem_union.mp (hNK v hv) with hvK | hvA
      · have hav := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
        have hvKa : v ∈ K \ {a} := Finset.mem_sdiff.mpr
          ⟨hvK, by simpa using hav.ne.symm⟩
        exact ((Finset.mem_sdiff.mp hv).2 (hremaining hvKa)).elim
      · exact hvA
    apply Or.inr
    have hvm : v ∈ mask G D x := by
      rw [hmask.common x hx]
      exact (Finset.mem_inter.mp hvA).2
    exact (Finset.mem_filter.mp hvm).2

theorem endgame_cycleEdge_symm {q : List V} {a b : V}
    (h : CycleEdge q a b) : CycleEdge q b a := by
  rcases h with (h | h) | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- A simple cycle supplies two distinct neighbors, with the old cycle edges retained. -/
theorem endgame_cycle_two_neighbors {q : List V} (hq : CycleList G q) {v : V}
    (hv : v ∈ q) : ∃ a ∈ q, ∃ b ∈ q, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧
      CycleEdge q v a ∧ CycleEdge q v b := by
  have hn := hq.1
  have step (i : ℕ) (hi : i + 1 < q.length) :
      G.Adj q[i] q[i+1] ∧ CycleEdge q q[i] q[i+1] := by
    refine ⟨(List.isChain_iff_getElem.mp hq.2.1.2.2) i hi, Or.inl (Or.inl ?_)⟩
    have hh : i < (q.zip q.tail).length := by simp; omega
    have hm := List.getElem_mem hh
    simpa only [List.getElem_zip, List.getElem_tail] using hm
  have ends : Ends q q[0] q[q.length-1] := by
    constructor
    · simp [List.head?_eq_getElem?, show 0 < q.length by omega]
    · simp [List.getLast?_eq_getElem?, show q.length - 1 < q.length by omega]
  have close := hq.2.2 _ _ ends
  have closeEdge : CycleEdge q q[q.length-1] q[0] := Or.inr (Or.inr ends)
  have neq (i j : ℕ) (hi : i < q.length) (hj : j < q.length) (hne : i ≠ j) :
      q[i] ≠ q[j] := by
    intro h
    exact hne ((List.getElem_inj hq.2.1.2.1).mp h)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  by_cases hi₀ : i = 0
  · subst i
    refine ⟨q[1], List.getElem_mem (by omega), q[q.length-1], List.getElem_mem (by omega),
      neq 1 (q.length-1) (by omega) (by omega) (by omega),
      (step 0 (by omega)).1, close.symm, (step 0 (by omega)).2,
      endgame_cycleEdge_symm closeEdge⟩
  · by_cases hil : i + 1 = q.length
    · have he : i = q.length - 1 := by omega
      refine ⟨q[i-1], List.getElem_mem (by omega), q[0], List.getElem_mem (by omega),
        neq (i-1) 0 (by omega) (by omega) (by omega), ?_, ?_, ?_, ?_⟩
      · simpa only [show i-1+1 = i by omega] using (step (i-1) (by omega)).1.symm
      · simpa only [he] using close
      · simpa only [show i-1+1 = i by omega] using endgame_cycleEdge_symm (step (i-1) (by omega)).2
      · simpa only [he] using closeEdge
    · refine ⟨q[i-1], List.getElem_mem (by omega), q[i+1], List.getElem_mem (by omega),
        neq (i-1) (i+1) (by omega) (by omega) (by omega), ?_,
        (step i (by omega)).1, ?_, (step i (by omega)).2⟩
      · simpa only [show i-1+1 = i by omega] using (step (i-1) (by omega)).1.symm
      · simpa only [show i-1+1 = i by omega] using endgame_cycleEdge_symm (step (i-1) (by omega)).2

-- Step 4: e:cycle-property, including independence of the complement.
theorem endgame_step4_cycles (D D₀ : Finset V)
    (hl : Setup.EndgameLocal G D D₀)
    (hs : ∀ K ∈ components G (D \ D₀), K.card = 1) :
    Setup.EndgameResidual G D D₀ := by
  classical
  have single (v : V) (hv : v ∈ D \ D₀) : {v} ∈ components G (D \ D₀) := by
    obtain ⟨K, hK, hvK⟩ := component_cover (D \ D₀) v hv
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hs K hK)
    have he : v = w := by simpa [hw] using hvK
    simpa only [hw, ← he] using hK
  have hind : Independent G (D \ D₀) := by
    intro a ha b hb hab
    have hb' := (Finset.mem_filter.mp (single a ha)).2.2.2
      a (Finset.mem_singleton_self a) b hb hab
    have he : b = a := Finset.mem_singleton.mp hb'
    exact hab.ne he.symm
  have neighbor : ∀ c, CycleList G c → c.toFinset ⊆ D →
      ∀ v ∈ c, ∃ w ∈ c, w ∈ D₀ ∧ CycleEdge c v w := by
    intro c hc hcD v hv
    obtain ⟨a, ha, b, hb, hab, hva, hvb, hca, hcb⟩ := endgame_cycle_two_neighbors hc hv
    by_cases ha₀ : a ∈ D₀
    · exact ⟨a, ha, ha₀, hca⟩
    by_cases hb₀ : b ∈ D₀
    · exact ⟨b, hb, hb₀, hcb⟩
    have haout := Finset.mem_sdiff.mpr ⟨hcD (List.mem_toFinset.mpr ha), ha₀⟩
    have hbout := Finset.mem_sdiff.mpr ⟨hcD (List.mem_toFinset.mpr hb), hb₀⟩
    have hv₀ : v ∈ D₀ := by
      by_contra hv₀
      exact hind v (Finset.mem_sdiff.mpr ⟨hcD (List.mem_toFinset.mpr hv), hv₀⟩) a haout hva
    have collar (u : V) (hvu : G.Adj v u) : v ∈ boundary G {u} ∩ D₀ := by
      refine Finset.mem_inter.mpr ⟨?_, hv₀⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_singleton]
        exact ⟨hvu.ne, u, rfl, hvu⟩⟩
    have hd := hl.disjoint {a} (single a haout) {b} (single b hbout) (by simpa using hab)
    exact (Finset.disjoint_left.mp hd (collar a hva) (collar b hvb)).elim
  refine ⟨hl, hs, hind, neighbor, ?_⟩
  intro c hc hcD
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hc.2.1.1
  obtain ⟨w, hw, hw₀, _⟩ := neighbor c hc hcD v hv
  obtain ⟨u, _, hu₀, hwu⟩ := neighbor c hc hcD w hw
  exact ⟨w, hw₀, u, hu₀, hwu⟩

/-- The independence bound forces the third edge when the other two are absent. -/
theorem endgame_forced_edge (A : Finset V) (hi : independenceNumber G A ≤ 2)
    (a b c : V) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnab : ¬ G.Adj a b) (hnbc : ¬ G.Adj b c) : G.Adj a c := by
  classical
  by_contra hnac
  have hind : Independent G {a, b, c} := by
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp_all [SimpleGraph.adj_comm]
  have hmem : {a, b, c} ∈ A.powerset.filter (Independent G) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc), hind⟩
  have hle : ({a, b, c} : Finset V).card ≤ independenceNumber G A := Finset.le_sup hmem
  have hcard : ({a, b, c} : Finset V).card = 3 := by simp [hab, hac, hbc]
  omega

theorem endgame_U_clique (s : Setup G) (D₀ : Finset V) (c : List V)
    (hi : independenceNumber G D₀ ≤ 2) (hd : ∃ d ∈ c, d ∈ D₀) :
    Clique G (s.endgameU D₀ c) := by
  obtain ⟨d, hdc, hd₀⟩ := hd
  intro a ha b hb hab
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have had : a ≠ d := fun he => (Finset.mem_sdiff.mp ha'.1).2
    (List.mem_toFinset.mpr (he ▸ hdc))
  have hbd : b ≠ d := fun he => (Finset.mem_sdiff.mp hb'.1).2
    (List.mem_toFinset.mpr (he ▸ hdc))
  exact endgame_forced_edge D₀ hi a d b (Finset.mem_sdiff.mp ha'.1).1 hd₀
    (Finset.mem_sdiff.mp hb'.1).1 had hab hbd.symm (ha'.2 d hdc)
    (fun h => hb'.2 d hdc h.symm)

-- Step 5: two-cycle surgery excludes short intervals and all C₁ contacts.
theorem endgame_step5_interiors (s : Setup G) (hm : MinimumOrder G)
    (D H₁ D₀ : Finset V) (hD : s.ResidualComponent D)
    (hc : s.BoundaryClassification D H₁) (hp : s.EndgamePairing D)
    (hmask : s.EndgameMask D D₀) (hr : Setup.EndgameResidual G D D₀)
    (c : List V) (hc₁ : c ∈ s.cover.cycles) (hcD : c.toFinset ⊆ D)
    (hi : ∀ x ∈ s.X₂ D, ∀ t ∈ s.intervals,
      ∀ v ∈ (s.interval t).toFinset \ s.portals t, G.Adj x v → v ∈ D) :
    s.EndgameInteriors D D₀ c := by
  have cvalid := s.cover.cycles_valid c hc₁
  have cross {p v a b : V} (hpQ : p ∈ s.Q₀) (ha : a ∈ c)
      (hpv : s.factor.graph.Adj (some p) (some v)) (hab : CycleEdge c a b)
      (hpa : G.Adj p a) (hvb : G.Adj v b) : False := by
    exact endgame_no_cross_merge s hc₁ (by simp [hpQ]) ha hpv
      ((s.factor_edges _ _).mpr (Or.inr ⟨c, hc₁, endgame_cycleEdge_map hab⟩)) hpa hvb
  have contact {p v : V} {t : ℕ × ℕ} (ht : t ∈ s.intervals)
      (hpX : p ∈ s.X₂ D) (hpQ : p ∈ s.Q₀)
      (hv : v ∈ (s.interval t).toFinset \ s.portals t)
      (he : s.factor.graph.Adj (some p) (some v)) : v ∈ s.endgameU D₀ c := by
    have heG : G.Adj p v := s.factor.subgraph he
    have hvD := hi p hpX t ht v hv heG
    have hv₀ : v ∈ D₀ := by
      rw [← hmask.common p hpX]
      exact Finset.mem_filter.mpr ⟨hvD, heG⟩
    have hvQ : v ∈ s.Q₀ := List.mem_toFinset.mp
      (Finset.mem_sdiff.mp (interval_mem s ht
        (List.mem_toFinset.mp (Finset.mem_sdiff.mp hv).1))).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hv₀, ?_⟩, ?_⟩
    · exact fun hvc => Finset.disjoint_left.mp (setup_cycle_disjoint s hc₁)
        (List.mem_toFinset.mpr hvQ) hvc
    · intro b hb hvb
      obtain ⟨a, ha, ha₀, hba⟩ := hr.cycle_neighbor c cvalid hcD b hb
      have hpa : G.Adj p a := (Finset.mem_filter.mp
        ((hmask.common p hpX).symm ▸ ha₀)).2
      exact cross hpQ ha he (endgame_cycleEdge_symm hba) hpa hvb
  have intervals : ∀ t ∈ s.pairedIntervals D, ∃ x u : V, ∃ l : List V,
      s.interval t = x :: (l ++ [u]) ∧ l ≠ [] ∧ l.toFinset ⊆ D ∧
      x ∈ s.X₂ D ∧ u ∈ s.X₂ D ∧
      (∀ v, l.head? = some v → v ∈ s.endgameU D₀ c) ∧
      (∀ v, l.getLast? = some v → v ∈ s.endgameU D₀ c) := by
    intro t ht
    have ht' := (Finset.mem_filter.mp ht).2.1
    obtain ⟨x, tail, htail⟩ : ∃ x tail, s.interval t = x :: tail :=
      List.exists_cons_of_ne_nil (by intro he; have := ht'.2; simp [he] at this)
    have htailne : tail ≠ [] := by intro he; have := ht'.2; simp [htail, he] at this
    obtain ⟨u, lrev, hlrev⟩ := List.exists_cons_of_ne_nil
      (show tail.reverse ≠ [] by simpa using htailne)
    have htail' : tail = lrev.reverse ++ [u] := by
      simpa using congrArg List.reverse hlrev
    let l := lrev.reverse
    have heq : s.interval t = x :: (l ++ [u]) := by rw [htail, htail']
    have portals : s.portals t = {x,u} := by
      simp only [Setup.portals, heq, List.head?_cons]
      have hh : (x :: (l ++ [u])).getLast? = some u := by
        change ((x :: l) ++ [u]).getLast? = _
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
      simp [hh]
    have hx := (Finset.mem_filter.mp ht).2.2 (show x ∈ s.portals t by simp [portals])
    have hu := (Finset.mem_filter.mp ht).2.2 (show u ∈ s.portals t by simp [portals])
    have hsub : (s.interval t).toFinset ⊆ s.W := fun _ hv =>
      (Finset.mem_sdiff.mp (interval_mem s ht'.1 (List.mem_toFinset.mp hv))).1
    have hxQ : x ∈ s.Q₀ := List.mem_toFinset.mp (hsub (by simp [heq]))
    have huQ : u ∈ s.Q₀ := List.mem_toFinset.mp (hsub (by simp [heq]))
    have hnd : (x :: (l ++ [u])).Nodup := heq ▸ (interval_infix s t).sublist.nodup
      s.cover.path_valid.2.1
    have hchain := endgame_interval_factor_chain s t
    rw [heq] at hchain
    simp only [List.map_cons, List.map_append] at hchain
    have hlne : l ≠ [] := by
      intro hl
      obtain ⟨a, ha₀, b, hb₀, hab⟩ := hr.cycle_edge c cvalid hcD
      have hpv : s.factor.graph.Adj (some x) (some u) := by simpa [hl] using hchain
      exact cross hxQ (cycleEdge_mem hab).1 hpv hab
        (Finset.mem_filter.mp ((hmask.common x hx).symm ▸ ha₀)).2
        (Finset.mem_filter.mp ((hmask.common u hu).symm ▸ hb₀)).2
    have interior (v : V) (hv : v ∈ l) :
        v ∈ (s.interval t).toFinset \ s.portals t := by
      have hvx : v ≠ x := fun h => (List.nodup_cons.mp hnd).1 (by simp [← h, hv])
      have hvu : v ≠ u := fun h => (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2
        v hv u (by simp) h
      simp [heq, portals, hv, hvx, hvu]
    have first : ∀ v, l.head? = some v → v ∈ s.endgameU D₀ c := by
      intro v hv
      apply contact ht'.1 hx hxQ (interior v (List.mem_of_mem_head? hv))
      have hh := (List.isChain_cons.mp hchain).1
      apply hh
      simp [List.head?_map, List.head?_append, hv]
    have last : ∀ v, l.getLast? = some v → v ∈ s.endgameU D₀ c := by
      intro v hv
      apply contact ht'.1 hu huQ (interior v (List.mem_of_mem_getLast? hv))
      have hh := (List.isChain_append.mp (List.isChain_cons.mp hchain).2).2.2
      exact (hh (some v) (by simp [List.getLast?_map, hv]) (some u) (by simp)).symm
    have hlpath : PathList G l := by
      refine ⟨hlne, (List.nodup_append.mp (List.nodup_cons.mp hnd).2).1, ?_⟩
      have hcI := (s.cover.path_valid.2.2.drop t.1).take (t.2-t.1)
      change (s.interval t).IsChain G.Adj at hcI
      rw [heq] at hcI
      exact (List.isChain_append.mp (List.isChain_cons.mp hcI).2).1
    obtain ⟨v,w,p,hp,_⟩ := pathList_to_walk hlpath
    have hconn : ConnectedOn G l.toFinset := by
      have hh := p.connected_induce_support
      change (G.induce {z | z ∈ p.support}).Connected at hh
      rw [hp] at hh
      have hset : (↑l.toFinset : Set V) = {z | z ∈ l} := by ext z; simp
      change (G.induce (↑l.toFinset : Set V)).Connected
      rw [hset]
      exact hh
    have hvhead : l.head? = some v := by rw [← hp]; simp [List.head?_eq_some_head]
    have hvD := hmask.subset (Finset.mem_sdiff.mp (Finset.mem_filter.mp (first v hvhead)).1).1
    have hlD : l.toFinset ⊆ D := connected_subset_closed hconn
      ⟨v, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_of_mem_head? hvhead), hvD⟩⟩
      (fun a ha b hb hab => (Finset.mem_filter.mp hD.1).2.2.2 a ha b
        (endgame_interior_ambient s ht'.1 (interior b (List.mem_toFinset.mp hb))) hab)
    exact ⟨x,u,l,heq,hlne,hlD,hx,hu,first,last⟩
  obtain ⟨x,hx⟩ := hc.2.2.2.2.2.2.1
  have hxcover : x ∈ (s.pairedIntervals D).biUnion s.portals := hp.cover ▸ hx
  obtain ⟨t,ht,_⟩ := Finset.mem_biUnion.mp hxcover
  obtain ⟨_,_,l,_,hl,_,_,_,hf,_⟩ := intervals t ht
  obtain ⟨v,vs,hvs⟩ := List.exists_cons_of_ne_nil hl
  have hn : (s.endgameU D₀ c).Nonempty := ⟨v,hf v (by simp [hvs])⟩
  obtain ⟨a,ha,b,hb,hab⟩ := hr.cycle_edge c cvalid hcD
  exact ⟨hn, endgame_U_clique s D₀ c hr.geometry.independence
    ⟨a,(cycleEdge_mem hab).1,ha⟩, intervals⟩

-- Step 6 observation: a neighbor of U outside U and C₁ meets C₁.
theorem endgame_step6_observation (s : Setup G) (D D₀ : Finset V)
    (hr : Setup.EndgameResidual G D D₀) (c : List V)
    (hc : CycleList G c) (hcD : c.toFinset ⊆ D)
    (y : V) (hy : y ∈ D \ (s.endgameU D₀ c ∪ c.toFinset))
    (a : V) (ha : a ∈ s.endgameU D₀ c) (hay : G.Adj a y) :
    ∃ v ∈ c, G.Adj y v := by
  classical
  obtain ⟨hyD, hyout⟩ := Finset.mem_sdiff.mp hy
  have hyU : y ∉ s.endgameU D₀ c := fun h => hyout (Finset.mem_union_left _ h)
  have hyc : y ∉ c.toFinset := fun h => hyout (Finset.mem_union_right _ h)
  have ha₀ : a ∈ D₀ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1
  have hac : ∀ v ∈ c, ¬ G.Adj a v := (Finset.mem_filter.mp ha).2
  by_cases hy₀ : y ∈ D₀
  · by_contra! hn
    exact hyU (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy₀, hyc⟩, hn⟩)
  · obtain ⟨K, hK, hyK⟩ := component_cover (D \ D₀) y (Finset.mem_sdiff.mpr ⟨hyD, hy₀⟩)
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hr.singleton K hK)
    have hyz : y = z := by simpa [hz] using hyK
    subst z
    have hsingle : ({y} : Finset V) ∈ components G (D \ D₀) := hz ▸ hK
    have hacollar : a ∈ boundary G {y} ∩ D₀ := by
      refine Finset.mem_inter.mpr ⟨?_, ha₀⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_singleton]
        exact ⟨hay.ne, y, rfl, hay⟩⟩
    obtain ⟨d, hd₀, e, he₀, hde⟩ := hr.cycle_edge c hc hcD
    have hdmem : d ∈ c := by
      rcases hde with h | h | h
      · rcases h with h | h
        · exact (List.of_mem_zip h).1
        · exact List.mem_of_mem_tail (List.of_mem_zip h).2
      · exact List.mem_of_mem_head? h.1
      · exact List.mem_of_mem_getLast? h.2
    have hdcollar : d ∈ boundary G {y} ∩ D₀ := by
      by_contra hn
      exact hac d hdmem ((hr.geometry.collars {y} hsingle).2
        a hacollar d (Finset.mem_sdiff.mpr ⟨hd₀, hn⟩))
    exact ⟨d, hdmem, (hr.geometry.cliques {y} hsingle).2.1
      y (Finset.mem_singleton_self _) d hdcollar⟩

/-- A replacement cycle and its exact reduction in the number of factor components.
The remaining factor edges are supplied by the surgery proof, not by Setup. -/
def EndgameReduction (s : Setup G) (q : List (Option V)) (drop : ℕ) : Prop :=
  CycleList (plus G) q ∧ ∃ F' : TwoFactor (plus G), F'.count + drop = s.factor.count

/-- Three oriented paths with the three joining edges form the displayed cycle.
This checks the list surgery common to 6A, 6B(i), and 6B(ii)-nonedge. -/
theorem endgame_three_path_sequence (A B C : List V) (a b c d e f : V)
    (hA : PathList G A) (hB : PathList G B) (hC : PathList G C)
    (heA : Ends A a b) (heB : Ends B c d) (heC : Ends C e f)
    (hnd : (A ++ B ++ C).Nodup) (hlen : 3 ≤ (A ++ B ++ C).length)
    (hbc : G.Adj b c) (hde : G.Adj d e) (hfa : G.Adj f a) :
    CycleList G (A ++ B ++ C) := by
  have hab : (A ++ B).IsChain G.Adj := by
    apply List.isChain_append.mpr
    refine ⟨hA.2.2, hB.2.2, ?_⟩
    intro x hx y hy
    have hx' : b = x := by simpa [heA.2] using hx
    have hy' : c = y := by simpa [heB.1] using hy
    simpa [← hx', ← hy'] using hbc
  have he : Ends (A ++ B ++ C) a f := by
    constructor
    · simp [List.head?_append, heA.1]
    · simp [List.getLast?_append, heC.2]
  refine ⟨hlen, ⟨by simp [hA.1], hnd, ?_⟩, ?_⟩
  · apply List.isChain_append.mpr
    refine ⟨hab, hC.2.2, ?_⟩
    intro x hx y hy
    have hx' : d = x := by simpa [List.getLast?_append, heB.2] using hx
    have hy' : e = y := by simpa [heC.1] using hy
    simpa [← hx', ← hy'] using hde
  · intro x y hxy
    have hx : a = x := Option.some.inj (he.1.symm.trans hxy.1)
    have hy : f = y := Option.some.inj (he.2.symm.trans hxy.2)
    simpa [← hx, ← hy] using hfa

/-- Equation e:merge-6a, omitting the repeated final a. -/
theorem endgame_merge6A_sequence (Q₁ Q₂ L₁ : List V) (u a y w cstar c : V)
    (hQ₁ : PathList G Q₁) (hQ₂ : PathList G Q₂) (hL₁ : PathList G L₁)
    (he₁ : Ends Q₁ u a) (he₂ : Ends Q₂ y w) (heL : Ends L₁ cstar c)
    (hnd : (Q₁.reverse ++ L₁ ++ Q₂).Nodup)
    (hlen : 3 ≤ (Q₁.reverse ++ L₁ ++ Q₂).length)
    (huc : G.Adj u cstar) (hcy : G.Adj c y) (hwa : G.Adj w a) :
    CycleList G (Q₁.reverse ++ L₁ ++ Q₂) := by
  apply endgame_three_path_sequence _ _ _ a u cstar c y w
    (reverse_pathList hQ₁) hL₁ hQ₂ ?_ heL he₂ hnd hlen huc hcy hwa
  simpa only [Ends, List.head?_reverse, List.getLast?_reverse] using And.symm he₁

/-- The two-cycle branch e:merge-6bii-edge, including the count reduction. -/
theorem endgame_merge6Bii_edge (s : Setup G) (L₁ Lj : List (Option V))
    (c cstar y' y : Option V)
    (h₁ : CycleList s.factor.graph L₁) (hj : CycleList s.factor.graph Lj)
    (he₁ : Ends L₁ c cstar) (hej : Ends Lj y' y)
    (hd : Disjoint L₁.toFinset Lj.toFinset)
    (he : (plus G).Adj cstar y') (hyc : (plus G).Adj y c) :
    EndgameReduction s (L₁ ++ Lj) 1 := by
  have path {l : List (Option V)} (h : PathList s.factor.graph l) :
      PathList (plus G) l :=
    ⟨h.1, h.2.1, h.2.2.imp (fun _ _ e => s.factor.subgraph e)⟩
  exact ⟨two_cycle_sequence L₁ Lj c cstar y' y (path h₁.2.1) (path hj.2.1)
    he₁ hej h₁.1 hj.1 hd he hyc,
    two_cycle_merge s.factor L₁ Lj c cstar y' y h₁ hj he₁ hej hd he hyc⟩





theorem endgame_reduction_impossible (s : Setup G) (q : List (Option V))
    (n : ℕ) (hn : 0 < n) (h : EndgameReduction s q n) : False := by
  obtain ⟨F', he⟩ := h.2
  have := s.minimal F'
  omega
end
end K3

-- Package axiom audit.
#print axioms K3.endgame_pairing_of_partner
#print axioms K3.endgame_step1_pairing
#print axioms K3.endgame_step2_common_mask
#print axioms K3.interior_neighbors
#print axioms K3.endgame_step3_Y_empty
#print axioms K3.endgame_boundary_card
#print axioms K3.endgame_pair_card
#print axioms K3.endgame_step3_boundary
#print axioms K3.endgame_step4_local
#print axioms K3.endgame_cut_no_hub
#print axioms K3.endgame_outside_mask_neighbors
#print axioms K3.endgame_step4_singletons
#print axioms K3.endgame_cycleEdge_symm
#print axioms K3.endgame_cycle_two_neighbors
#print axioms K3.endgame_step4_cycles
#print axioms K3.endgame_forced_edge
#print axioms K3.endgame_U_clique
#print axioms K3.endgame_step5_interiors
#print axioms K3.endgame_step6_observation
#print axioms K3.endgame_three_path_sequence
#print axioms K3.endgame_merge6A_sequence
#print axioms K3.endgame_merge6Bii_edge
#print axioms K3.endgame_reduction_impossible

#print axioms K3.endgame_partner_mem
#print axioms K3.endgame_mask_of_pairwise
#print axioms K3.endgame_deleted_edge
#print axioms K3.endgame_no_cross_merge
#print axioms K3.endgame_clique_cycle_mask_card

#print axioms K3.endgame_classified_pair
