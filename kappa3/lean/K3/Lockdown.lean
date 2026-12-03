/- Minimum-order structure, k3hand/sec2_structure.tex:640–791.
Original implementation; no copied Lean proofs. -/
import K3.Shortfall
import K3.Transport
namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

-- A finite cut always exists, using the complete-graph convention.
private theorem cut_orders_nonempty (G : SimpleGraph V) [Nonempty V] :
    {k | ∃ S : Finset V, S.card = k ∧
      (¬ (G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}.Nonempty := by
  classical
  let v : V := Classical.choice inferInstance
  exact ⟨_, Finset.univ.erase v, rfl, Or.inr (by simp)⟩

theorem vertexConnectivity_lt_card (G : SimpleGraph V) [Nonempty V] :
    vertexConnectivity G < Fintype.card V := by
  classical
  have hp := Fintype.card_pos (α := V)
  unfold vertexConnectivity
  split_ifs with h
  · omega
  · have hle : sInf {k | ∃ S : Finset V, S.card = k ∧
        (¬ (G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)} ≤
        Fintype.card V - 1 := by
      let v : V := Classical.choice inferInstance
      exact csInf_le' ⟨Finset.univ.erase v, by simp, Or.inr (by simp)⟩
    omega

-- The pinned minimum-cut definition agrees with its deletion formulation.
theorem isKConnected_iff_le_vertexConnectivity (G : SimpleGraph V) (k : ℕ)
    [Nonempty V] : IsKConnected G k ↔ k ≤ vertexConnectivity G := by
  classical
  constructor
  · rintro ⟨hk, hcuts⟩
    unfold vertexConnectivity
    split_ifs with h
    · omega
    · apply le_csInf (cut_orders_nonempty G)
      rintro n ⟨S, rfl, hS⟩
      rcases hS with hS | hS
      · by_contra h
        exact hS (hcuts S (by omega))
      · omega
  · intro hk
    refine ⟨lt_of_le_of_lt hk (vertexConnectivity_lt_card G), ?_⟩
    intro S hS
    by_contra hc
    have hsmall : ¬ Fintype.card V ≤ 1 := by
      intro hh
      have hz : vertexConnectivity G = 0 := by simp [vertexConnectivity, hh]
      omega
    have hle : vertexConnectivity G ≤ S.card := by
      rw [vertexConnectivity, if_neg hsmall]
      exact csInf_le' ⟨S, rfl, Or.inl hc⟩
    omega

private noncomputable def deletionCutIso (a : V)
    (S : Finset ↥({a}ᶜ : Set V)) :
    (G.induce ({a}ᶜ : Set V)).induce ((S : Set ↥({a}ᶜ : Set V))ᶜ) ≃g
      G.induce ((↑(insert a (S.image Subtype.val)) : Set V)ᶜ) where
  toEquiv := Equiv.ofBijective (fun x => ⟨x.val.val, by
    simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_image]
    rintro (ha | ⟨y, hy, he⟩)
    · exact x.val.property ha
    · exact x.property (Subtype.val_injective he ▸ hy)⟩)
    ⟨fun x y h => by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : ↥((↑(insert a (S.image Subtype.val)) : Set V)ᶜ) => z.val) h, by
      rintro ⟨x, hx⟩
      have hx' : x ≠ a ∧ ∀ y ∈ S, (y : V) ≠ x := by
        simpa only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_image, not_or, not_exists, not_and] using hx
      refine ⟨⟨⟨x, hx'.1⟩, ?_⟩, rfl⟩
      intro hm
      exact hx'.2 ⟨x, hx'.1⟩ hm rfl⟩
  map_rel_iff' := Iff.rfl

theorem isKConnected_delete_vertex (a : V) (k : ℕ)
    (hk : IsKConnected G (k + 1)) :
    IsKConnected (G.induce ({a}ᶜ : Set V)) k := by
  classical
  have hcard : Fintype.card ↥({a}ᶜ : Set V) = Fintype.card V - 1 := by
    change Fintype.card {x : V // ¬ x ∈ ({a} : Set V)} = _
    rw [Fintype.card_subtype_compl]
    simp
  refine ⟨by rw [hcard]; have := hk.1; omega, ?_⟩
  intro S hS
  apply (deletionCutIso (G := G) a S).connected_iff.mpr
  apply hk.2
  have hi : a ∉ S.image Subtype.val := by simp
  rw [Finset.card_insert_of_notMem hi, Finset.card_image_of_injective _ Subtype.val_injective]
  omega

private theorem connected_delete_cut (a : V) (k : ℕ)
    (hk : IsKConnected (G.induce ({a}ᶜ : Set V)) k)
    (S : Finset V) (hS : S.card < k) :
    (G.induce ((↑(insert a S) : Set V)ᶜ)).Connected := by
  classical
  let T := S.preimage (Subtype.val : ↥({a}ᶜ : Set V) → V) Subtype.val_injective.injOn
  have hT : T.card < k := by
    have hsub : T.image Subtype.val ⊆ S := by
      rintro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_preimage.mp hy
    have hh := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hh
    omega
  have hc := (deletionCutIso (G := G) a T).connected_iff.mp (hk.2 T hT)
  have heq : insert a (T.image Subtype.val) = insert a S := by
    ext x
    by_cases hx : x = a
    · simp [hx]
    · simp [T, hx]
  rwa [heq] at hc

private noncomputable def trueTwinSwap (a b : V) (ht : Setup.TrueTwins (G := G) a b) :
    G ≃g G where
  toEquiv := Equiv.swap a b
  map_rel_iff' := by
    intro x y
    by_cases hxa : x = a <;> by_cases hxb : x = b <;>
      by_cases hya : y = a <;> by_cases hyb : y = b
    all_goals subst_vars
    all_goals simp_all [Equiv.swap_apply_of_ne_of_ne, ht.1, ht.1.symm, ht.2.1,
      ht.2.1.symm, ht.2.2, G.adj_comm]
    exact (ht.2.2 x hxa hxb).symm.trans (G.adj_comm _ _)

-- Adding a true twin preserves every positive connectivity lower bound.
theorem isKConnected_of_trueTwin_delete (a b : V)
    (ht : Setup.TrueTwins (G := G) a b) (k : ℕ)
    (hk : IsKConnected (G.induce ({a}ᶜ : Set V)) k) : IsKConnected G k := by
  classical
  have hcard := Fintype.card_subtype_le (p := fun x : V => x ∈ ({a}ᶜ : Set V))
  refine ⟨hk.1.trans_le hcard, ?_⟩
  intro S hS
  have hca := connected_delete_cut a k hk S hS
  by_cases ha : a ∈ S
  · rw [Finset.insert_eq_of_mem ha] at hca
    exact hca
  by_cases hb : b ∈ S
  · let e := trueTwinSwap a b ht
    let e' : G.induce ({a}ᶜ : Set V) ≃g G.induce ({b}ᶜ : Set V) :=
      Transport.induceIso e _ _ (by
        intro x
        change x ≠ a ↔ Equiv.swap a b x ≠ b
        exact not_congr (by simpa using ((Equiv.swap a b).injective.eq_iff (a := x) (b := a)).symm))
    have hkb : IsKConnected (G.induce ({b}ᶜ : Set V)) k := by
      refine ⟨?_, ?_⟩
      · rw [← Fintype.card_congr e'.toEquiv]
        exact hk.1
      · intro T hT
        let U := T.image e'.symm
        have hU : U.card < k := by simpa only [U, Finset.card_image_of_injective _ e'.symm.injective] using hT
        exact (Transport.induceIso e' ((↑U : Set _)ᶜ) ((↑T : Set _)ᶜ)
          (by
            intro x
            simp only [Set.mem_compl_iff, Finset.mem_coe, U, Finset.mem_image]
            constructor
            · intro hn hm; exact hn ⟨e' x, hm, e'.symm_apply_apply x⟩
            · rintro hn ⟨y, hy, he⟩
              exact hn (by simpa [← he] using hy))).connected_iff.mp (hk.2 U hU)
    have hc := connected_delete_cut b k hkb S hS
    rw [Finset.insert_eq_of_mem hb] at hc
    exact hc
  · have hsingle := (singleton_tree (G := G) a).connected.preconnected
    have hba : b ∈ ((↑(insert a S) : Set V)ᶜ) := by simp [hb, ht.1.symm]
    have hc := connected_induce_union hsingle hca.preconnected (by simp : a ∈ (↑({a} : Finset V) : Set V))
      hba ht.2.1
    have heq : (↑({a} : Finset V) : Set V) ∪ (↑(insert a S) : Set V)ᶜ = (↑S : Set V)ᶜ := by
      ext x
      simp only [Set.mem_union, Finset.mem_singleton, Set.mem_compl_iff,
        Finset.mem_coe, Finset.mem_insert]
      by_cases hx : x = a <;> simp_all
    rwa [heq] at hc

theorem traceable_of_trueTwin_delete (a b : V)
    (ht : Setup.TrueTwins (G := G) a b)
    (hp : Traceable (G.induce ({a}ᶜ : Set V))) : Traceable G := by
  classical
  obtain ⟨u, v, p, hp⟩ := hp
  let e : G.induce ({a}ᶜ : Set V) ↪g G := SimpleGraph.Embedding.induce _
  let q := p.map e.toHom
  have hpath : q.IsPath := hp.isPath.map e.injective
  have hna : a ∉ q.support := by
    simp only [q, Walk.support_map, List.mem_map]
    rintro ⟨x, _, hx⟩
    exact x.property hx
  have hmem (x : V) (hx : x ≠ a) : x ∈ q.support := by
    simp only [q, Walk.support_map, List.mem_map]
    exact ⟨⟨x, hx⟩, hp.mem_support _, rfl⟩
  obtain ⟨l, r, hq⟩ := List.mem_iff_append.mp (hmem b ht.1.symm)
  have hnodup := hpath.support_nodup
  have hchain := q.isChain_adj_support
  rw [hq] at hnodup hchain hna
  apply spanning_pathList_traceable (q := l ++ a :: b :: r)
  · refine ⟨by simp, ?_, ?_⟩
    · simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append] at *
      aesop
    · obtain ⟨hl, hr, hj⟩ := List.isChain_append.mp hchain
      refine List.isChain_append.mpr ⟨hl, List.isChain_cons_cons.mpr ⟨ht.2.1, hr⟩, ?_⟩
      intro x hx y hy
      have hy' : y = a := by simpa using hy.symm
      subst y
      have hxb : G.Adj x b := hj x hx b (by simp)
      exact ((ht.2.2 x (by
        intro h; subst x
        exact hna (List.mem_append_left _ (List.mem_of_mem_getLast? hx))) hxb.ne).mpr hxb.symm).symm
  · intro x
    by_cases hx : x = a
    · simp [hx]
    · have hm := hmem x hx
      rw [hq] at hm
      simpa only [List.mem_append, List.mem_cons] using
        (show x ∈ l ∨ x = a ∨ x = b ∨ x ∈ r from by
          simp only [List.mem_append, List.mem_cons] at hm
          tauto)

-- Use minimum order only with the exact connectivity-three hypothesis.
theorem minimumOrder_smaller_traceable (hm : MinimumOrder G)
    {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (hcard : Fintype.card W < Fintype.card V) (hc : H.Connected)
    (hk : vertexConnectivity H = 3) (ht : largestInducedTreeSize H ≤ 5) :
    Traceable H := by
  by_contra hn
  obtain ⟨J, hJ⟩ := Transport.counterexample_on_fin ⟨hc, hk, ht, hn⟩
  exact hm.2 _ hcard J hJ

theorem true_twin_deletion_connectivity (hm : MinimumOrder G) (a b : V)
    (ht : Setup.TrueTwins (G := G) a b) :
    vertexConnectivity (G.induce ({a}ᶜ : Set V)) = 2 := by
  classical
  letI : Nonempty V := ⟨a⟩
  letI : Nonempty ↥({a}ᶜ : Set V) := ⟨⟨b, ht.1.symm⟩⟩
  have hk : IsKConnected G 3 :=
    (isKConnected_iff_le_vertexConnectivity G 3).mpr hm.1.2.1.ge
  have hlo : 2 ≤ vertexConnectivity (G.induce ({a}ᶜ : Set V)) :=
    (isKConnected_iff_le_vertexConnectivity _ 2).mp (isKConnected_delete_vertex a 2 hk)
  have hhi : vertexConnectivity (G.induce ({a}ᶜ : Set V)) ≤ 3 := by
    rw [← hm.1.2.1]
    apply (isKConnected_iff_le_vertexConnectivity _ _).mp
    exact isKConnected_of_trueTwin_delete a b ht _
      ((isKConnected_iff_le_vertexConnectivity _ _).mpr le_rfl)
  have hne : vertexConnectivity (G.induce ({a}ᶜ : Set V)) ≠ 3 := by
    intro heq
    have hc : (G.induce ({a}ᶜ : Set V)).Connected := by
      have hh := (isKConnected_delete_vertex a 2 hk).2 ∅ (by simp)
      apply (G.induce ({a}ᶜ : Set V)).induceUnivIso.connected_iff.mp
      have he : ((∅ : Finset ↥({a}ᶜ : Set V)) : Set ↥({a}ᶜ : Set V))ᶜ = Set.univ := by ext x; simp
      rw [he] at hh
      exact hh
    have hp := minimumOrder_smaller_traceable hm (G.induce ({a}ᶜ : Set V))
      (Fintype.card_subtype_lt (x := a) (by simp)) hc heq
      ((Transport.largestInducedTreeSize_le (SimpleGraph.Embedding.induce _)).trans hm.1.2.2.1)
    exact hm.1.2.2.2 (traceable_of_trueTwin_delete a b ht hp)
  omega

theorem setup_card_ge_five (s : Setup G) : 5 ≤ Fintype.card V := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ s.residual
  have hc3 := (s.cover.cycles_valid c hc).1
  have hcl := (List.sublist_flatten_of_mem hc).length_le
  have hlen := s.cover.partition.length_le_card
  simp only [List.length_append] at hlen
  have hp := s.path_long
  omega

private theorem complete_of_max_connectivity [Nonempty V]
    (hk : IsKConnected G (Fintype.card V - 1)) : ∀ x y : V, x ≠ y → G.Adj x y := by
  classical
  intro x y hxy
  let S : Finset V := Finset.univ \ {x,y}
  have hS : S.card < Fintype.card V - 1 := by
    have hn : 2 ≤ Fintype.card V := by
      have hh := Finset.card_le_univ ({x,y} : Finset V)
      simpa [hxy] using hh
    dsimp [S]
    rw [Finset.card_sdiff, Finset.inter_univ]
    simp only [Finset.card_univ, Finset.card_pair hxy]
    omega
  have hc := hk.2 S hS
  let x' : ↥((S : Set V)ᶜ) := ⟨x, by simp [S]⟩
  let y' : ↥((S : Set V)ᶜ) := ⟨y, by simp [S]⟩
  obtain ⟨z, hz⟩ := (hc x' y').nonempty_neighborSet_left
    (by intro he; exact hxy (congrArg Subtype.val he))
  have hzmem : z.val = x ∨ z.val = y := by
    have hz := z.property
    simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_not, Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz
  rcases hzmem with he | he
  · exact (hz.ne he.symm).elim
  · change G.Adj x z.val at hz
    rwa [he] at hz

private theorem traceable_of_complete [Nonempty V]
    (hc : ∀ x y : V, x ≠ y → G.Adj x y) : Traceable G := by
  classical
  let q := (Finset.univ : Finset V).toList
  apply spanning_pathList_traceable (q := q)
  · refine ⟨?_, Finset.nodup_toList _, ?_⟩
    · intro he
      let x : V := Classical.choice inferInstance
      have hx : x ∈ q := by simp [q]
      rw [he] at hx
      exact List.not_mem_nil hx
    · have hp : q.Pairwise (fun x y => x ≠ y) := (Finset.nodup_toList _)
      exact (hp.imp (fun {x y} h => hc x y h)).isChain
  · intro x; simp [q]

theorem counterexample_card_ge_five (h : Counterexample G) : 5 ≤ Fintype.card V := by
  letI := h.1.nonempty
  have hk := (isKConnected_iff_le_vertexConnectivity G 3).mpr h.2.1.ge
  by_contra hn
  have hc : Fintype.card V = 4 := by have := hk.1; omega
  have hk' : IsKConnected G (Fintype.card V - 1) := by simpa only [hc] using hk
  exact h.2.2.2 (traceable_of_complete (complete_of_max_connectivity hk'))

private theorem exists_actual_cut {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (k : ℕ) (hk : vertexConnectivity H = k)
    (hcard : k + 1 < Fintype.card W) :
    ∃ S : Finset W, S.card = k ∧ ¬ (H.induce ((S : Set W)ᶜ)).Connected := by
  classical
  letI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hh := Nat.sInf_mem (cut_orders_nonempty H)
  have hlarge : ¬ Fintype.card W ≤ 1 := by omega
  rw [vertexConnectivity, if_neg hlarge] at hk
  rw [hk] at hh
  obtain ⟨S, hS, hcut | hS'⟩ := hh
  · exact ⟨S, hS, hcut⟩
  · omega

private theorem component_meets_deleted_neighbor (a : V) (S : Finset V) (ha : a ∉ S)
    (hc : (G.induce ((S : Set V)ᶜ)).Connected)
    (K : Finset V) (hK : K ∈ components G (Finset.univ \ insert a S)) :
    (K ∩ (mask G Finset.univ a \ S)).Nonempty := by
  obtain ⟨x, hx⟩ := component_nonempty hK
  have hcomp := (Finset.mem_filter.mp hK).2
  have hxS : x ∉ S := by have := hcomp.1 hx; simp only [Finset.mem_sdiff,
    Finset.mem_insert, not_or] at this; exact this.2.2
  obtain ⟨p⟩ := hc (⟨x, hxS⟩ : ↥((S : Set V)ᶜ)) ⟨a, ha⟩
  have haK : a ∉ K := by
    intro hh
    have := hcomp.1 hh
    simp at this
  obtain ⟨d, _, hd, hd'⟩ := p.exists_boundary_dart
    {v | v.val ∈ K} hx haK
  have hda : d.snd.val = a := by
    by_contra hn
    apply hd'
    apply hcomp.2.2 d.fst.val hd d.snd.val
    · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, not_or, true_and]
      exact ⟨hn, d.snd.property⟩
    · exact d.adj
  refine ⟨d.fst.val, Finset.mem_inter.mpr ⟨hd, ?_⟩⟩
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, d.fst.property⟩
  have he : G.Adj d.snd.val d.fst.val := d.adj.symm
  rwa [hda] at he

-- s:twin-deletion, sec2_structure.tex:644–649.
-- S is in the original vertex type, avoiding nested subtype coercions.
theorem true_twin_deletion (hm : MinimumOrder G) (a b : V)
    (ht : Setup.TrueTwins (G := G) a b) :
    vertexConnectivity (G.induce ({a}ᶜ : Set V)) = 2 ∧
    ∃ S : Finset V, a ∉ S ∧ S.card = 2 ∧
      ¬ ConnectedOn G (Finset.univ \ (insert a S)) ∧
      ∀ K ∈ components G (Finset.univ \ (insert a S)),
        (K ∩ (mask G Finset.univ a \ S)).Nonempty := by
  classical
  have hk := true_twin_deletion_connectivity hm a b ht
  refine ⟨hk, ?_⟩
  have hn := counterexample_card_ge_five hm.1
  have hcard : Fintype.card ↥({a}ᶜ : Set V) = Fintype.card V - 1 := by
    change Fintype.card {x : V // ¬ x ∈ ({a} : Set V)} = _
    rw [Fintype.card_subtype_compl]
    simp
  obtain ⟨T, hT, hc⟩ := exists_actual_cut (G.induce ({a}ᶜ : Set V)) 2 hk (by omega)
  let S := T.image Subtype.val
  have ha : a ∉ S := by simp [S]
  have hs : S.card = 2 := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hT]
  refine ⟨S, ha, hs, ?_, ?_⟩
  · have hh := mt (deletionCutIso (G := G) a T).connected_iff.mpr hc
    have heq : (↑(Finset.univ \ insert a S) : Set V) = (↑(insert a S) : Set V)ᶜ := by
      ext x; simp
    change ¬ (G.induce (↑(Finset.univ \ insert a S) : Set V)).Connected
    rw [heq]
    exact hh
  · letI : Nonempty V := ⟨a⟩
    have hconn := ((isKConnected_iff_le_vertexConnectivity G 3).mpr
      hm.1.2.1.ge).2 S (by omega)
    exact component_meets_deleted_neighbor a S ha hconn


theorem treeOn_card_le_treeNumber {T H : Finset V} (ht : TreeOn G T) (hsub : T ⊆ H) :
    T.card ≤ treeNumber G H := by
  classical
  let U := T.preimage (Subtype.val : ↥(H : Set V) → V) Subtype.val_injective.injOn
  have himage : U.image Subtype.val = T := by
    ext x
    simp only [Finset.mem_image, U, Finset.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hsub hx⟩, hx, rfl⟩
  have he := Transport.embeddingInduceIso (SimpleGraph.Embedding.induce (G := G) (H : Set V)) U
  have hU : ((G.induce (H : Set V)).induce (U : Set _)).IsTree := by
    apply he.isTree_iff.mpr
    change (G.induce (↑(U.image Subtype.val) : Set V)).IsTree
    rw [himage]
    exact ht
  have hh := card_le_largestInducedTreeSize hU
  have hcard : U.card = T.card := by
    rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]
  simpa only [hcard, treeNumber] using hh

private theorem induced_four_tree {q : List V} (hq : InducedPath G q) (hlen : q.length = 4) :
    TreeOn G q.toFinset ∧ q.toFinset.card = 4 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, q = [a,b,c,d] := by
    rcases q with _ | ⟨a,q⟩; · simp at hlen
    rcases q with _ | ⟨b,q⟩; · simp at hlen
    rcases q with _ | ⟨c,q⟩; · simp at hlen
    rcases q with _ | ⟨d,q⟩; · simp at hlen
    have he : q = [] := by simpa using hlen
    subst q
    exact ⟨a,b,c,d,rfl⟩
  have hn := hq.1.2.1
  have hab : G.Adj a b := (hq.2 ⟨0, by simp⟩ ⟨1, by simp⟩).mpr (by simp)
  have hbc : G.Adj b c := (hq.2 ⟨1, by simp⟩ ⟨2, by simp⟩).mpr (by simp)
  have hcd : G.Adj c d := (hq.2 ⟨2, by simp⟩ ⟨3, by simp⟩).mpr (by simp)
  have hac : ¬ G.Adj a c := by simpa using (hq.2 ⟨0, by simp⟩ ⟨2, by simp⟩)
  have had : ¬ G.Adj a d := by simpa using (hq.2 ⟨0, by simp⟩ ⟨3, by simp⟩)
  have hbd : ¬ G.Adj b d := by simpa using (hq.2 ⟨1, by simp⟩ ⟨3, by simp⟩)
  have ht1 := (singleton_tree (G := G) a).induce_insert_of_unique_adj
    (z := b) (a := a) (by simpa using hab.ne.symm) (by simp) hab.symm (by simp)
  have ht2 := ht1.induce_insert_of_unique_adj (z := c) (a := b)
    (by simp_all [eq_comm]) (by simp) hbc.symm (by
      intro x hx hcx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact (hac hcx.symm).elim)
  have ht3 := ht2.induce_insert_of_unique_adj (z := d) (a := c)
    (by simp_all [eq_comm]) (by simp) hcd.symm (by
      intro x hx hdx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact (hbd hdx.symm).elim
      · exact (had hdx.symm).elim)
  refine ⟨?_, ?_⟩
  · have he : ([a,b,c,d] : List V).toFinset = insert d (insert c (insert b {a})) := by
      ext x; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil,
        Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [he]
    exact ht3
  · rw [List.toFinset_card_of_nodup hn]; rfl

-- Part (b), after the weight bound of part (a).
theorem boundary_large_component (s : Setup G)
    (hweights : ∀ H ∈ s.Hs, weight G H ≤ 2) :
    ∃ H ∈ s.Hs, 3 ≤ s.b H ∧ treeNumber G H = 4 ∧
      3 ≤ independenceNumber G H ∧ ¬ IsJoin G H := by
  obtain ⟨H, hH, hb⟩ := component_weight_shortfall s
  have hw := hweights H hH
  have hpos : 1 ≤ weight G H := by
    have hc := (Finset.mem_filter.mp hH).2.2.1
    haveI := hc.nonempty
    have hh := one_le_largestInducedTreeSize (G.induce (H : Set V))
    change 1 ≤ (treeNumber G H + 1) / 2
    change 1 ≤ treeNumber G H at hh
    omega
  have hb2 : 2 ≤ s.b H := by omega
  obtain ⟨hj, q, hq, hlen, hsub⟩ := split_not_join s H hH hb2
  obtain ⟨ht, hcard⟩ := induced_four_tree hq hlen
  have htree := treeOn_card_le_treeNumber ht hsub
  rw [hcard] at htree
  have htree4 : treeNumber G H = 4 := by unfold weight at hw; omega
  have hb3 : 3 ≤ s.b H := by unfold weight at hb; omega
  exact ⟨H, hH, hb3, htree4, three_blocks_independent s H hH hb3, hj⟩

-- A connected core meeting every component connects the whole induced graph.
private theorem connected_of_component_hits {S B : Finset V}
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

private theorem residual_anticomplete (s : Setup G) {D : Finset V}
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

private theorem residual_boundary (s : Setup G) {D : Finset V}
    (hD : s.ResidualComponent D) : boundary G D ⊆ s.Sall := by
  intro x hx
  obtain ⟨_, hxD, d, hd, he⟩ := Finset.mem_filter.mp hx
  have hxP : x ∉ s.P := fun hp => (residual_anticomplete s hD).2 d hd x hp he.symm
  by_contra hn
  apply hxD
  exact (Finset.mem_filter.mp hD.1).2.2.2 d hd x
    (by simp [hxP, hn]) he.symm

private theorem portals_subset_W (s : Setup G) : s.Sall ⊆ s.W := by
  intro x hx
  obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp hx
  have hxi : x ∈ s.interval t := by
    simp only [Setup.portals, List.mem_toFinset, List.mem_append, Option.mem_toList] at hx
    rcases hx with hx | hx
    · exact List.mem_of_head? hx
    · exact List.mem_of_getLast? hx
  exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hxi))

private theorem residual_card (s : Setup G) {D : Finset V}
    (hD : s.ResidualComponent D) : 3 ≤ D.card := by
  obtain ⟨c, hc, hsub⟩ := hD.2
  have hle := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (s.cover.cycles_valid c hc).2.1.2.1] at hle
  exact (s.cover.cycles_valid c hc).1.trans hle

private theorem residual_not_complete_clique (s : Setup G) (hm : MinimumOrder G)
    {D : Finset V} (hD : s.ResidualComponent D) :
    ¬ (Clique G D ∧ CompleteTo G D (boundary G D)) := by
  rintro ⟨hcl, hfull⟩
  obtain ⟨d, hd⟩ := component_nonempty hD.1
  have hn := residual_card s hD
  obtain ⟨e, he, hed⟩ : ∃ e ∈ D, e ≠ d := by
    by_contra hh
    have hs : D ⊆ {d} := by intro e he; simp only [Finset.mem_singleton]; by_contra hn; exact hh ⟨e, he, hn⟩
    have := Finset.card_le_card hs
    simp at this
    omega
  have hall : ∀ v ∈ D, ∀ x, x ≠ v → (G.Adj v x ↔ x ∈ D ∨ x ∈ boundary G D) := by
    intro v hv x hx
    constructor
    · intro hadj
      by_cases hm : x ∈ D
      · exact Or.inl hm
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, v, hv, hadj.symm⟩)
    · rintro (hxD | hxB)
      · exact hcl v hv x hxD hx.symm
      · exact hfull v hv x hxB
  have ht : Setup.TrueTwins (G := G) d e :=
    ⟨hed.symm, hcl d hd e he hed.symm, fun x hxd hxe => (hall d hd x hxd).trans (hall e he x hxe).symm⟩
  obtain ⟨_, S, hdS, hS, hnot, hmeet⟩ := true_twin_deletion hm d e ht
  have hsurv : D \ {d} ⊆ S := by
    intro v hv
    by_contra hvS
    have hvD := (Finset.mem_sdiff.mp hv).1
    have hvd : v ≠ d := by simpa using (Finset.mem_sdiff.mp hv).2
    apply hnot
    apply connected_of_component_hits (B := {v}) (singleton_tree v).connected
    · simp [hvS, hvd]
    · intro K hK
      obtain ⟨y, hy⟩ := hmeet K hK
      have hyK := (Finset.mem_inter.mp hy).1
      have hdy := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).1).2
      have hvK : v ∈ K := by
        by_cases hyv : y = v
        · simpa [hyv] using hyK
        · have hyvAdj : G.Adj y v := ((hall v hvD y hyv).mpr
            ((hall d hd y hdy.ne.symm).mp hdy)).symm
          exact (Finset.mem_filter.mp hK).2.2.2 y hyK v (by simp [hvS, hvd]) hyvAdj
      exact ⟨v, by simp [hvK]⟩
  have hDS : D = insert d S := by
    have hsub : D ⊆ insert d S := by
      intro v hv
      by_cases hvd : v = d
      · simp [hvd]
      · exact Finset.mem_insert_of_mem (hsurv (by simp [hv, hvd]))
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_insert_of_notMem hdS, hS]
    exact hn
  have hDW : Disjoint D s.W := by
    obtain ⟨c, hc, hcD⟩ := hD.2
    have hcEq : c.toFinset = D := by
      apply Finset.eq_of_subset_of_card_le hcD
      rw [hDS, Finset.card_insert_of_notMem hdS, hS,
        List.toFinset_card_of_nodup (s.cover.cycles_valid c hc).2.1.2.1]
      exact (s.cover.cycles_valid c hc).1
    rw [← hcEq]
    apply Finset.disjoint_left.mpr
    intro x hx hw
    have hh := (List.nodup_append.mp s.cover.partition).2.2
    exact hh x (List.mem_toFinset.mp hw) x
      (List.mem_flatten.mpr ⟨c, hc, List.mem_toFinset.mp hx⟩) rfl
  apply hnot
  rw [← hDS]
  have hWS : s.W ⊆ Finset.univ \ D := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hd => Finset.disjoint_left.mp hDW hd hx⟩
  have hW : ConnectedOn G s.W := by
    obtain ⟨a, b, p, hp, _⟩ := pathList_to_walk s.cover.path_valid
    have hh := p.connected_induce_support
    change (G.induce {v | v ∈ p.support}).Connected at hh
    rw [hp] at hh
    have he : (↑s.W : Set V) = {v | v ∈ s.cover.path} := by ext v; simp [Setup.W, Setup.Q₀]
    change (G.induce (↑s.W : Set V)).Connected
    rw [he]
    exact hh
  apply connected_of_component_hits hW hWS
  intro K hK
  obtain ⟨x, hx⟩ := component_nonempty hK
  obtain ⟨p⟩ := s.bad.1 x d
  have hdK : d ∉ K := fun hh => (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hK).2.1 hh)).2 hd
  obtain ⟨a, _, ha, ha'⟩ := p.exists_boundary_dart {v | v ∈ K} hx hdK
  have haD : a.snd ∈ D := by
    by_contra hh
    exact ha' ((Finset.mem_filter.mp hK).2.2.2 a.fst ha a.snd (by simp [hh]) a.adj)
  have haB : a.fst ∈ boundary G D := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hK).2.1 ha)).2,
      a.snd, haD, a.adj⟩
  exact ⟨a.fst, Finset.mem_inter.mpr ⟨ha, portals_subset_W s (residual_boundary s hD haB)⟩⟩

-- Part (c): exclude a residual clique complete to its boundary using twin deletion.
-- This is first in the paper's proof, although third in the theorem statement.
theorem boundary_X2_nonempty (s : Setup G) (hm : MinimumOrder G)
    (D : Finset V) (hD : s.ResidualComponent D) : (s.X₂ D).Nonempty := by
  by_contra hn
  have hlow : ∀ x ∈ boundary G D, attachment G D x = 1 := by
    intro x hx
    have hu : (mask G D x).Nonempty := by
      obtain ⟨_, _, y, hy, he⟩ := Finset.mem_filter.mp hx
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, he⟩⟩
    have hpos := forest_pos (G := G) hu (Finset.filter_subset (G.Adj x) D)
    have hlt : ¬ 2 ≤ attachment G D x := fun hh => hn ⟨x, Finset.mem_filter.mpr ⟨hx, hh⟩⟩
    change 0 < attachment G D x at hpos
    omega
  have hchar : ∀ x ∈ boundary G D, Clique G D ∧ mask G D x = D := by
    intro x hx
    obtain ⟨_, _, y, hy, he⟩ := Finset.mem_filter.mp hx
    exact (forest_value_one_iff D (mask G D x) (Finset.mem_filter.mp hD.1).2.2.1
      ⟨y, Finset.mem_filter.mpr ⟨hy, he⟩⟩ (Finset.filter_subset _ _)).mp (hlow x hx)
  have hboundary : (boundary G D).Nonempty := by
    obtain ⟨d, hd⟩ := component_nonempty hD.1
    obtain ⟨p, hp⟩ : s.P.Nonempty := by
      obtain ⟨a, l, he⟩ := List.exists_cons_of_ne_nil s.cover.path_valid.1
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.Q₀, Closure.base, Or.inl ?_⟩⟩
      simpa [Setup.Q₀, he]
    obtain ⟨q⟩ := s.bad.1 d p
    obtain ⟨a, _, ha, ha'⟩ := q.exists_boundary_dart {v | v ∈ D} hd
      (fun hh => Finset.disjoint_left.mp (residual_anticomplete s hD).1 hh hp)
    exact ⟨a.snd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha', a.fst, ha, a.adj.symm⟩⟩
  obtain ⟨x, hx⟩ := hboundary
  apply residual_not_complete_clique s hm hD
  refine ⟨(hchar x hx).1, ?_⟩
  intro d hd y hy
  have hh : d ∈ mask G D y := (hchar y hy).2.symm ▸ hd
  exact (Finset.mem_filter.mp hh).2.symm

private theorem rooted_family_tree (A : Finset (Finset V)) (x : V)
    (hx : ∀ H ∈ A, x ∉ H)
    (hanti : ∀ H ∈ A, ∀ K ∈ A, H ≠ K → Anticomplete G H K) :
    ∃ T, TreeOn G T ∧ T.card = 1 + ∑ H ∈ A, attachment G H x ∧
      T ⊆ insert x (A.biUnion id) := by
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
  refine ⟨{x} ∪ A.biUnion E, ht, ?_, ?_⟩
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

private theorem residual_root_tree (s : Setup G) {D : Finset V}
    (hD : s.ResidualComponent D) {x : V} (hx : x ∈ boundary G D) :
    ∃ T, TreeOn G T ∧ T.card = 1 + attachment G D x + s.F x ∧
      (∀ H ∈ s.Hs, mask G H x = ∅ → Anticomplete G T H) := by
  have hxs := residual_boundary s hD hx
  have hxD := (Finset.mem_filter.mp hx).2.1
  have hxP : x ∉ s.P := by
    obtain ⟨_, _, d, hd, he⟩ := Finset.mem_filter.mp hx
    exact fun hp => (residual_anticomplete s hD).2 d hd x hp he.symm
  have hdH : ∀ H ∈ s.Hs, Anticomplete G D H := by
    intro H hH
    have hHP := (Finset.mem_filter.mp hH).2.1
    exact ⟨(residual_anticomplete s hD).1.mono_right hHP,
      fun d hd y hy => (residual_anticomplete s hD).2 d hd y (hHP hy)⟩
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
  obtain ⟨T, ht, hc, hsub⟩ := rooted_family_tree (insert D (s.support x)) x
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
  refine ⟨T, ht, ?_, ?_⟩
  · rw [Finset.sum_insert hdS, hsum] at hc
    omega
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

private theorem boundary_F_pos (s : Setup G) {D : Finset V}
    (hD : s.ResidualComponent D) {x : V} (hx : x ∈ boundary G D) : 1 ≤ s.F x := by
  obtain ⟨p, hp⟩ := (interval_rigidity s).2.2.2 x (residual_boundary s hD hx)
  obtain ⟨hpP, he⟩ := Finset.mem_filter.mp hp
  obtain ⟨H, hH, hpH⟩ := component_cover s.P p hpP
  have hpos := forest_pos (G := G) (H := H) (U := mask G H x)
    ⟨p, Finset.mem_filter.mpr ⟨hpH, he⟩⟩ (Finset.filter_subset _ _)
  exact hpos.trans (Finset.single_le_sum (f := fun H => attachment G H x) (fun _ _ => Nat.zero_le _) hH)

private theorem separated_tree_bound (s : Setup G) {S T : Finset V}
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

private theorem treeNumber_witness (H : Finset V) (hn : H.Nonempty) :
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

-- Part (a): the rooted D/P tree and separation exclude a weight-three component.
theorem boundary_weights_le_two (s : Setup G) (D : Finset V)
    (hD : s.ResidualComponent D) (hX : (s.X₂ D).Nonempty) :
    ∀ H ∈ s.Hs, weight G H ≤ 2 := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨hxB, hx2⟩ := Finset.mem_filter.mp hx
  obtain ⟨T, ht, hc, hmiss⟩ := residual_root_tree s hD hxB
  have hbound := (card_le_largestInducedTreeSize ht).trans s.bad.2.2.1
  have hpos := boundary_F_pos s hD hxB
  intro H hH
  by_contra hn
  have hmask : mask G H x = ∅ := by
    by_contra hm
    have hw := component_attachment H (mask G H x) (Finset.mem_filter.mp hH).2.2.1
      (Finset.nonempty_iff_ne_empty.mpr hm) (Finset.filter_subset _ _)
    have hf : attachment G H x ≤ s.F x := Finset.single_le_sum (f := fun H => attachment G H x) (fun _ _ => Nat.zero_le _) hH
    change weight G H ≤ attachment G H x at hw
    omega
  obtain ⟨U, hUH, hu, huCard⟩ := treeNumber_witness H (component_nonempty hH)
  have ha := hmiss H hH hmask
  have hh := separated_tree_bound s ht hu
    ⟨ha.1.mono_right hUH, fun a ha' b hb => ha.2 a ha' b (hUH hb)⟩
  unfold weight at hn
  omega

-- The local two alternatives in part (d); uniqueness is derived separately below.
private def PortalForms (s : Setup G) (D H₁ : Finset V) : Prop :=
  ∀ x ∈ s.X₂ D, (∃ t, s.type2 t ∧ x ∈ s.portals t) ∧
    attachment G D x = 2 ∧
    (if (mask G H₁ x).Nonempty then
      attachment G H₁ x = 2 ∧ s.F x = 2 ∧ mask G s.P x = mask G H₁ x ∧
      (∀ U ⊆ H₁, U.Nonempty → forestNumber G H₁ U = 2 → U = mask G H₁ x)
    else s.F x = 1 ∧ ∃ K ∈ s.Hs, Clique G K ∧ mask G s.P x = K)

private theorem single_attachment_support (s : Setup G) {x : V} {H : Finset V}
    (hH : H ∈ s.Hs) (hm : (mask G H x).Nonempty)
    (he : s.F x = attachment G H x) :
    s.support x = {H} ∧ mask G s.P x = mask G H x := by
  have hz : ∀ K ∈ s.Hs, K ≠ H → attachment G K x = 0 := by
    intro K hK hn
    have hsum := Finset.sum_erase_add (s.Hs) (fun K => attachment G K x) hH
    change _ + attachment G H x = s.F x at hsum
    have hle := Finset.single_le_sum (f := fun K => attachment G K x)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hn,hK⟩)
    omega
  have hmiss : ∀ K ∈ s.Hs, K ≠ H → mask G K x = ∅ := by
    intro K hK hn
    by_contra hh
    have hpos := forest_pos (G := G) (Finset.nonempty_iff_ne_empty.mpr hh)
      (Finset.filter_subset (G.Adj x) K)
    have hzero := hz K hK hn
    change 0 < attachment G K x at hpos
    omega
  constructor
  · ext K
    constructor
    · intro hK
      apply Finset.mem_singleton.mpr
      by_contra hn
      have hh := (Finset.mem_filter.mp hK).2
      simpa [hmiss K (Finset.mem_filter.mp hK).1 hn] using hh
    · intro hK
      have heK := Finset.mem_singleton.mp hK
      subst K
      exact Finset.mem_filter.mpr ⟨hH,hm⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨hyP,hxy⟩ := Finset.mem_filter.mp hy
      obtain ⟨K,hK,hyK⟩ := component_cover (G := G) s.P y hyP
      have hyM : y ∈ mask G K x := Finset.mem_filter.mpr ⟨hyK,hxy⟩
      by_cases heK : K = H
      · simpa [heK] using hyM
      · simpa [hmiss K hK heK] using hyM
    · intro hy
      obtain ⟨hyH,hxy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hH).2.1 hyH,hxy⟩

private theorem singleton_portal_mask_two (s : Setup G) {t : ℕ × ℕ}
    (ht : s.type1 t) {x : V} (hx : x ∈ s.portals t) : 2 ≤ (mask G s.P x).card := by
  have hr : Setup.IsRun s.Q₀ (s.W \ s.P) t.1 t.2 := (Finset.mem_filter.mp ht.1).2
  have hi : t.1 < s.Q₀.length := by have := hr.1; have := hr.2.1; omega
  have hlen : (s.interval t).length = t.2 - t.1 := by
    simp [Setup.interval]; have := hr.2.1; omega
  have hstep : t.2 = t.1 + 1 := by have := ht.2; omega
  have hxi : x = s.Q₀[t.1] := by
    have hx' : (s.interval t).head? = some x ∨ (s.interval t).getLast? = some x := by
      simpa [Setup.portals] using hx
    have hhead : (s.interval t).head? = some s.Q₀[t.1] := by
      simp [Setup.interval, hstep, List.head?_take, List.head?_drop, List.getElem?_eq_getElem hi]
    have he : (s.interval t).getLast? = (s.interval t).head? := by
      obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp ht.2
      simp [ha]
    rw [he] at hx'
    exact (Option.some.inj (hhead.symm.trans (hx'.elim id id))).symm
  have hfirst : s.Q₀[0] ∈ s.P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.Q₀, Closure.base, Or.inl ?_⟩
    simp [List.head?_eq_getElem?, List.getElem?_eq_getElem (show 0 < s.Q₀.length by omega)]
  have hlast : s.Q₀[s.Q₀.length - 1] ∈ s.P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.Q₀, Closure.base, Or.inr ?_⟩
    simp [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show s.Q₀.length - 1 < s.Q₀.length by omega)]
  have hi0 : 0 < t.1 := by
    by_contra hn
    exact (Finset.mem_sdiff.mp (hr.2.2.1 0 (by omega) (by omega) (by omega))).2 hfirst
  have hj : t.2 < s.Q₀.length := by
    by_contra hn
    exact (Finset.mem_sdiff.mp (hr.2.2.1 (s.Q₀.length - 1) (by omega) (by omega) (by have := hr.2.1; omega))).2 hlast
  have hp : s.Q₀[t.1 - 1] ∈ s.P := by
    by_contra hn
    apply hr.2.2.2.1 (t.1 - 1) (by omega) (by omega)
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem (by omega)),hn⟩
  have hn : s.Q₀[t.2] ∈ s.P := by
    by_contra hn
    apply hr.2.2.2.2 hj
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hj),hn⟩
  have hc := List.isChain_iff_getElem.mp s.cover.path_valid.2.2
  change ∀ i (h : i + 1 < s.Q₀.length), G.Adj s.Q₀[i] s.Q₀[i + 1] at hc
  have ha : s.Q₀[t.1 - 1] ∈ mask G s.P x := by
    refine Finset.mem_filter.mpr ⟨hp,?_⟩
    have hh := (hc (t.1 - 1) (by omega)).symm
    simpa only [show t.1 - 1 + 1 = t.1 by omega, hxi] using hh
  have hb : s.Q₀[t.2] ∈ mask G s.P x := by
    refine Finset.mem_filter.mpr ⟨hn,?_⟩
    simpa only [← hstep,hxi] using hc t.1 (by omega)
  have hne : s.Q₀[t.1 - 1] ≠ s.Q₀[t.2] := by
    intro he
    have hh := (List.Nodup.getElem_inj_iff s.cover.path_valid.2.1).mp he
    omega
  have hh := Finset.card_le_card (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
  simpa [hne] using hh

private theorem clique_isJoin_of_two {K : Finset V} (hc : Clique G K) (hn : 2 ≤ K.card) :
    IsJoin G K := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  have hn' : (K.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  refine ⟨{a}, K.erase a, by simp, hn', by simp, by simp [ha], ?_⟩
  intro x hx y hy
  have he := Finset.mem_singleton.mp hx
  subst x
  exact hc a ha y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1.symm

private theorem portal_type2_of_no_singleton (s : Setup G) {x : V} (hx : x ∈ s.Sall)
    (hn : ∀ t, s.type1 t → x ∈ s.portals t → False) :
    ∃ t, s.type2 t ∧ x ∈ s.portals t := by
  obtain ⟨t,ht,hxt⟩ := Finset.mem_biUnion.mp hx
  have hr : Setup.IsRun s.Q₀ (s.W \ s.P) t.1 t.2 := (Finset.mem_filter.mp ht).2
  have hlen : (s.interval t).length = t.2 - t.1 := by
    simp [Setup.interval]; have := hr.2.1; omega
  refine ⟨t,⟨ht,?_⟩,hxt⟩
  have hne : (s.interval t).length ≠ 1 := fun he => hn t ⟨ht,he⟩ hxt
  have := hr.1
  omega

private theorem boundary_portal_forms (s : Setup G) (D H₁ : Finset V)
    (hD : s.ResidualComponent D) (hH : H₁ ∈ s.Hs) (hb : 3 ≤ s.b H₁)
    (ht : treeNumber G H₁ = 4) (hi : 3 ≤ independenceNumber G H₁)
    (hj : ¬ IsJoin G H₁) : PortalForms s D H₁ := by
  intro x hx
  have hxB := (Finset.mem_filter.mp hx).1
  have hx2 := (Finset.mem_filter.mp hx).2
  have hxS := residual_boundary s hD hxB
  obtain ⟨T,hT,hcard,hmiss⟩ := residual_root_tree s hD hxB
  have hle := (card_le_largestInducedTreeSize hT).trans s.bad.2.2.1
  have hpos := boundary_F_pos s hD hxB
  have hHconn := (Finset.mem_filter.mp hH).2.2.1
  by_cases hm : (mask G H₁ x).Nonempty
  · have hw : 2 ≤ attachment G H₁ x :=
      (unique_value_two_mask H₁ hHconn hj hi).1 _ (Finset.filter_subset _ _) hm
    have hf : attachment G H₁ x ≤ s.F x :=
      Finset.single_le_sum (f := fun H => attachment G H x) (fun _ _ => Nat.zero_le _) hH
    have heD : attachment G D x = 2 := by omega
    have heH : attachment G H₁ x = 2 := by omega
    have heF : s.F x = 2 := by omega
    obtain ⟨hsup,hmask⟩ := single_attachment_support s hH hm (by omega)
    have hproper : mask G H₁ x ≠ H₁ := value_two_mask_proper hi heH
    refine ⟨?_,heD,?_⟩
    · apply portal_type2_of_no_singleton s hxS
      intro t ht hxt
      exact (singleton_portal_masks s t ht x hxt).2.1 H₁ hH (by omega) hsup hproper heH
    · rw [if_pos hm]
      refine ⟨heH,heF,hmask,?_⟩
      intro U hU hn hval
      exact (unique_value_two_mask H₁ hHconn hj hi).2.1 U hU _
        (Finset.filter_subset _ _) hn hm hval heH
  · have hmask : mask G H₁ x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hm
    obtain ⟨U,hUH,hU,hUcard⟩ := treeNumber_witness H₁ (component_nonempty hH)
    have ha := hmiss H₁ hH hmask
    have hsep := separated_tree_bound s hT hU
      ⟨ha.1.mono_right hUH, fun a ha' b hb => ha.2 a ha' b (hUH hb)⟩
    rw [hUcard, ht] at hsep
    have heD : attachment G D x = 2 := by omega
    have heF : s.F x = 1 := by omega
    obtain ⟨p,hp⟩ := (interval_rigidity s).2.2.2 x hxS
    obtain ⟨hpP,hxp⟩ := Finset.mem_filter.mp hp
    obtain ⟨K,hK,hpK⟩ := component_cover (G := G) s.P p hpP
    have hmK : (mask G K x).Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hpK,hxp⟩⟩
    have hKpos := forest_pos (G := G) hmK (Finset.filter_subset _ _)
    have hKle : attachment G K x ≤ s.F x :=
      Finset.single_le_sum (f := fun H => attachment G H x) (fun _ _ => Nat.zero_le _) hK
    have heK : attachment G K x = 1 := by change 0 < attachment G K x at hKpos; omega
    obtain ⟨hcl,hfull⟩ := (forest_value_one_iff K (mask G K x)
      (Finset.mem_filter.mp hK).2.2.1 hmK (Finset.filter_subset _ _)).mp heK
    have hmaskP := (single_attachment_support s hK hmK (by omega)).2.trans hfull
    refine ⟨?_,heD,?_⟩
    · apply portal_type2_of_no_singleton s hxS
      intro t ht hxt
      apply (singleton_portal_masks s t ht x hxt).1
      rw [hmaskP]
      apply clique_isJoin_of_two hcl
      rw [← hmaskP]
      exact singleton_portal_mask_two s ht hxt
    · rw [if_neg hm]
      exact ⟨heF,K,hK,hcl,hmaskP⟩

-- Common geometric reason for both distinctness assertions in (d).
theorem boundary_portal_injective (s : Setup G) (D : Finset V)
    (hforms : ∀ x ∈ s.X₂ D, ∃ t, s.type2 t ∧ x ∈ s.portals t)
    (x : V) (hx : x ∈ s.X₂ D) (y : V) (hy : y ∈ s.X₂ D)
    (heq : mask G s.P x = mask G s.P y) : x = y := by
  by_contra hne
  obtain ⟨t, ht, hxt⟩ := hforms x hx
  obtain ⟨u, hu, hyu⟩ := hforms y hy
  exact distinct_portal_masks s t u ht hu x y hxt hyu hne heq

private theorem path_support_connected {a b : V} (p : G.Walk a b) :
    ConnectedOn G p.support.toFinset := by
  have he : (↑p.support.toFinset : Set V) = {v | v ∈ p.support} := by ext v; simp
  change (G.induce (↑p.support.toFinset : Set V)).Connected
  rw [he]
  exact p.connected_induce_support

private theorem path_backbone {I : Finset V} (hc : ConnectedOn G I)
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
  refine ⟨q.support.toFinset,q.tail.support.toFinset,ht,?_,?_,?_,?_,path_support_connected q.tail⟩
  · rw [he]
    intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    exact z.property
  · rw [← hs]; simp
  · have hh := hq.support_nodup
    rw [← hs, List.nodup_cons] at hh
    simpa using hh.1
  · exact List.mem_toFinset.mpr q.tail.end_mem_support

private theorem attach_root_forest {B C D E : Finset V} {x : V}
    (hB : TreeOn G B) (hBC : B = insert x C) (hxD : x ∉ D)
    (ha : Anticomplete G C D) (hED : E ⊆ D)
    (hE : RootedForest G (mask G D x) E) :
    TreeOn G (B ∪ E) ∧ (B ∪ E).card = B.card + E.card := by
  have hd : Disjoint B E := by
    apply Finset.disjoint_left.mpr
    intro y hy he
    rw [hBC] at hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hxD (hED he)
    · exact Finset.disjoint_left.mp ha.1 hy (hED he)
  refine ⟨?_,Finset.card_union_of_disjoint hd⟩
  have hh := backbone_attachment B {E} hB
    (by intro F hF; simpa using (Finset.mem_singleton.mp hF) ▸ hd)
    (by intro F hF F' hF' hn; simp only [Finset.mem_singleton] at hF hF'; exact (hn (hF.trans hF'.symm)).elim)
    (by intro F hF; have heq := Finset.mem_singleton.mp hF; subst F; exact hE.1)
    (by
      intro F hF K hK
      have heq := Finset.mem_singleton.mp hF
      subst F
      have hKD := ((Finset.mem_filter.mp hK).2.1).trans hED
      have he : ((K.product B).filter fun xy => G.Adj xy.1 xy.2) =
          (K ∩ mask G D x).product {x} := by
        ext ⟨a,b⟩
        simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
          Finset.mem_inter, Finset.mem_singleton, mask]
        constructor
        · rintro ⟨⟨haK,hb⟩,hab⟩
          have hbX : b = x := by
            rw [hBC] at hb
            rcases Finset.mem_insert.mp hb with he | hb
            · exact he
            · exact (ha.2 b hb a (hKD haK) hab.symm).elim
          subst b
          exact ⟨⟨haK,hKD haK,hab.symm⟩,rfl⟩
        · rintro ⟨⟨haK,_,hxa⟩,rfl⟩
          exact ⟨⟨haK,by simp [hBC]⟩,hxa.symm⟩
      rw [he,Finset.product_eq_sprod,Finset.card_product,hE.2 K hK]
      simp)
  simpa using hh

-- The final backbone-tree argument in (d).
private theorem boundary_partner_hits (s : Setup G) (D H₁ : Finset V)
    (hD : s.ResidualComponent D) (hf : PortalForms s D H₁)
    (x : V) (hx : x ∈ s.X₂ D) (hfx : s.F x = 1)
    (t : ℕ × ℕ) (ht : s.type2 t) (hxt : x ∈ s.portals t)
    (u : V) (hu : u ∈ s.portals t) (hne : u ≠ x) : (mask G D u).Nonempty := by
  by_contra hno
  have huD : ∀ d ∈ D, ¬ G.Adj u d := by
    intro d hd he
    exact hno ⟨d,Finset.mem_filter.mpr ⟨hd,he⟩⟩
  have hxB := (Finset.mem_filter.mp hx).1
  have hxD := (Finset.mem_filter.mp hxB).2.1
  have hforms := (hf x hx).2.2
  have hmiss : ¬ (mask G H₁ x).Nonempty := by
    intro hm
    have hh := (if_pos hm ▸ hforms).2.1
    omega
  obtain ⟨_,K,hK,hcl,hmask⟩ := if_neg hmiss ▸ hforms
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
  have hIc : ConnectedOn G (s.interval t).toFinset := by rw [← hq]; exact path_support_connected q
  obtain ⟨B,C,hB,hBI,hBC,hxC,huC,hC⟩ := path_backbone hIc (hportI x hxt) (hportI u hu) hne.symm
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
      have he := hCS d.snd.val d.snd.property (residual_boundary s hD hdB)
      exact huD d.fst.val hd (he ▸ d.adj.symm)
    refine ⟨Finset.disjoint_left.mpr hnone,?_⟩
    intro v hv d hd he
    have hvB : v ∈ boundary G D := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hnone v hv,d,hd,he⟩
    have hvu := hCS v hv (residual_boundary s hD hvB)
    exact huD d hd (hvu ▸ he)
  let E := optimalForest G D (mask G D x)
  have hE := optimalForest_spec (G := G) D (mask G D x)
  have hEcard : E.card = 2 := hE.2.2.trans (hf x hx).2.1
  obtain ⟨hBE,hBEcard⟩ := attach_root_forest hB hBC hxD hCD hE.1 hE.2.1
  have hDP := residual_anticomplete s hD
  have hBEP : Disjoint (B ∪ E) s.P := by
    apply Finset.disjoint_left.mpr
    intro v hv hvP
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.disjoint_left.mp hBP hv hvP
    · exact Finset.disjoint_left.mp hDP.1 (hE.1 hv) hvP
  have hKsub : K ⊆ s.P := (Finset.mem_filter.mp hK).2.1
  have hxK : ∀ k ∈ K, G.Adj x k := by
    intro k hk
    have hh : k ∈ mask G s.P x := hmask.symm ▸ hk
    exact (Finset.mem_filter.mp hh).2
  have huK : ∀ k ∈ K, ¬ G.Adj u k := by
    intro k hk he
    exact Finset.disjoint_left.mp hmasks (hmask.symm ▸ hk) (Finset.mem_filter.mpr ⟨hKsub hk,he⟩)
  have hPcontact : ∀ v ∈ B, ∀ p ∈ s.P, G.Adj v p → v = x ∨ v = u := by
    intro v hv p hpP he
    have hvport : v ∈ s.portals t := by
      by_contra hn
      exact (interval_rigidity s).2.1 t ht.1 v (Finset.mem_sdiff.mpr ⟨hBI hv,hn⟩) p hpP he
    simpa [hp] using hvport
  obtain ⟨k,hk⟩ := component_nonempty hK
  have hkP := hKsub hk
  have hkBE : k ∉ B ∪ E := fun hh => Finset.disjoint_left.mp hBEP hh hkP
  have hTk := hBE.induce_insert_of_unique_adj hkBE (Finset.mem_union_left _ hxBin) (hxK k hk).symm
    (by
      intro v hv hkv
      rcases Finset.mem_union.mp hv with hv | hv
      · rcases hPcontact v hv k hkP hkv.symm with he | he
        · exact he
        · exact (huK k hk (he ▸ hkv.symm)).elim
      · exact (hDP.2 v (hE.1 hv) k hkP hkv.symm).elim)
  obtain ⟨p,hp⟩ := (interval_rigidity s).2.2.2 u (Finset.mem_biUnion.mpr ⟨t,ht.1,hu⟩)
  obtain ⟨hpP,hup⟩ := Finset.mem_filter.mp hp
  have hpK : p ∉ K := fun hh => huK p hh hup
  have hxp : ¬ G.Adj x p := by
    intro he
    have hh : p ∈ mask G s.P x := Finset.mem_filter.mpr ⟨hpP,he⟩
    rw [hmask] at hh
    exact hpK hh
  have hkp : ¬ G.Adj k p := by
    intro he
    exact hpK ((Finset.mem_filter.mp hK).2.2.2 k hk p hpP he)
  have hpTk : p ∉ insert k (B ∪ E) := by
    intro hh
    rcases Finset.mem_insert.mp hh with he | hh
    · exact hpK (he ▸ hk)
    · exact Finset.disjoint_left.mp hBEP hh hpP
  have hT := hTk.induce_insert_of_unique_adj hpTk
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ huBin)) hup.symm
    (by
      intro v hv hpv
      rcases Finset.mem_insert.mp hv with he | hv
      · exact (hkp (he ▸ hpv.symm)).elim
      · rcases Finset.mem_union.mp hv with hv | hv
        · rcases hPcontact v hv p hpP hpv.symm with he | he
          · exact (hxp (he ▸ hpv.symm)).elim
          · exact he
        · exact (hDP.2 v (hE.1 hv) p hpP hpv.symm).elim)
  have hb2 : 2 ≤ B.card := by
    have hh := Finset.card_le_card (Finset.insert_subset hxBin (Finset.singleton_subset_iff.mpr huBin))
    simpa [hne.symm] using hh
  have hh := (card_le_largestInducedTreeSize hT).trans s.bad.2.2.1
  rw [Finset.card_insert_of_notMem hpTk,Finset.card_insert_of_notMem hkBE,hBEcard,hEcard] at hh
  omega

private theorem clique_of_treeNumber_le_two {H : Finset V}
    (hc : ConnectedOn G H) (ht : treeNumber G H ≤ 2) : Clique G H := by
  intro x hx y hy hne
  let x' : ↥(H : Set V) := ⟨x,hx⟩
  let y' : ↥(H : Set V) := ⟨y,hy⟩
  obtain ⟨p, hp, hd⟩ := hc.exists_path_of_dist x' y'
  have hh := card_le_largestInducedTreeSize (p.induce_support_isTree_of_length_eq_dist hd)
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hd] at hh
  have hpos := hc.pos_dist_of_ne (show x' ≠ y' from fun he => hne (congrArg Subtype.val he))
  have heq : (G.induce (H : Set V)).dist x' y' = 1 := by
    change largestInducedTreeSize (G.induce (H : Set V)) ≤ 2 at ht
    omega
  exact (SimpleGraph.dist_eq_one_iff_adj (G := G.induce (H : Set V))).mp heq

-- A five-tree rooted at the exceptional portal excludes every other nonclique.
private theorem boundary_other_cliques (s : Setup G) (D H₁ : Finset V)
    (hD : s.ResidualComponent D) (hH₁ : H₁ ∈ s.Hs)
    (hf : PortalForms s D H₁) (hex : ∃ x ∈ s.X₂ D, (mask G H₁ x).Nonempty) :
    ∀ H ∈ s.Hs, H ≠ H₁ → Clique G H := by
  obtain ⟨x,hx,hm⟩ := hex
  have hform := if_pos hm ▸ (hf x hx).2.2
  obtain ⟨T,ht,hcard,hmiss⟩ := residual_root_tree s hD (Finset.mem_filter.mp hx).1
  have hc : T.card = 5 := by rw [hcard, (hf x hx).2.1, hform.2.1]
  intro H hH hne
  have he : mask G H x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyH, hxy⟩ := Finset.mem_filter.mp hy
    have hyP : y ∈ mask G s.P x := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hH).2.1 hyH, hxy⟩
    rw [hform.2.2.1] at hyP
    exact Finset.disjoint_left.mp (components_anticomplete hH hH₁ hne).1
      hyH (Finset.mem_filter.mp hyP).1
  obtain ⟨U,hUH,hu,huCard⟩ := treeNumber_witness H (component_nonempty hH)
  have ha := hmiss H hH he
  have hh := separated_tree_bound s ht hu
    ⟨ha.1.mono_right hUH, fun a ha' b hb => ha.2 a ha' b (hUH hb)⟩
  apply clique_of_treeNumber_le_two (Finset.mem_filter.mp hH).2.2.1
  rw [hc,huCard] at hh
  omega

-- thm:s-lockdown, sec2_structure.tex:671–694, complete conjunction in Defs.
theorem boundary_classification (s : Setup G) (hm : MinimumOrder G)
    (D : Finset V) (hD : s.ResidualComponent D) :
    ∃ H₁, s.BoundaryClassification D H₁ := by
  have hX := boundary_X2_nonempty s hm D hD
  have hw := boundary_weights_le_two s D hD hX
  obtain ⟨H₁, hH, hb, ht, hi, hj⟩ := boundary_large_component s hw
  have hf := boundary_portal_forms s D H₁ hD hH hb ht hi hj
  have htypes : ∀ x ∈ s.X₂ D, ∃ t, s.type2 t ∧ x ∈ s.portals t :=
    fun x hx => (hf x hx).1
  refine ⟨H₁, hw, hH, hb, ht, hi, hj, hX, hf, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hmx hmy
    have fx := (if_pos hmx ▸ (hf x hx).2.2)
    have fy := (if_pos hmy ▸ (hf y hy).2.2)
    have he : mask G H₁ x = mask G H₁ y :=
      fy.2.2.2 _ (Finset.filter_subset _ _) hmx fx.1
    apply boundary_portal_injective s D htypes x hx y hy
    exact fx.2.2.1.trans (he.trans fy.2.2.1.symm)
  · intro x hx y hy _ _ he
    exact boundary_portal_injective s D htypes x hx y hy he
  · exact boundary_partner_hits s D H₁ hD hf
  · exact boundary_other_cliques s D H₁ hD hH hf

end K3

-- Package axiom audit.
#print axioms K3.vertexConnectivity_lt_card
#print axioms K3.isKConnected_iff_le_vertexConnectivity
#print axioms K3.isKConnected_delete_vertex
#print axioms K3.isKConnected_of_trueTwin_delete
#print axioms K3.traceable_of_trueTwin_delete
#print axioms K3.minimumOrder_smaller_traceable
#print axioms K3.true_twin_deletion_connectivity
#print axioms K3.setup_card_ge_five
#print axioms K3.counterexample_card_ge_five
#print axioms K3.true_twin_deletion
#print axioms K3.treeOn_card_le_treeNumber
#print axioms K3.boundary_large_component
#print axioms K3.boundary_X2_nonempty
#print axioms K3.boundary_weights_le_two
#print axioms K3.boundary_portal_injective
#print axioms K3.boundary_classification

#print axioms K3.boundary_portal_forms
#print axioms K3.boundary_partner_hits
#print axioms K3.boundary_other_cliques
