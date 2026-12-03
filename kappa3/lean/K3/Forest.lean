/- Pure finite graph lemmas from k3hand/sec1_foundations.tex.
Original statements/implementation; no copied Lean proofs. -/
import K3.Imported
namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

-- Component-set API. These proofs use maximal connected vertex sets, not enumeration.
theorem component_nonempty {S H : Finset V} (hH : H ∈ components G S) : H.Nonempty := by
  have hc := (Finset.mem_filter.mp hH).2.2.1
  obtain ⟨x⟩ := hc.nonempty
  exact ⟨x.val, x.property⟩

theorem singleton_tree (x : V) : TreeOn G {x} := by
  unfold TreeOn
  rw [Finset.coe_singleton]
  letI : Nonempty ↥({x} : Set V) := ⟨⟨x, by simp⟩⟩
  exact IsTree.of_subsingleton

theorem component_cover (S : Finset V) (x : V) (hx : x ∈ S) :
    ∃ H ∈ components G S, x ∈ H := by
  let A := S.powerset.filter fun H => x ∈ H ∧ ConnectedOn G H
  have ha : A.Nonempty := by
    refine ⟨{x}, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simpa using hx
    · exact ⟨by simp, (singleton_tree (G := G) x).connected⟩
  obtain ⟨H, hH, hm⟩ := Finset.exists_max_image A Finset.card ha
  obtain ⟨hHS, hxH, hc⟩ := Finset.mem_filter.mp hH
  have hsub := Finset.mem_powerset.mp hHS
  refine ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub, hc, ?_⟩, hxH⟩
  intro a ha b hb hab
  by_contra hbH
  have hconn : ConnectedOn G (insert b H) := by
    have hh := connected_induce_union hc.preconnected
      (singleton_tree (G := G) b).connected.preconnected ha (by simp) hab
    have heq : (H : Set V) ∪ (({b} : Finset V) : Set V) = ((insert b H : Finset V) : Set V) := by
      ext z
      simp [or_comm]
    rw [heq] at hh
    exact hh
  have hmem : insert b H ∈ A := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr (Finset.insert_subset hb hsub),
      Finset.mem_insert_of_mem hxH, hconn⟩
  have hle := hm _ hmem
  rw [Finset.card_insert_of_notMem hbH] at hle
  omega

theorem empty_rooted_forest (U : Finset V) : RootedForest G U ∅ := by
  constructor
  · have hbot : G.induce (↑(∅ : Finset V) : Set V) = ⊥ := by
      ext a b
      have h := a.property
      simp at h
    rw [hbot]
    exact isAcyclic_bot
  · intro K hK
    have hs := (Finset.mem_filter.mp hK).2.1
    obtain ⟨x, hx⟩ := component_nonempty hK
    exact (Finset.notMem_empty x (hs hx)).elim

theorem rooted_mask_restrict (T U E : Finset V) (he : E ⊆ T) :
    RootedForest G (T ∩ U) E ↔ RootedForest G U E := by
  have hmask : ∀ K ∈ components G E, K ∩ (T ∩ U) = K ∩ U := by
    intro K hK
    have hKT := ((Finset.mem_filter.mp hK).2.1).trans he
    rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr hKT]
  simp only [RootedForest]
  exact and_congr_right fun _ => forall_congr' fun K =>
    forall_congr' fun hK => by rw [hmask K hK]

-- Propagate membership along paths inside a closed vertex set.
theorem connected_subset_closed {S C : Finset V} (hc : ConnectedOn G S)
    (hne : (S ∩ C).Nonempty)
    (hclosed : ∀ x ∈ C, ∀ y ∈ S, G.Adj x y → y ∈ C) : S ⊆ C := by
  obtain ⟨x, hx⟩ := hne
  intro y hy
  obtain ⟨p⟩ := hc.preconnected ⟨x, (Finset.mem_inter.mp hx).1⟩ ⟨y, hy⟩
  have step : ∀ {a b : (S : Set V)}, (G.induce (S : Set V)).Walk a b →
      a.val ∈ C → b.val ∈ C := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hab q ih =>
      intro ha
      exact ih (hclosed a ha b b.property hab)
  exact step p (Finset.mem_inter.mp hx).2

theorem component_eq_of_connected {S K : Finset V} (hc : ConnectedOn G S)
    (hK : K ∈ components G S) : K = S := by
  obtain ⟨hs, _, hclosed⟩ := (Finset.mem_filter.mp hK).2
  apply Finset.Subset.antisymm hs
  apply connected_subset_closed hc
  · obtain ⟨x, hx⟩ := component_nonempty hK
    exact ⟨x, Finset.mem_inter.mpr ⟨hs hx, hx⟩⟩
  · exact hclosed

theorem tree_rooted_forest {E U : Finset V} (ht : TreeOn G E)
    (hu : (E ∩ U).card = 1) : RootedForest G U E := by
  refine ⟨ht.isAcyclic, ?_⟩
  intro K hK
  simpa [component_eq_of_connected ht.connected hK] using hu

theorem singleton_rooted_forest {U : Finset V} {x : V} (hx : x ∈ U) :
    RootedForest G U {x} := by
  apply tree_rooted_forest (singleton_tree x)
  simp [hx]

theorem edge_tree {a b : V} (hab : G.Adj a b) : TreeOn G {a, b} := by
  exact (singleton_tree b).induce_insert_of_unique_adj
    (by simpa using hab.ne) (by simp) hab (by simp)

theorem crossing_edge {H U : Finset V} (hc : ConnectedOn G H)
    (hu : U.Nonempty) (hsub : U ⊆ H) (hne : U ≠ H) :
    ∃ a ∈ U, ∃ b ∈ H, b ∉ U ∧ G.Adj a b := by
  by_contra! hn
  apply hne
  apply Finset.Subset.antisymm hsub
  apply connected_subset_closed hc
  · simpa [Finset.inter_eq_right.mpr hsub] using hu
  · intro x hx y hy hxy
    by_contra hyU
    exact hn x hx y hy hyU hxy

-- Basic finite maximum API, available before the geometric constructions.
theorem forest_le_number (H U E : Finset V) (hEH : E ⊆ H)
    (hE : RootedForest G U E) : E.card ≤ forestNumber G H U := by
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hEH, hE⟩)

theorem forest_pos {H U : Finset V} (hu : U.Nonempty) (hsub : U ⊆ H) :
    1 ≤ forestNumber G H U := by
  obtain ⟨x, hx⟩ := hu
  simpa using forest_le_number H U {x} (by simpa using hsub hx)
    (singleton_rooted_forest hx)

theorem forest_two_le_of_proper {H U : Finset V} (hc : ConnectedOn G H)
    (hu : U.Nonempty) (hsub : U ⊆ H) (hne : U ≠ H) :
    2 ≤ forestNumber G H U := by
  obtain ⟨a, ha, b, hb, hbU, hab⟩ := crossing_edge hc hu hsub hne
  have hf : RootedForest G U {a, b} := by
    apply tree_rooted_forest (edge_tree hab)
    simp [ha, hbU]
  have hh := forest_le_number H U {a, b} (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hsub ha
    · exact (Finset.mem_singleton.mp hz).symm ▸ hb) hf
  simpa [hab.ne] using hh

theorem acyclic_subset {S T : Finset V} (h : S ⊆ T)
    (ht : (G.induce (T : Set V)).IsAcyclic) : (G.induce (S : Set V)).IsAcyclic :=
  ht.embedding (G.induceHomOfLE h)

theorem component_subset_of_meets {S K C : Finset V} (hK : K ∈ components G S)
    (hc : ConnectedOn G C) (hCS : C ⊆ S) (hi : (C ∩ K).Nonempty) : C ⊆ K := by
  exact connected_subset_closed hc hi (fun x hx y hy =>
    (Finset.mem_filter.mp hK).2.2.2 x hx y (hCS hy))

theorem rooted_insert_isolated {E U : Finset V} {v : V}
    (hf : RootedForest G U E) (hvU : v ∈ U)
    (ha : (G.induce ((insert v E : Finset V) : Set V)).IsAcyclic)
    (hn : ∀ x ∈ E, ¬ G.Adj v x) : RootedForest G U (insert v E) := by
  refine ⟨ha, ?_⟩
  intro K hK
  obtain ⟨hs, hc, hclosed⟩ := (Finset.mem_filter.mp hK).2
  by_cases hv : v ∈ K
  · have hsub : K ⊆ {v} := by
      apply connected_subset_closed hc ⟨v, by simp [hv]⟩
      intro x hx y hy hxy
      have hxv := Finset.mem_singleton.mp hx
      subst x
      rcases Finset.mem_insert.mp (hs hy) with rfl | hyE
      · simp
      · exact (hn y hyE hxy).elim
    have he : K = {v} := Finset.Subset.antisymm hsub (by simpa)
    simp [he, hvU]
  · apply hf.2 K
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, hc, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp (hs hx) with rfl | hxE
      · exact (hv hx).elim
      · exact hxE
    · intro x hx y hy hxy
      exact hclosed x hx y (Finset.mem_insert_of_mem hy) hxy

theorem rooted_insert_unmarked_leaf {E U : Finset V} {v a : V}
    (hf : RootedForest G U E) (hvU : v ∉ U) (haE : a ∈ E)
    (hva : G.Adj v a) (huniq : ∀ x ∈ E, G.Adj v x → x = a)
    (ha : (G.induce ((insert v E : Finset V) : Set V)).IsAcyclic) :
    RootedForest G U (insert v E) := by
  refine ⟨ha, ?_⟩
  intro K hK
  obtain ⟨hs, hc, hclosed⟩ := (Finset.mem_filter.mp hK).2
  by_cases hv : v ∈ K
  · have haK : a ∈ K := hclosed v hv a (Finset.mem_insert_of_mem haE) hva
    obtain ⟨L, hL, haL⟩ := component_cover E a haE
    obtain ⟨hLE, hLc, hLclosed⟩ := (Finset.mem_filter.mp hL).2
    have hLK : L ⊆ K := component_subset_of_meets hK hLc
      (hLE.trans (Finset.subset_insert _ _)) ⟨a, Finset.mem_inter.mpr ⟨haL, haK⟩⟩
    have hKL : K ⊆ insert v L := by
      apply connected_subset_closed hc ⟨v, by simp [hv]⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp (hs hy) with rfl | hyE
      · simp
      rcases Finset.mem_insert.mp hx with rfl | hxL
      · rw [huniq y hyE hxy]
        exact Finset.mem_insert_of_mem haL
      · exact Finset.mem_insert_of_mem (hLclosed x hxL y hyE hxy)
    have he : K = insert v L := Finset.Subset.antisymm hKL
      (Finset.insert_subset hv hLK)
    have hi : insert v L ∩ U = L ∩ U := by
      ext x
      by_cases hx : x = v <;> simp [hx, hvU]
    simpa [he, hi] using hf.2 L hL
  · apply hf.2 K
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, hc, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp (hs hx) with rfl | hxE
      · exact (hv hx).elim
      · exact hxE
    · intro x hx y hy hxy
      exact hclosed x hx y (Finset.mem_insert_of_mem hy) hxy

theorem tree_leaf_ne {T : Finset V} (ht : TreeOn G T) (hn : 1 < T.card) (r : V) :
    ∃ v ∈ T, v ≠ r ∧ ∃ a ∈ T, G.Adj v a ∧
      ∀ x ∈ T, G.Adj v x → x = a := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hn
  letI : Nontrivial (T : Set V) := ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h)⟩⟩
  obtain ⟨v, w, hvw, hv, hw⟩ := ht.exists_ne_and_degree_eq_one
  have leaf : ∀ z : (T : Set V), (G.induce (T : Set V)).degree z = 1 → z.val ≠ r →
      ∃ v ∈ T, v ≠ r ∧ ∃ a ∈ T, G.Adj v a ∧
        ∀ x ∈ T, G.Adj v x → x = a := by
    intro z hz hzr
    obtain ⟨a, hza, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hz
    refine ⟨z, z.property, hzr, a, a.property, hza, ?_⟩
    intro b hb hzb
    exact congrArg Subtype.val (huniq ⟨b, hb⟩ hzb)
  by_cases hvr : v.val = r
  · apply leaf w hw
    intro hwr
    exact hvw (Subtype.ext (hvr.trans hwr.symm))
  · exact leaf v hv hvr

theorem tree_erase_leaf {T : Finset V} {v a : V} (ht : TreeOn G T)
    (hv : v ∈ T) (ha : a ∈ T) (hva : G.Adj v a)
    (huniq : ∀ x ∈ T, G.Adj v x → x = a) : TreeOn G (T.erase v) := by
  classical
  let v' : (T : Set V) := ⟨v, hv⟩
  have hdeg : (G.induce (T : Set V)).degree v' = 1 := by
    apply degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨⟨a, ha⟩, hva, ?_⟩
    intro b hb
    exact Subtype.ext (huniq b b.property hb)
  have hc := ht.connected.induce_compl_singleton_of_degree_eq_one hdeg
  let f : ((G.induce (T : Set V)).induce {v'}ᶜ) →g G.induce (T.erase v : Set V) := {
    toFun := fun x => ⟨x.val.val, Finset.mem_erase.mpr ⟨
      fun he => x.property (Set.mem_singleton_iff.mpr (Subtype.ext he)), x.val.property⟩⟩
    map_rel' := fun h => h }
  refine ⟨hc.map f ?_, acyclic_subset (Finset.erase_subset _ _) ht.isAcyclic⟩
  intro x
  refine ⟨⟨⟨x.val, (Finset.mem_erase.mp x.property).2⟩, ?_⟩, rfl⟩
  intro he
  exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val (Set.mem_singleton_iff.mp he))

-- lem:f-sep, sec1_foundations.tex:106, first assertion.
-- Leaf induction implements the marked-root-path parity coloring: a marked leaf
-- changes color, and an unmarked leaf retains its parent's color. Keep a chosen
-- marked root when deleting leaves, so the smaller tree still has a mark.
theorem parity_partition (T U : Finset V) (hT : TreeOn G T)
    (hU : U.Nonempty) (hUT : U ⊆ T) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = T ∧
      RootedForest G U A ∧ RootedForest G U B := by
  classical
  induction T using Finset.strongInductionOn generalizing U with
  | _ T ih =>
    obtain ⟨r, hr⟩ := hU
    by_cases hn : 1 < T.card
    · obtain ⟨v, hv, hvr, a, ha, hva, huniq⟩ := tree_leaf_ne hT hn r
      have ht' := tree_erase_leaf hT hv ha hva huniq
      have hU' : (T.erase v ∩ U).Nonempty :=
        ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hvr, hUT hr⟩, hr⟩⟩
      obtain ⟨A₀, B₀, hd₀, he₀, hf₀, hg₀⟩ := ih (T.erase v)
        (Finset.erase_ssubset hv) (T.erase v ∩ U) ht' hU' Finset.inter_subset_left
      have ha' : a ∈ A₀ ∪ B₀ := by rw [he₀]; exact Finset.mem_erase.mpr ⟨hva.ne.symm, ha⟩
      have orient : ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = T.erase v ∧ a ∈ A ∧
          RootedForest G (T.erase v ∩ U) A ∧ RootedForest G (T.erase v ∩ U) B := by
        rcases Finset.mem_union.mp ha' with h | h
        · exact ⟨A₀, B₀, hd₀, he₀, h, hf₀, hg₀⟩
        · exact ⟨B₀, A₀, hd₀.symm, by rw [Finset.union_comm, he₀], h, hg₀, hf₀⟩
      obtain ⟨A, B, hd, he, haA, hf, hg⟩ := orient
      have hA : A ⊆ T.erase v := he ▸ Finset.subset_union_left
      have hB : B ⊆ T.erase v := he ▸ Finset.subset_union_right
      have hvA : v ∉ A := fun h => Finset.notMem_erase v T (hA h)
      have hvB : v ∉ B := fun h => Finset.notMem_erase v T (hB h)
      have hf' := (rooted_mask_restrict (T.erase v) U A hA).mp hf
      have hg' := (rooted_mask_restrict (T.erase v) U B hB).mp hg
      have acA : (G.induce ((insert v A : Finset V) : Set V)).IsAcyclic :=
        acyclic_subset (Finset.insert_subset hv (hA.trans (Finset.erase_subset _ _))) hT.isAcyclic
      have acB : (G.induce ((insert v B : Finset V) : Set V)).IsAcyclic :=
        acyclic_subset (Finset.insert_subset hv (hB.trans (Finset.erase_subset _ _))) hT.isAcyclic
      by_cases hvU : v ∈ U
      · refine ⟨A, insert v B, by simpa [hvA] using hd, ?_, hf', ?_⟩
        · rw [Finset.union_insert, he, Finset.insert_erase hv]
        · apply rooted_insert_isolated hg' hvU acB
          intro x hx hxa
          have hxa' := huniq x (Finset.mem_of_mem_erase (hB hx)) hxa
          subst x
          exact Finset.disjoint_left.mp hd haA hx
      · refine ⟨insert v A, B, by simpa [hvB] using hd, ?_, ?_, hg'⟩
        · rw [Finset.insert_union, he, Finset.insert_erase hv]
        · exact rooted_insert_unmarked_leaf hf' hvU haA hva
            (fun x hx => huniq x (Finset.mem_of_mem_erase (hA hx))) acA
    · have he : T = {r} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hUT hr, ?_⟩
        intro x hx
        exact Finset.card_le_one.mp (by omega) x hx r (hUT hr)
      subst T
      exact ⟨{r}, ∅, by simp, by simp, singleton_rooted_forest hr, empty_rooted_forest U⟩

-- lem:f-sep:109, attachment consequence (mask form).
theorem half_attachment (T U : Finset V) (hT : TreeOn G T)
    (hU : (T ∩ U).Nonempty) :
    (T.card + 1) / 2 ≤ forestNumber G T U := by
  obtain ⟨A, B, hd, hab, hA, hB⟩ := parity_partition T (T ∩ U) hT hU Finset.inter_subset_left
  have haT : A ⊆ T := hab ▸ Finset.subset_union_left
  have hbT : B ⊆ T := hab ▸ Finset.subset_union_right
  have ha := Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr haT, (rooted_mask_restrict T U A haT).mp hA⟩)
  have hb := Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hbT, (rooted_mask_restrict T U B hbT).mp hB⟩)
  change A.card ≤ forestNumber G T U at ha
  change B.card ≤ forestNumber G T U at hb
  have hcard := Finset.card_union_of_disjoint hd
  rw [hab] at hcard
  omega

-- lem:f-sep:111–116; proved by the imported separation theorem.
theorem tree_separation (hc : G.Connected) (S T : Finset V)
    (hs : TreeOn G S) (ht : TreeOn G T) (ha : Anticomplete G S T)
    (ell : ℕ) (hd : ∃ x ∈ S, ∃ y ∈ T, G.dist x y = ell)
    (hm : ∀ x ∈ S, ∀ y ∈ T, ell ≤ G.dist x y) :
    (S.card + 1) / 2 + (T.card + 1) / 2 + ell - 1 ≤ largestInducedTreeSize G := by
  exact Imported.separation G hc S T hs ht ha ell hd hm

-- Glue two induced trees along their unique crossing edge.
theorem tree_union_unique_edge {B K : Finset V} (hB : TreeOn G B)
    (hK : TreeOn G K) (hd : Disjoint B K) {a b : V} (ha : a ∈ K) (hb : b ∈ B)
    (hab : G.Adj a b)
    (hu : ∀ x ∈ K, ∀ y ∈ B, G.Adj x y → x = a ∧ y = b) : TreeOn G (B ∪ K) := by
  classical
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    by_cases hn : 1 < K.card
    · obtain ⟨v, hv, hva, c, hc, hvc, huniq⟩ := tree_leaf_ne hK hn a
      have hK' := tree_erase_leaf hK hv hc hvc huniq
      have ha' : a ∈ K.erase v := Finset.mem_erase.mpr ⟨hva.symm, ha⟩
      have ht := ih (K.erase v) (Finset.erase_ssubset hv) hK'
        (hd.mono_right (Finset.erase_subset _ _)) ha'
        (fun x hx => hu x (Finset.mem_of_mem_erase hx))
      have hvB : v ∉ B := fun h => Finset.disjoint_left.mp hd h hv
      have hc' : c ∈ B ∪ K.erase v :=
        Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hvc.ne.symm, hc⟩)
      have hn' : v ∉ B ∪ K.erase v := by simp [hvB]
      have hnew := ht.induce_insert_of_unique_adj hn' hc' hvc (by
        intro x hx hvx
        rcases Finset.mem_union.mp hx with hxB | hxK
        · exact (hva (hu v hv x hxB hvx).1).elim
        · exact huniq x (Finset.mem_of_mem_erase hxK) hvx)
      have he : insert v (B ∪ K.erase v) = B ∪ K := by
        rw [← Finset.union_insert, Finset.insert_erase hv]
      rwa [he] at hnew
    · have he : K = {a} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        exact ⟨ha, fun x hx => Finset.card_le_one.mp (by omega) x hx a ha⟩
      have haB : a ∉ B := fun h => Finset.disjoint_left.mp hd h ha
      have ht := hB.induce_insert_of_unique_adj haB hb hab (by
        intro x hx hax
        exact (hu a ha x hx hax).2)
      rw [he, Finset.union_singleton]
      exact ht

theorem backbone_tree_family (B : Finset V) (Ks : Finset (Finset V))
    (hB : TreeOn G B) (hd : ∀ K ∈ Ks, Disjoint B K)
    (hk : ∀ K ∈ Ks, TreeOn G K)
    (hanti : ∀ K ∈ Ks, ∀ L ∈ Ks, K ≠ L → Anticomplete G K L)
    (hu : ∀ K ∈ Ks, ∃ a ∈ K, ∃ b ∈ B, G.Adj a b ∧
      ∀ x ∈ K, ∀ y ∈ B, G.Adj x y → x = a ∧ y = b) :
    TreeOn G (B ∪ Ks.biUnion id) := by
  classical
  induction Ks using Finset.induction_on with
  | empty => simpa using hB
  | @insert K Ks hn ih =>
    have hrest := ih (fun L hL => hd L (Finset.mem_insert_of_mem hL))
      (fun L hL => hk L (Finset.mem_insert_of_mem hL))
      (fun L hL M hM => hanti L (Finset.mem_insert_of_mem hL) M (Finset.mem_insert_of_mem hM))
      (fun L hL => hu L (Finset.mem_insert_of_mem hL))
    have hK := Finset.mem_insert_self K Ks
    have anti : ∀ L ∈ Ks, Anticomplete G K L := fun L hL =>
      hanti K hK L (Finset.mem_insert_of_mem hL) (fun he => hn (he ▸ hL))
    have hd' : Disjoint (B ∪ Ks.biUnion id) K := by
      apply Finset.disjoint_left.mpr
      intro x hx hxK
      rcases Finset.mem_union.mp hx with hxB | hxR
      · exact Finset.disjoint_left.mp (hd K hK) hxB hxK
      · obtain ⟨L, hL, hxL⟩ := Finset.mem_biUnion.mp hxR
        exact Finset.disjoint_left.mp (anti L hL).1 hxK hxL
    obtain ⟨a, ha, b, hb, hab, huniq⟩ := hu K hK
    have ht := tree_union_unique_edge hrest (hk K hK) hd' ha
      (Finset.mem_union_left _ hb) hab (by
        intro x hx y hy hxy
        rcases Finset.mem_union.mp hy with hyB | hyR
        · exact huniq x hx y hyB hxy
        · obtain ⟨L, hL, hyL⟩ := Finset.mem_biUnion.mp hyR
          exact ((anti L hL).2 x hx y hyL hxy).elim)
    simpa [Finset.biUnion_insert, Finset.union_assoc, Finset.union_comm,
      Finset.union_left_comm] using ht

theorem components_anticomplete {S K L : Finset V}
    (hK : K ∈ components G S) (hL : L ∈ components G S) (hne : K ≠ L) :
    Anticomplete G K L := by
  have hd : Disjoint K L := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxL
    apply hne
    apply Finset.Subset.antisymm
    · exact component_subset_of_meets hL (Finset.mem_filter.mp hK).2.2.1
        (Finset.mem_filter.mp hK).2.1 ⟨x, Finset.mem_inter.mpr ⟨hxK, hxL⟩⟩
    · exact component_subset_of_meets hK (Finset.mem_filter.mp hL).2.2.1
        (Finset.mem_filter.mp hL).2.1 ⟨x, Finset.mem_inter.mpr ⟨hxL, hxK⟩⟩
  refine ⟨hd, ?_⟩
  intro x hx y hy hxy
  have hyK := (Finset.mem_filter.mp hK).2.2.2 x hx y ((Finset.mem_filter.mp hL).2.1 hy) hxy
  exact Finset.disjoint_left.mp hd hyK hy

-- lem:f-sep:117–122. Unique attachment EDGE, not merely unique attachment vertex.
theorem backbone_attachment (B : Finset V) (Es : Finset (Finset V))
    (hB : TreeOn G B)
    (hdis : ∀ E ∈ Es, Disjoint B E)
    (hanti : ∀ E ∈ Es, ∀ E' ∈ Es, E ≠ E' → Anticomplete G E E')
    (hf : ∀ E ∈ Es, (G.induce (E : Set V)).IsAcyclic)
    (ha : ∀ E ∈ Es, ∀ K ∈ components G E,
      ((K.product B).filter fun xy => G.Adj xy.1 xy.2).card = 1) :
    TreeOn G (B ∪ Es.biUnion id) := by
  classical
  let Ks := Es.biUnion (components G)
  have hcover : Ks.biUnion id = Es.biUnion id := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Ks]
    constructor
    · rintro ⟨K, ⟨E, hE, hK⟩, hx⟩
      exact ⟨E, hE, (Finset.mem_filter.mp hK).2.1 hx⟩
    · rintro ⟨E, hE, hx⟩
      obtain ⟨K, hK, hxK⟩ := component_cover E x hx
      exact ⟨K, ⟨E, hE, hK⟩, hxK⟩
  rw [← hcover]
  apply backbone_tree_family B Ks hB
  · intro K hK
    obtain ⟨E, hE, hKE⟩ := Finset.mem_biUnion.mp hK
    exact (hdis E hE).mono_right (Finset.mem_filter.mp hKE).2.1
  · intro K hK
    obtain ⟨E, hE, hKE⟩ := Finset.mem_biUnion.mp hK
    exact ⟨(Finset.mem_filter.mp hKE).2.2.1,
      acyclic_subset (Finset.mem_filter.mp hKE).2.1 (hf E hE)⟩
  · intro K hK L hL hne
    obtain ⟨E, hE, hKE⟩ := Finset.mem_biUnion.mp hK
    obtain ⟨F, hF, hLF⟩ := Finset.mem_biUnion.mp hL
    by_cases he : E = F
    · subst F
      exact components_anticomplete hKE hLF hne
    · have h := hanti E hE F hF he
      have hKS := (Finset.mem_filter.mp hKE).2.1
      have hLS := (Finset.mem_filter.mp hLF).2.1
      exact ⟨h.1.mono hKS hLS, fun x hx y hy => h.2 x (hKS hx) y (hLS hy)⟩
  · intro K hK
    obtain ⟨E, hE, hKE⟩ := Finset.mem_biUnion.mp hK
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (ha E hE K hKE)
    have hm : p ∈ (K.product B).filter (fun xy => G.Adj xy.1 xy.2) := by rw [hp]; simp
    obtain ⟨hpm, hadj⟩ := Finset.mem_filter.mp hm
    obtain ⟨hpa, hpb⟩ := Finset.mem_product.mp hpm
    refine ⟨p.1, hpa, p.2, hpb, hadj, ?_⟩
    intro x hx y hy hxy
    have hm' : (x, y) ∈ (K.product B).filter (fun xy => G.Adj xy.1 xy.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
    rw [hp, Finset.mem_singleton] at hm'
    exact ⟨congrArg Prod.fst hm', congrArg Prod.snd hm'⟩

-- Transport an induced tree through a graph embedding.
theorem tree_image {W : Type*} [Fintype W] [DecidableEq W]
    {J : SimpleGraph W} (f : J ↪g G) {S : Finset W} (ht : TreeOn J S) :
    TreeOn G (S.image f) := by
  let e : (J.induce (S : Set W)) ≃g G.induce ((S.image f : Finset V) : Set V) :=
    { toEquiv := Equiv.ofBijective
        (fun x => ⟨f x, Finset.mem_image.mpr ⟨x, x.property, rfl⟩⟩)
        ⟨fun x y h => Subtype.ext (f.injective (congrArg Subtype.val h)), by
          intro y
          obtain ⟨x, hx, he⟩ := Finset.mem_image.mp y.property
          exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩
      map_rel_iff' := by intro x y; exact f.map_adj_iff }
  exact e.isTree_iff.mp ht

theorem treeNumber_le_of_bound {H : Finset V} {n : ℕ}
    (hb : ∀ T ⊆ H, TreeOn G T → T.card ≤ n) : treeNumber G H ≤ n := by
  apply csSup_le'
  rintro k ⟨T, rfl, ht⟩
  let f := SimpleGraph.Embedding.induce (G := G) (H : Set V)
  have he : T.image f ⊆ H := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  have h := hb _ he (tree_image f ht)
  rwa [Finset.card_image_of_injective _ f.injective] at h

-- A shortest mask-to-tree path, with its final tree vertex removed.
theorem shortest_tree_bridge {H U T : Finset V} (hc : ConnectedOn G H)
    (hu : U.Nonempty) (hUH : U ⊆ H) (hTH : T ⊆ H) (ht : TreeOn G T)
    (hd : Disjoint U T) :
    ∃ B ⊆ H, ∃ r ∈ B, TreeOn G B ∧ Disjoint B T ∧ (B ∩ U).card = 1 ∧
      (T.filter (G.Adj r)).Nonempty ∧
      ∀ b ∈ B, ∀ t ∈ T, G.Adj b t → b = r := by
  let J := G.induce (H : Set V)
  let P : Finset (↥(H : Set V) × ↥(H : Set V)) :=
    Finset.univ.filter (fun ab => ab.1.val ∈ U ∧ ab.2.val ∈ T)
  have hP : P.Nonempty := by
    obtain ⟨u, hu⟩ := hu
    obtain ⟨t⟩ := ht.connected.nonempty
    exact ⟨(⟨u, hUH hu⟩, ⟨t, hTH t.property⟩), by simp [P, hu, t.property]⟩
  obtain ⟨ab, hab, hmin⟩ := Finset.exists_min_image P (fun ab => J.dist ab.1 ab.2) hP
  have haU := (Finset.mem_filter.mp hab).2.1
  have hbT := (Finset.mem_filter.mp hab).2.2
  obtain ⟨p, hp, hlen⟩ := hc.exists_path_of_dist ab.1 ab.2
  have hmin' : ∀ a b : (H : Set V), a.val ∈ U → b.val ∈ T →
      ∀ q : J.Walk a b, p.length ≤ q.length := by
    intro a b ha hb q
    exact hlen.le.trans ((hmin (a, b) (by simp [P, ha, hb])).trans (J.dist_le q))
  have hpos : 0 < p.length := by
    by_contra hn
    have he := p.eq_of_length_eq_zero (by omega)
    exact Finset.disjoint_left.mp hd haU (congrArg Subtype.val he ▸ hbT)
  let q := p.take (p.length - 1)
  let f := SimpleGraph.Embedding.induce (G := G) (H : Set V)
  let B := q.support.toFinset.image f
  let r : V := (p.getVert (p.length - 1)).val
  have hBmem : ∀ b ∈ B, ∃ i < p.length, (p.getVert i).val = b := by
    intro b hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
      (List.mem_toFinset.mp hy)
    have hi' : i ≤ p.length - 1 := by
      simpa [q, SimpleGraph.Walk.take_length, Nat.min_eq_left (Nat.sub_le _ _)] using hil
    refine ⟨i, by omega, ?_⟩
    simpa [q, SimpleGraph.Walk.take_getVert, Nat.min_eq_right hi', f] using congrArg Subtype.val hi
  have haB : ab.1.val ∈ B := Finset.mem_image.mpr ⟨ab.1, by simp [q], rfl⟩
  have hrB : r ∈ B := Finset.mem_image.mpr ⟨p.getVert (p.length - 1), by simp [q], rfl⟩
  have hBTree : TreeOn G B := tree_image f
    (q.induce_support_isTree_of_length_eq_dist
      (SimpleGraph.length_eq_dist_of_subwalk hlen (p.isSubwalk_take _)))
  have hBT : Disjoint B T := by
    apply Finset.disjoint_left.mpr
    intro b hb hbT
    obtain ⟨i, hi, he⟩ := hBmem b hb
    have hh := hmin' ab.1 (p.getVert i) haU (he ▸ hbT) (p.take i)
    simp only [SimpleGraph.Walk.take_length] at hh
    omega
  have hBU : B ∩ U = {ab.1.val} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.mem_inter.mpr ⟨haB, haU⟩, ?_⟩
    intro b hb
    obtain ⟨i, hi, he⟩ := hBmem b (Finset.mem_inter.mp hb).1
    have hh := hmin' (p.getVert i) ab.2 (he ▸ (Finset.mem_inter.mp hb).2) hbT (p.drop i)
    simp only [SimpleGraph.Walk.drop_length] at hh
    have hi0 : i = 0 := by omega
    simpa [hi0] using he.symm
  refine ⟨B, ?_, r, hrB, hBTree, hBT, by simp [hBU], ?_, ?_⟩
  · intro b hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact y.property
  · refine ⟨ab.2.val, Finset.mem_filter.mpr ⟨hbT, ?_⟩⟩
    have he := p.adj_getVert_succ (show p.length - 1 < p.length by omega)
    simpa [r, Nat.sub_add_cancel (show 1 ≤ p.length by omega)] using he
  · intro b hb t ht hbt
    obtain ⟨i, hi, he⟩ := hBmem b hb
    have hadj : J.Adj (p.getVert i) ⟨t, hTH ht⟩ := by
      change G.Adj (p.getVert i).val t
      rwa [he]
    have hh := hmin' ab.1 ⟨t, hTH ht⟩ haU ht ((p.take i).concat hadj)
    simp only [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.take_length] at hh
    have hi' : i = p.length - 1 := by omega
    exact he.symm.trans (congrArg (fun j => (p.getVert j).val) hi')

-- Attach the larger parity forest to the last vertex of the bridge.
theorem forest_from_disjoint_tree {H U T : Finset V} (hc : ConnectedOn G H)
    (hu : U.Nonempty) (hUH : U ⊆ H) (hTH : T ⊆ H) (ht : TreeOn G T)
    (hd : Disjoint U T) : (T.card + 1) / 2 + 1 ≤ forestNumber G H U := by
  obtain ⟨B, hBH, r, hr, hB, hBT, hBU, hN, hcontact⟩ :=
    shortest_tree_bridge hc hu hUH hTH ht hd
  let N := T.filter (G.Adj r)
  obtain ⟨A, C, hAC, hcover, hA, hC⟩ := parity_partition T N ht hN (Finset.filter_subset _ _)
  have hAT : A ⊆ T := hcover ▸ Finset.subset_union_left
  have hCT : C ⊆ T := hcover ▸ Finset.subset_union_right
  have hex : ∃ E ⊆ T, RootedForest G N E ∧ (T.card + 1) / 2 ≤ E.card := by
    have hcard := Finset.card_union_of_disjoint hAC
    rw [hcover] at hcard
    by_cases hh : (T.card + 1) / 2 ≤ A.card
    · exact ⟨A, hAT, hA, hh⟩
    · exact ⟨C, hCT, hC, by omega⟩
  obtain ⟨E, hET, hf, hsize⟩ := hex
  have hBE : Disjoint B E := hBT.mono_right hET
  have htree : TreeOn G (B ∪ E) := by
    have hh := backbone_attachment B {E} hB
      (by intro F hF; simpa using (Finset.mem_singleton.mp hF) ▸ hBE)
      (by intro F hF F' hF' hne; exact (hne ((Finset.mem_singleton.mp hF).trans
        (Finset.mem_singleton.mp hF').symm)).elim)
      (by intro F hF; have he := Finset.mem_singleton.mp hF; subst F; exact hf.1) ?_
    · simpa using hh
    intro F hF K hK
    have heF := Finset.mem_singleton.mp hF
    subst F
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hf.2 K hK)
    have haKN : a ∈ K ∩ N := by rw [ha]; simp
    have haK := (Finset.mem_inter.mp haKN).1
    have har := (Finset.mem_filter.mp (Finset.mem_inter.mp haKN).2).2
    apply Finset.card_eq_one.mpr
    refine ⟨(a, r), ?_⟩
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haK, hr⟩, har.symm⟩, ?_⟩
    intro xy hxy
    obtain ⟨hxy, hadj⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    have hxT := hET ((Finset.mem_filter.mp hK).2.1 hx)
    have hyr := hcontact xy.2 hy xy.1 hxT hadj.symm
    have hxN : xy.1 ∈ N := Finset.mem_filter.mpr ⟨hxT, hyr ▸ hadj.symm⟩
    have hxa : xy.1 = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_inter.mpr ⟨hx, hxN⟩)
    exact Prod.ext hxa hyr
  have hEU : Disjoint E U := (hd.mono_right hET).symm
  have hroot : ((B ∪ E) ∩ U).card = 1 := by
    rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hEU, Finset.union_empty]
    exact hBU
  have hle := forest_le_number H U (B ∪ E) (Finset.union_subset hBH (hET.trans hTH))
    (tree_rooted_forest htree hroot)
  have hbpos := Finset.card_pos.mpr (show B.Nonempty from ⟨r, hr⟩)
  rw [Finset.card_union_of_disjoint hBE] at hle
  omega

-- lem:f-comp, sec1_foundations.tex:154–159 (all three assertions).
theorem component_attachment (H U : Finset V) (hc : ConnectedOn G H)
    (hu : U.Nonempty) (hsub : U ⊆ H) : weight G H ≤ forestNumber G H U := by
  have hb : treeNumber G H ≤ 2 * forestNumber G H U := by
    apply treeNumber_le_of_bound
    intro T hTH ht
    by_cases hmeet : (T ∩ U).Nonempty
    · have h := half_attachment T U ht hmeet
      have hm : forestNumber G T U ≤ forestNumber G H U := by
        apply Finset.sup_le
        intro E hE
        obtain ⟨he, hf⟩ := Finset.mem_filter.mp hE
        exact forest_le_number H U E ((Finset.mem_powerset.mp he).trans hTH) hf
      omega
    · have hd : Disjoint U T := by
        apply Finset.disjoint_left.mpr
        intro x hxU hxT
        exact hmeet ⟨x, Finset.mem_inter.mpr ⟨hxT, hxU⟩⟩
      have hh := forest_from_disjoint_tree hc hu hsub hTH ht hd
      omega
  unfold weight
  omega

theorem rooted_full_iff (H E : Finset V) (hEH : E ⊆ H) :
    RootedForest G H E ↔ Independent G E := by
  constructor
  · intro hf x hx y hy hxy
    obtain ⟨K, hK, hxK⟩ := component_cover E x hx
    have hcomp := (Finset.mem_filter.mp hK).2
    have hyK := hcomp.2.2 x hxK y hy hxy
    have hKH : K ⊆ H := hcomp.1.trans hEH
    have hcard : K.card = 1 := by
      simpa [Finset.inter_eq_left.mpr hKH] using hf.2 K hK
    have heq := Finset.card_le_one.mp hcard.le x hxK y hyK
    exact hxy.ne heq
  · intro hi
    have hbot : G.induce (E : Set V) = ⊥ := by
      ext a b
      exact iff_false_intro (hi a a.property b b.property)
    refine ⟨?_, ?_⟩
    · rw [hbot]
      exact isAcyclic_bot
    · intro K hK
      have hcomp := (Finset.mem_filter.mp hK).2
      have hbotK : G.induce (K : Set V) = ⊥ := by
        ext a b
        exact iff_false_intro (hi a (hcomp.1 a.property) b (hcomp.1 b.property))
      have hc := hcomp.2.1
      change (G.induce (K : Set V)).Connected at hc
      rw [hbotK] at hc
      have hss := (connected_bot_iff.mp hc).1
      have hle : K.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        exact congrArg Subtype.val (hss.elim (⟨a, ha⟩ : (K : Set V)) ⟨b, hb⟩)
      have hpos := Finset.card_pos.mpr (component_nonempty hK)
      rw [Finset.inter_eq_left.mpr (hcomp.1.trans hEH)]
      omega

-- Identity used in lem:f-comp:169 and lem:f-mask:785.
theorem full_mask_independence (H : Finset V) :
    forestNumber G H H = independenceNumber G H := by
  unfold forestNumber independenceNumber
  congr 1
  ext E
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact and_congr_right fun h => rooted_full_iff H E h

theorem clique_independence_le_one {H : Finset V} (hc : Clique G H) :
    independenceNumber G H ≤ 1 := by
  apply Finset.sup_le
  intro E hE
  obtain ⟨he, hi⟩ := Finset.mem_filter.mp hE
  have hs := Finset.mem_powerset.mp he
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra hn
  exact hi a ha b hb (hc a (hs ha) b (hs hb) hn)

theorem clique_of_independence_le_one {H : Finset V}
    (hi : independenceNumber G H ≤ 1) : Clique G H := by
  intro a ha b hb hab
  by_contra hn
  have hp : Independent G {a, b} := by
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact G.loopless.irrefl _
    · exact hn
    · exact fun h => hn h.symm
    · exact G.loopless.irrefl _
  have hle : ({a, b} : Finset V).card ≤ independenceNumber G H :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (by simp [Finset.insert_subset_iff, ha, hb]), hp⟩)
  simp [hab] at hle
  omega

theorem clique_connected {H : Finset V} (hc : Clique G H) (hn : H.Nonempty) :
    ConnectedOn G H := by
  have : Nonempty (H : Set V) := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  refine ⟨?_⟩
  intro x y
  by_cases he : x = y
  · subst y; exact .rfl
  · have hadj : (G.induce (H : Set V)).Adj x y :=
      hc x x.property y y.property (fun h => he (Subtype.ext h))
    exact hadj.reachable

theorem clique_acyclic_card_le_two {E : Finset V} (hc : Clique G E)
    (hf : (G.induce (E : Set V)).IsAcyclic) : E.card ≤ 2 := by
  by_contra hn
  obtain ⟨a, ha, b, hb, c, hcE, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < E.card)
  let a' : (E : Set V) := ⟨a, ha⟩
  let b' : (E : Set V) := ⟨b, hb⟩
  let c' : (E : Set V) := ⟨c, hcE⟩
  have hab' : (G.induce (E : Set V)).Adj a' b' := hc a ha b hb hab
  have hbc' : (G.induce (E : Set V)).Adj b' c' := hc b hb c hcE hbc
  have hac' : (G.induce (E : Set V)).Adj a' c' := hc a ha c hcE hac
  let p := SimpleGraph.Walk.cons hab' (SimpleGraph.Walk.cons hbc' .nil)
  have hp : p.IsPath := by
    simp [p, SimpleGraph.Walk.isPath_def, a', b', c', hab, hac, hbc]
  have he := hf.eq_snd_of_adj_start hp hac' (by simp [p])
  exact hbc (congrArg Subtype.val he).symm

theorem forest_value_one_iff (H U : Finset V) (hc : ConnectedOn G H)
    (hu : U.Nonempty) (hsub : U ⊆ H) :
    forestNumber G H U = 1 ↔ Clique G H ∧ U = H := by
  constructor
  · intro hv
    have he : U = H := by
      by_contra hn
      have := forest_two_le_of_proper hc hu hsub hn
      omega
    subst U
    exact ⟨clique_of_independence_le_one (by rw [← full_mask_independence]; exact hv.le), rfl⟩
  · rintro ⟨hk, rfl⟩
    apply Nat.le_antisymm
    · rw [full_mask_independence]
      exact clique_independence_le_one hk
    · exact forest_pos hu hsub

theorem clique_proper_mask (H U : Finset V) (hc : Clique G H)
    (hu : U.Nonempty) (hsub : U ⊆ H) (hproper : U ≠ H) :
    forestNumber G H U = 2 := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro E hE
    obtain ⟨he, hf⟩ := Finset.mem_filter.mp hE
    have hs := Finset.mem_powerset.mp he
    exact clique_acyclic_card_le_two (fun a ha b hb => hc a (hs ha) b (hs hb)) hf.1
  · exact forest_two_le_of_proper (clique_connected hc (hu.mono hsub)) hu hsub hproper

-- First assertion of lem:f-f2, independently discharged.
theorem value_two_independence (H A : Finset V) (hAH : A ⊆ H)
    (hv : forestNumber G H A = 2) : independenceNumber G A ≤ 2 := by
  rw [← full_mask_independence A]
  apply le_trans (b := forestNumber G H A) ?_ hv.le
  apply Finset.sup_le
  intro E hE
  obtain ⟨he, hf⟩ := Finset.mem_filter.mp hE
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp he).trans hAH), hf⟩)

-- Independently proved consequences needed in the remaining mask arguments.
theorem forest_two_le_of_nonclique {H U : Finset V} (hc : ConnectedOn G H)
    (hn : ¬ Clique G H) (hu : U.Nonempty) (hsub : U ⊆ H) :
    2 ≤ forestNumber G H U := by
  have hpos := forest_pos (G := G) hu hsub
  have hne : forestNumber G H U ≠ 1 := fun h =>
    hn ((forest_value_one_iff H U hc hu hsub).mp h).1
  omega

theorem value_two_mask_proper {H U : Finset V} (hi : 3 ≤ independenceNumber G H)
    (hv : forestNumber G H U = 2) : U ≠ H := by
  intro he
  subst U
  rw [full_mask_independence] at hv
  omega

theorem disjoint_clique_masks_four {H U W : Finset V} (hc : Clique G H)
    (hu : U.Nonempty) (hw : W.Nonempty) (huH : U ⊆ H) (hwH : W ⊆ H)
    (hd : Disjoint U W) : 4 ≤ forestNumber G H U + forestNumber G H W := by
  have huP : U ≠ H := by
    intro he
    obtain ⟨w, hw⟩ := hw
    exact Finset.disjoint_left.mp hd (he ▸ hwH hw) hw
  have hwP : W ≠ H := by
    intro he
    obtain ⟨u, hu⟩ := hu
    exact Finset.disjoint_left.mp hd hu (he ▸ huH hu)
  rw [clique_proper_mask H U hc hu huH huP, clique_proper_mask H W hc hw hwH hwP]

-- Unions of whole components retain precisely those components.
theorem component_biUnion_mem {E : Finset V} {Cs : Finset (Finset V)}
    (hs : Cs ⊆ components G E) {K : Finset V}
    (hK : K ∈ components G (Cs.biUnion id)) : K ∈ Cs := by
  obtain ⟨x, hx⟩ := component_nonempty hK
  have hKS := (Finset.mem_filter.mp hK).2.1
  obtain ⟨L, hL, hxL⟩ := Finset.mem_biUnion.mp (hKS hx)
  have hSE : Cs.biUnion id ⊆ E := by
    intro y hy
    obtain ⟨C, hC, hyC⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp (hs hC)).2.1 hyC
  have hKL : K ⊆ L := component_subset_of_meets (hs hL)
    (Finset.mem_filter.mp hK).2.2.1 (hKS.trans hSE)
    ⟨x, Finset.mem_inter.mpr ⟨hx, hxL⟩⟩
  have hLK : L ⊆ K := component_subset_of_meets hK
    (Finset.mem_filter.mp (hs hL)).2.2.1
    (fun y hy => Finset.mem_biUnion.mpr ⟨L, hL, hy⟩)
    ⟨x, Finset.mem_inter.mpr ⟨hxL, hx⟩⟩
  exact (Finset.Subset.antisymm hKL hLK) ▸ hL

-- Each sole mark can be assigned to one of the two allowed root pairs.
theorem split_rooted_forest {H U W Z E : Finset V} (hEH : E ⊆ H)
    (hf : RootedForest G (U ∪ W ∪ Z) E) (hd : Disjoint W Z) :
    E.card ≤ pairNumber G H U W + pairNumber G H U Z := by
  let Cs := components G E
  let good := fun K : Finset V => (K ∩ U).card + (K ∩ W).card = 1
  let C₁ := Cs.filter good
  let C₂ := Cs.filter (fun K => ¬ good K)
  let E₁ := C₁.biUnion id
  let E₂ := C₂.biUnion id
  have sub : ∀ D : Finset (Finset V), D ⊆ Cs → D.biUnion id ⊆ E := by
    intro D hD x hx
    obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp (hD hK)).2.1 hxK
  have hs₁ : C₁ ⊆ Cs := Finset.filter_subset _ _
  have hs₂ : C₂ ⊆ Cs := Finset.filter_subset _ _
  have hf₁ : PairForest G U W E₁ := by
    refine ⟨acyclic_subset (sub C₁ hs₁) hf.1, ?_⟩
    intro K hK
    exact (Finset.mem_filter.mp (component_biUnion_mem hs₁ hK)).2
  have hf₂ : PairForest G U Z E₂ := by
    refine ⟨acyclic_subset (sub C₂ hs₂) hf.1, ?_⟩
    intro K hK
    obtain ⟨hKC, hbad⟩ := Finset.mem_filter.mp (component_biUnion_mem hs₂ hK)
    obtain ⟨a, he⟩ := Finset.card_eq_one.mp (hf.2 K hKC)
    have one : ∀ M ⊆ U ∪ W ∪ Z, K ∩ M = if a ∈ M then {a} else ∅ := by
      intro M hM
      ext x
      have ha : a ∈ K := (Finset.mem_inter.mp (by rw [he]; simp)).1
      have hx : x ∈ K → x ∈ M → x = a := by
        intro hxK hxM
        have : x ∈ K ∩ (U ∪ W ∪ Z) := Finset.mem_inter.mpr ⟨hxK, hM hxM⟩
        exact Finset.mem_singleton.mp (he ▸ this)
      by_cases ham : a ∈ M
      · simp only [if_pos ham, Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => hx h.1 h.2, fun h => h ▸ ⟨ha, ham⟩⟩
      · simp only [if_neg ham, Finset.mem_inter, Finset.notMem_empty, iff_false]
        exact fun h => ham (hx h.1 h.2 ▸ h.2)
    have hu := one U (by intro x hx; simp [hx])
    have hw := one W (by intro x hx; simp [hx])
    have hz := one Z (by intro x hx; simp [hx])
    have ham : a ∈ U ∪ W ∪ Z := (Finset.mem_inter.mp (by rw [he]; simp)).2
    have hnot : ¬ (a ∈ W ∧ a ∈ Z) := fun h => Finset.disjoint_left.mp hd h.1 h.2
    dsimp [good] at hbad
    rw [hu, hw] at hbad
    rw [hu, hz]
    by_cases hU : a ∈ U <;> by_cases hW : a ∈ W <;> by_cases hZ : a ∈ Z <;>
      simp_all
  have hcover : E ⊆ E₁ ∪ E₂ := by
    intro x hx
    obtain ⟨K, hK, hxK⟩ := component_cover E x hx
    by_cases hk : good K
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨K, Finset.mem_filter.mpr ⟨hK, hk⟩, hxK⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨K, Finset.mem_filter.mpr ⟨hK, hk⟩, hxK⟩)
  have h₁ : E₁.card ≤ pairNumber G H U W := Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((sub C₁ hs₁).trans hEH), hf₁⟩)
  have h₂ : E₂.card ≤ pairNumber G H U Z := Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((sub C₂ hs₂).trans hEH), hf₂⟩)
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add h₁ h₂))

-- lem:f-split, sec1_foundations.tex:437–443; general connected H.
theorem splitting_pair_forests (H U W Z : Finset V) (hc : ConnectedOn G H)
    (hu : U.Nonempty) (hw : W.Nonempty) (hz : Z.Nonempty)
    (huH : U ⊆ H) (hwH : W ⊆ H) (hzH : Z ⊆ H) (hd : Disjoint W Z) :
    weight G H ≤ pairNumber G H U W + pairNumber G H U Z := by
  apply (component_attachment H (U ∪ W ∪ Z) hc
    (hu.mono (by intro x hx; simp [hx])) (by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact huH hx
        · exact hwH hx
      · exact hzH hx)).trans
  apply Finset.sup_le
  intro E hE
  obtain ⟨hEH, hf⟩ := Finset.mem_filter.mp hE
  exact split_rooted_forest (Finset.mem_powerset.mp hEH) hf hd

-- The two rooted three-vertex trees excluded by a value-two mask.
theorem value_two_no_rooted_triple {H A T : Finset V}
    (hv : forestNumber G H A = 2) (hTH : T ⊆ H)
    (ht : TreeOn G T) (hr : (T ∩ A).card = 1) (hthree : T.card = 3) : False := by
  have h := forest_le_number H A T hTH (tree_rooted_forest ht hr)
  omega

theorem value_two_outside_step {H A : Finset V} (hv : forestNumber G H A = 2)
    {a k l : V} (ha : a ∈ A) (haH : a ∈ H) (hk : k ∈ H) (hl : l ∈ H)
    (hkA : k ∉ A) (hlA : l ∉ A) (hak : G.Adj a k) (hkl : G.Adj k l) :
    G.Adj a l := by
  by_contra hn
  have hal : a ≠ l := fun he => hlA (he ▸ ha)
  have ht : TreeOn G {l, a, k} := (edge_tree hak).induce_insert_of_unique_adj
    (by simp [hal.symm, hkl.ne.symm]) (by simp) hkl.symm (by
      intro b hb hlb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hn hlb.symm).elim
      · exact Finset.mem_singleton.mp hb)
  apply value_two_no_rooted_triple hv (by simp [Finset.insert_subset_iff, haH, hk, hl]) ht
  · simp [ha, hkA, hlA]
  · simp [hal.symm, hkl.ne.symm, hak.ne]

theorem value_two_outside_neighbors {H A : Finset V} (hv : forestNumber G H A = 2)
    {a k l : V} (ha : a ∈ A) (haH : a ∈ H) (hk : k ∈ H) (hl : l ∈ H)
    (hkA : k ∉ A) (hlA : l ∉ A) (hak : G.Adj a k) (hal : G.Adj a l)
    (hkl : k ≠ l) : G.Adj k l := by
  by_contra hn
  have ht : TreeOn G {l, a, k} := (edge_tree hak).induce_insert_of_unique_adj
    (by simp [hal.ne.symm, hkl.symm]) (by simp) hal.symm (by
      intro b hb hlb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rfl
      · have he := Finset.mem_singleton.mp hb
        subst b
        exact (hn hlb.symm).elim)
  apply value_two_no_rooted_triple hv (by simp [Finset.insert_subset_iff, haH, hk, hl]) ht
  · simp [ha, hkA, hlA]
  · simp [hal.ne.symm, hkl.symm, hak.ne]

theorem component_collar_nonempty {H A K : Finset V} (hc : ConnectedOn G H)
    (ha : A.Nonempty) (hAH : A ⊆ H) (hK : K ∈ components G (H \ A)) :
    (boundary G K ∩ A).Nonempty := by
  have hs := (Finset.mem_filter.mp hK).2.1
  have hKH : K ⊆ H := hs.trans Finset.sdiff_subset
  have hne : K ≠ H := by
    obtain ⟨a, ha⟩ := ha
    intro he
    exact (Finset.mem_sdiff.mp (hs (he ▸ hAH ha))).2 ha
  obtain ⟨k, hk, a, haH, haK, hka⟩ := crossing_edge hc (component_nonempty hK) hKH hne
  have haA : a ∈ A := by
    by_contra hn
    exact haK ((Finset.mem_filter.mp hK).2.2.2 k hk a
      (Finset.mem_sdiff.mpr ⟨haH, hn⟩) hka)
  exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, haK, k, hk, hka.symm⟩, haA⟩⟩

theorem value_two_component_complete {H A K : Finset V}
    (hAH : A ⊆ H) (hv : forestNumber G H A = 2)
    (hK : K ∈ components G (H \ A)) : CompleteTo G K (boundary G K ∩ A) := by
  intro k hk a ha
  have haA := (Finset.mem_inter.mp ha).2
  obtain ⟨_, z, hz, haz⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
  have hs := (Finset.mem_filter.mp hK).2.1
  have hcl : K ⊆ K.filter (G.Adj a) := by
    apply connected_subset_closed (Finset.mem_filter.mp hK).2.2.1
    · exact ⟨z, Finset.mem_inter.mpr ⟨hz, Finset.mem_filter.mpr ⟨hz, haz⟩⟩⟩
    · intro x hx y hy hxy
      have hx' := Finset.mem_filter.mp hx
      have hxS := Finset.mem_sdiff.mp (hs hx'.1)
      have hyS := Finset.mem_sdiff.mp (hs hy)
      exact Finset.mem_filter.mpr ⟨hy, value_two_outside_step hv haA (hAH haA)
        hxS.1 hyS.1 hxS.2 hyS.2 hx'.2 hxy⟩
  exact (Finset.mem_filter.mp (hcl hk)).2.symm

theorem component_collar_anticomplete {H A K : Finset V}
    (hK : K ∈ components G (H \ A)) :
    Anticomplete G K (H \ (K ∪ (boundary G K ∩ A))) := by
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ hx)
  intro x hx y hy hxy
  have hy' := Finset.mem_sdiff.mp hy
  have hyK : y ∉ K := fun h => hy'.2 (Finset.mem_union_left _ h)
  by_cases hyA : y ∈ A
  · exact hy'.2 (Finset.mem_union_right _ (Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyK, x, hx, hxy.symm⟩, hyA⟩))
  · exact hyK ((Finset.mem_filter.mp hK).2.2.2 x hx y
      (Finset.mem_sdiff.mpr ⟨hy'.1, hyA⟩) hxy)

theorem acyclic_insert_isolated {E : Finset V} {v : V}
    (hf : (G.induce (E : Set V)).IsAcyclic)
    (hn : ∀ x ∈ E, ¬ G.Adj v x) :
    (G.induce ((insert v E : Finset V) : Set V)).IsAcyclic := by
  intro x c hc
  let f := SimpleGraph.Embedding.induce (G := G) ((insert v E : Finset V) : Set V)
  let q := c.map f.toHom
  have hq : q.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective f.injective).mpr hc
  have hm : ∀ y ∈ q.support, y ∈ insert v E := by
    intro y hy
    change y ∈ (c.map f.toHom).support at hy
    rw [SimpleGraph.Walk.support_map] at hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact z.property
  have hvq : v ∉ q.support := by
    intro hv
    let r := q.rotate v hv
    have hr : r.IsCycle := hq.rotate hv
    have hadj := r.adj_snd hr.not_nil
    have hmem := hm r.snd ((q.mem_support_rotate_iff v hv).mp (r.getVert_mem_support 1))
    rcases Finset.mem_insert.mp hmem with he | he
    · exact hadj.ne he.symm
    · exact hn _ he hadj
  have hs : ∀ y ∈ q.support, y ∈ (E : Set V) := by
    intro y hy
    rcases Finset.mem_insert.mp (hm y hy) with rfl | he
    · exact (hvq hy).elim
    · exact he
  have hi : (q.induce (E : Set V) hs).IsCycle := by
    apply (SimpleGraph.Walk.isCycle_map_iff_of_injective
      (f := (SimpleGraph.Embedding.induce (G := G) (E : Set V)).toHom)
      (SimpleGraph.Embedding.induce (G := G) (E : Set V)).injective).mp
    rw [SimpleGraph.Walk.map_induce]
    exact hq
  exact hf _ hi

theorem value_two_collar_complete {H A K : Finset V}
    (hAH : A ⊆ H) (hv : forestNumber G H A = 2)
    (hK : K ∈ components G (H \ A)) :
    CompleteTo G (boundary G K ∩ A) (A \ (boundary G K ∩ A)) := by
  intro a ha b hb
  have haA := (Finset.mem_inter.mp ha).2
  have hbA := (Finset.mem_sdiff.mp hb).1
  obtain ⟨k, hk⟩ := component_nonempty hK
  have hkS := Finset.mem_sdiff.mp ((Finset.mem_filter.mp hK).2.1 hk)
  have hak := (value_two_component_complete hAH hv hK k hk a ha).symm
  have hbk : ¬ G.Adj b k := by
    intro h
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (fun hbK => (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hK).2.1 hbK)).2 hbA),
        k, hk, h⟩, hbA⟩)
  by_contra hn
  have he : RootedForest G A {a, k} := tree_rooted_forest (edge_tree hak) (by simp [haA, hkS.2])
  have hi : ∀ x ∈ ({a, k} : Finset V), ¬ G.Adj b x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact fun h => hn h.symm
    · exact (Finset.mem_singleton.mp hx) ▸ hbk
  have hf := rooted_insert_isolated he hbA (acyclic_insert_isolated he.1 hi) hi
  have hle := forest_le_number H A {b, a, k}
    (by simp [Finset.insert_subset_iff, hAH haA, hAH hbA, hkS.1]) hf
  have hba : b ≠ a := fun heq => (Finset.mem_sdiff.mp hb).2 (heq ▸ ha)
  have hbk' : b ≠ k := fun heq => hkS.2 (heq ▸ hbA)
  simp [hba, hbk', hak.ne, hv] at hle

-- lem:f-f2, sec1_foundations.tex:621–637, including full masks.
theorem value_two_structure (H A : Finset V) (hc : ConnectedOn G H)
    (ha : A.Nonempty) (hsub : A ⊆ H) (hv : forestNumber G H A = 2) :
    independenceNumber G A ≤ 2 ∧
    (∀ K ∈ components G (H \ A),
      Clique G K ∧ CompleteTo G K (boundary G K ∩ A) ∧
      Anticomplete G K (H \ (K ∪ (boundary G K ∩ A)))) ∧
    (∀ K ∈ components G (H \ A), (boundary G K ∩ A).Nonempty ∧
      CompleteTo G (boundary G K ∩ A) (A \ (boundary G K ∩ A))) ∧
    (∀ K ∈ components G (H \ A), ∀ L ∈ components G (H \ A), K ≠ L →
      Disjoint (boundary G K ∩ A) (boundary G L ∩ A)) ∧
    (A ≠ H → ¬ IsJoin G H → 2 ≤ (components G (H \ A)).card) := by
  have hcomplete := fun K hK => value_two_component_complete hsub hv (K := K) hK
  have hnonempty := fun K hK => component_collar_nonempty hc ha hsub (K := K) hK
  have hcollar := fun K hK => value_two_collar_complete hsub hv (K := K) hK
  refine ⟨value_two_independence H A hsub hv, ?_, ?_, ?_, ?_⟩
  · intro K hK
    refine ⟨?_, hcomplete K hK, component_collar_anticomplete hK⟩
    obtain ⟨a, ha⟩ := hnonempty K hK
    intro k hk l hl hkl
    have hs := (Finset.mem_filter.mp hK).2.1
    exact value_two_outside_neighbors hv (Finset.mem_inter.mp ha).2
      (hsub (Finset.mem_inter.mp ha).2) (Finset.mem_sdiff.mp (hs hk)).1
      (Finset.mem_sdiff.mp (hs hl)).1 (Finset.mem_sdiff.mp (hs hk)).2
      (Finset.mem_sdiff.mp (hs hl)).2
      (hcomplete K hK k hk a ha).symm (hcomplete K hK l hl a ha).symm hkl
  · intro K hK
    exact ⟨hnonempty K hK, hcollar K hK⟩
  · intro K hK L hL hne
    apply Finset.disjoint_left.mpr
    intro a haK haL
    obtain ⟨k, hk⟩ := component_nonempty hK
    obtain ⟨l, hl⟩ := component_nonempty hL
    have hsK := Finset.mem_sdiff.mp ((Finset.mem_filter.mp hK).2.1 hk)
    have hsL := Finset.mem_sdiff.mp ((Finset.mem_filter.mp hL).2.1 hl)
    have hanti := components_anticomplete hK hL hne
    have hkl : k ≠ l := fun he => Finset.disjoint_left.mp hanti.1 hk (he ▸ hl)
    exact hanti.2 k hk l hl (value_two_outside_neighbors hv
      (Finset.mem_inter.mp haK).2 (hsub (Finset.mem_inter.mp haK).2)
      hsK.1 hsL.1 hsK.2 hsL.2 (hcomplete K hK k hk a haK).symm
      (hcomplete L hL l hl a haL).symm hkl)
  · intro hproper hj
    by_contra hlt
    have hle : (components G (H \ A)).card ≤ 1 := by omega
    obtain ⟨x, hxH, hxA⟩ : ∃ x ∈ H, x ∉ A := by
      by_contra! hn
      exact hproper (Finset.Subset.antisymm hsub hn)
    obtain ⟨K, hK, hxK⟩ := component_cover (H \ A) x (Finset.mem_sdiff.mpr ⟨hxH, hxA⟩)
    have he : K = H \ A := by
      apply Finset.Subset.antisymm (Finset.mem_filter.mp hK).2.1
      intro y hy
      obtain ⟨L, hL, hyL⟩ := component_cover (H \ A) y hy
      exact (Finset.card_le_one.mp hle L hL K hK) ▸ hyL
    let B := boundary G K ∩ A
    apply hj
    refine ⟨B, H \ B, hnonempty K hK, ⟨x, ?_⟩, (by exact Finset.disjoint_left.mpr (fun y hy hz => (Finset.mem_sdiff.mp hz).2 hy)),
      ?_, ?_⟩
    · exact Finset.mem_sdiff.mpr ⟨hxH, fun h => hxA (Finset.mem_inter.mp h).2⟩
    · exact Finset.union_sdiff_of_subset (Finset.inter_subset_right.trans hsub)
    · intro a haB b hb
      by_cases hbA : b ∈ A
      · exact hcollar K hK a haB b (Finset.mem_sdiff.mpr ⟨hbA, (Finset.mem_sdiff.mp hb).2⟩)
      · exact (hcomplete K hK b (he ▸ Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp hb).1, hbA⟩) a haB).symm

-- Two nonadjacent marks cannot have different neighbors outside the mask.
theorem value_two_marks_same_neighbors {H U : Finset V}
    (hv : forestNumber G H U = 2) {a b c : V}
    (ha : a ∈ U) (hb : b ∈ U) (haH : a ∈ H) (hbH : b ∈ H)
    (hcH : c ∈ H) (hcU : c ∉ U) (hab : a ≠ b) (hn : ¬ G.Adj a b)
    (hac : G.Adj a c) : G.Adj b c := by
  by_contra hbc
  have hf : RootedForest G U {a, c} :=
    tree_rooted_forest (edge_tree hac) (by simp [ha, hcU])
  have hi : ∀ x ∈ ({a, c} : Finset V), ¬ G.Adj b x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact fun h => hn h.symm
    · exact (Finset.mem_singleton.mp hx) ▸ hbc
  have hf' := rooted_insert_isolated hf hb (acyclic_insert_isolated hf.1 hi) hi
  have hle := forest_le_number H U {b, a, c}
    (by simp [Finset.insert_subset_iff, haH, hbH, hcH]) hf'
  have hbc' : b ≠ c := fun he => hcU (he ▸ hb)
  simp [hab.symm, hbc', hac.ne, hv] at hle

-- Along an induced four-vertex path, membership of one endpoint forces the other.
theorem value_two_path_four_endpoint {H U : Finset V} (hUH : U ⊆ H)
    (hv : forestNumber G H U = 2) {a b c d : V}
    (ha : a ∈ U) (hbH : b ∈ H) (hcH : c ∈ H) (hdH : d ∈ H)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbd : ¬ G.Adj b d)
    (hne : a ≠ c) : d ∈ U := by
  by_contra hd
  by_cases hc : c ∈ U
  · exact had (value_two_marks_same_neighbors hv hc ha hcH (hUH ha) hdH hd
      hne.symm (fun h => hac h.symm) hcd)
  · by_cases hb : b ∈ U
    · exact hbd (value_two_outside_step hv hb hbH hcH hdH hc hd hbc hcd)
    · exact hac (value_two_outside_step hv ha (hUH ha) hbH hcH hb hc hab hbc)

-- A proper second value-two mask cannot meet any leaf component of the first.
theorem value_two_mask_subset {H A U : Finset V} (hc : ConnectedOn G H)
    (hA : A.Nonempty) (hAH : A ⊆ H) (hvA : forestNumber G H A = 2)
    (hUH : U ⊆ H) (hvU : forestNumber G H U = 2) (hproper : U ≠ H)
    (htwo : 2 ≤ (components G (H \ A)).card) : U ⊆ A := by
  obtain ⟨_, hleaf, hcollar, hdis, _⟩ := value_two_structure H A hc hA hAH hvA
  have hs : ∀ K ∈ components G (H \ A), K ⊆ H :=
    fun K hK => (Finset.mem_filter.mp hK).2.1.trans Finset.sdiff_subset
  have hnotA : ∀ K ∈ components G (H \ A), ∀ k ∈ K, k ∉ A :=
    fun K hK k hk => (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hK).2.1 hk)).2
  have wrong : ∀ K ∈ components G (H \ A), ∀ L ∈ components G (H \ A),
      K ≠ L → ∀ k ∈ K, ∀ a ∈ boundary G L ∩ A, ¬ G.Adj k a := by
    intro K hK L hL hne k hk a ha hka
    have haBK : a ∈ boundary G K ∩ A := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun haK => hnotA K hK a haK (Finset.mem_inter.mp ha).2,
        k, hk, hka.symm⟩, (Finset.mem_inter.mp ha).2⟩
    exact Finset.disjoint_left.mp (hdis K hK L hL hne) haBK ha
  have other : ∀ K ∈ components G (H \ A),
      ∃ L ∈ components G (H \ A), K ≠ L := by
    intro K hK
    by_contra! hn
    have hh : (components G (H \ A)).card ≤ 1 := Finset.card_le_one.mpr
      (fun L hL M hM => (hn L hL).symm.trans (hn M hM))
    omega
  have force : ∀ K ∈ components G (H \ A), ∀ L ∈ components G (H \ A),
      K ≠ L → ∀ k ∈ K, k ∈ U → L ⊆ U := by
    intro K hK L hL hne k hk hkU l hl
    obtain ⟨a, ha⟩ := (hcollar K hK).1
    obtain ⟨b, hb⟩ := (hcollar L hL).1
    have hbBK : b ∉ boundary G K ∩ A := fun h =>
      Finset.disjoint_left.mp (hdis K hK L hL hne) h hb
    have hab := (hcollar K hK).2 a ha b
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hb).2, hbBK⟩)
    exact value_two_path_four_endpoint hUH hvU hkU (hAH (Finset.mem_inter.mp ha).2)
      (hAH (Finset.mem_inter.mp hb).2) (hs L hL hl)
      ((hleaf K hK).2.1 k hk a ha) hab ((hleaf L hL).2.1 l hl b hb).symm
      (wrong K hK L hL hne k hk b hb) ((components_anticomplete hK hL hne).2 k hk l hl)
      (fun h => wrong L hL K hK hne.symm l hl a ha h.symm)
      (fun he => hnotA K hK k hk (he ▸ (Finset.mem_inter.mp hb).2))
  intro k hkU
  by_contra hkA
  obtain ⟨K, hK, hk⟩ := component_cover (H \ A) k (Finset.mem_sdiff.mpr ⟨hUH hkU, hkA⟩)
  obtain ⟨L, hL, hKL⟩ := other K hK
  obtain ⟨l, hl⟩ := component_nonempty hL
  have hLU : L ⊆ U := force K hK L hL hKL k hk hkU
  have hKU : K ⊆ U := force L hL K hK hKL.symm l hl (hLU hl)
  have hall : ∀ C ∈ components G (H \ A), C ⊆ U := by
    intro C hC
    by_cases he : K = C
    · exact he ▸ hKU
    · exact force K hK C hC he k hk hkU
  have collars : ∀ C ∈ components G (H \ A), boundary G C ∩ A ⊆ U := by
    intro C hC a ha
    obtain ⟨D, hD, hCD⟩ := other C hC
    obtain ⟨c, hcC⟩ := component_nonempty hC
    obtain ⟨d, hdD⟩ := component_nonempty hD
    by_contra haU
    have hanti := components_anticomplete hC hD hCD
    exact wrong D hD C hC hCD.symm d hdD a ha
      (value_two_marks_same_neighbors hvU (hall C hC hcC) (hall D hD hdD)
        (hs C hC hcC) (hs D hD hdD) (hAH (Finset.mem_inter.mp ha).2) haU
        (fun he => Finset.disjoint_left.mp hanti.1 hcC (he ▸ hdD))
        (hanti.2 c hcC d hdD) ((hleaf C hC).2.1 c hcC a ha))
  have hAU : A ⊆ U := by
    intro a haA
    by_contra haU
    have haBK : a ∉ boundary G K ∩ A := fun h => haU (collars K hK h)
    have haBL : a ∉ boundary G L ∩ A := fun h => haU (collars L hL h)
    obtain ⟨b, hb⟩ := (hcollar K hK).1
    have hba := (hcollar K hK).2 b hb a (Finset.mem_sdiff.mpr ⟨haA, haBK⟩)
    have hla : ¬ G.Adj l a := by
      intro h
      exact haBL (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun haL => hnotA L hL a haL haA, l, hl, h.symm⟩, haA⟩)
    exact hla (value_two_marks_same_neighbors hvU (collars K hK hb) (hLU hl)
      (hAH (Finset.mem_inter.mp hb).2) (hs L hL hl) (hAH haA) haU
      (fun he => hnotA L hL l hl (he ▸ (Finset.mem_inter.mp hb).2))
      (fun h => wrong L hL K hK hKL.symm l hl b hb h.symm) hba)
  apply hproper
  apply Finset.Subset.antisymm hUH
  intro x hx
  by_cases hxA : x ∈ A
  · exact hAU hxA
  · obtain ⟨C, hC, hxC⟩ := component_cover (H \ A) x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
    exact hall C hC hxC

theorem maximum_tree_on {H : Finset V} (hn : H.Nonempty) :
    ∃ T ⊆ H, TreeOn G T ∧ T.card = treeNumber G H := by
  obtain ⟨x, hx⟩ := hn
  let J := G.induce (H : Set V)
  obtain ⟨S, _, hS, hmax⟩ := SimpleGraph.exists_maximum_induced_tree_containing J ∅
    ⟨{⟨x, hx⟩}, Finset.empty_subset _, singleton_tree _⟩
  have he : largestInducedTreeSize J = S.card := by
    apply Nat.le_antisymm
    · apply csSup_le'
      rintro n ⟨T, rfl, ht⟩
      exact hmax T (Finset.empty_subset _) ht
    · exact card_le_largestInducedTreeSize hS
  let f := SimpleGraph.Embedding.induce (G := G) (H : Set V)
  refine ⟨S.image f, ?_, tree_image f hS, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact z.property
  · rw [Finset.card_image_of_injective _ f.injective]
    exact he.symm

theorem half_tree_in_ambient {H U T : Finset V} (hTH : T ⊆ H)
    (ht : TreeOn G T) (hu : (T ∩ U).Nonempty) :
    (T.card + 1) / 2 ≤ forestNumber G H U := by
  apply (half_attachment T U ht hu).trans
  apply Finset.sup_le
  intro E hE
  obtain ⟨he, hf⟩ := Finset.mem_filter.mp hE
  exact forest_le_number H U E ((Finset.mem_powerset.mp he).trans hTH) hf

theorem forest_restrict_ambient {H T U : Finset V} (hTH : T ⊆ H) :
    forestNumber G T (T ∩ U) ≤ forestNumber G H U := by
  apply Finset.sup_le
  intro E hE
  obtain ⟨he, hf⟩ := Finset.mem_filter.mp hE
  have hET := Finset.mem_powerset.mp he
  exact forest_le_number H U E (hET.trans hTH) ((rooted_mask_restrict T U E hET).mp hf)

theorem tree_leaf_mask_two {T U : Finset V} (ht : TreeOn G T)
    (hUT : U ⊆ T) (hcard : U.card = 2) {v a : V} (hv : v ∈ U) (ha : a ∈ T)
    (hva : G.Adj v a) (huniq : ∀ x ∈ T, G.Adj v x → x = a) :
    T.card - 1 ≤ forestNumber G T U := by
  have htree := tree_erase_leaf ht (hUT hv) ha hva huniq
  have hroot : (T.erase v ∩ U).card = 1 := by
    have he : T.erase v ∩ U = U.erase v := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hUT h.2⟩, h.2⟩⟩
    rw [he, Finset.card_erase_of_mem hv, hcard]
  have hh := forest_le_number T U (T.erase v) (Finset.erase_subset _ _)
    (tree_rooted_forest htree hroot)
  simpa [Finset.card_erase_of_mem (hUT hv)] using hh

-- The two masks of size two leave at most one vertex outside their union;
-- hence one of the two leaves belongs to a mask.
theorem tree_two_two_boost {T U W : Finset V} (ht : TreeOn G T)
    (hUT : U ⊆ T) (hWT : W ⊆ T) (hd : Disjoint U W)
    (hU : U.card = 2) (hW : W.card = 2) (hT : T.card ≤ 5) :
    2 * ((T.card + 1) / 2) + 1 ≤ forestNumber G T U + forestNumber G T W := by
  have hsum := Finset.card_union_of_disjoint hd
  have hunion : U ∪ W ⊆ T := Finset.union_subset hUT hWT
  have hfour := Finset.card_le_card hunion
  have hu : U.Nonempty := Finset.card_pos.mp (by omega)
  have hw : W.Nonempty := Finset.card_pos.mp (by omega)
  have hloU := half_attachment T U ht (by simpa [Finset.inter_eq_right.mpr hUT] using hu)
  have hloW := half_attachment T W ht (by simpa [Finset.inter_eq_right.mpr hWT] using hw)
  obtain ⟨r, hr⟩ := hu
  obtain ⟨v, hv, _, a, ha, hva, hvuniq⟩ := tree_leaf_ne ht (by omega) r
  obtain ⟨w, hwT, hwv, b, hb, hwb, hwuniq⟩ := tree_leaf_ne ht (by omega) v
  have hmiss : (T \ (U ∪ W)).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hunion]
    omega
  have hone : v ∈ U ∪ W ∨ w ∈ U ∪ W := by
    by_contra! hn
    exact hwv (Finset.card_le_one.mp hmiss w (Finset.mem_sdiff.mpr ⟨hwT, hn.2⟩)
      v (Finset.mem_sdiff.mpr ⟨hv, hn.1⟩))
  rcases hone with hvM | hwM
  · rcases Finset.mem_union.mp hvM with hvU | hvW
    · have hh := tree_leaf_mask_two ht hUT hU hvU ha hva hvuniq
      omega
    · have hh := tree_leaf_mask_two ht hWT hW hvW ha hva hvuniq
      omega
  · rcases Finset.mem_union.mp hwM with hwU | hwW
    · have hh := tree_leaf_mask_two ht hUT hU hwU hb hwb hwuniq
      omega
    · have hh := tree_leaf_mask_two ht hWT hW hwW hb hwb hwuniq
      omega

-- All small-tree cases except the five-vertex partition into masks of sizes two and three.
theorem small_tree_boost_reduction {T U W : Finset V} (ht : TreeOn G T)
    (hUT : U ⊆ T) (hWT : W ⊆ T) (hu : U.Nonempty) (hw : W.Nonempty)
    (hd : Disjoint U W) (hT : T.card ≤ 5)
    (h23 : ∀ A B : Finset V, A ⊆ T → B ⊆ T → Disjoint A B →
      T.card = 5 → A.card = 2 → B.card = 3 →
      7 ≤ forestNumber G T A + forestNumber G T B) :
    2 * ((T.card + 1) / 2) + 1 ≤ forestNumber G T U + forestNumber G T W := by
  have hsum := Finset.card_union_of_disjoint hd
  have hbound := Finset.card_le_card (Finset.union_subset hUT hWT)
  have hupos := Finset.card_pos.mpr hu
  have hwpos := Finset.card_pos.mpr hw
  have hloU := half_attachment T U ht (by simpa [Finset.inter_eq_right.mpr hUT] using hu)
  have hloW := half_attachment T W ht (by simpa [Finset.inter_eq_right.mpr hWT] using hw)
  by_cases hU1 : U.card = 1
  · have hf : RootedForest G U T := tree_rooted_forest ht
      (by simpa [Finset.inter_eq_right.mpr hUT] using hU1)
    have hh := forest_le_number T U T (Finset.Subset.refl _) hf
    omega
  by_cases hW1 : W.card = 1
  · have hf : RootedForest G W T := tree_rooted_forest ht
      (by simpa [Finset.inter_eq_right.mpr hWT] using hW1)
    have hh := forest_le_number T W T (Finset.Subset.refl _) hf
    omega
  have hcases : (U.card = 2 ∧ W.card = 2) ∨
      (T.card = 5 ∧ U.card = 2 ∧ W.card = 3) ∨
      (T.card = 5 ∧ W.card = 2 ∧ U.card = 3) := by omega
  rcases hcases with ⟨hU, hW⟩ | ⟨hT5, hU, hW⟩ | ⟨hT5, hW, hU⟩
  · exact tree_two_two_boost ht hUT hWT hd hU hW hT
  · have hh := h23 U W hUT hWT hd hT5 hU hW
    omega
  · have hh := h23 W U hWT hUT hd.symm hT5 hW hU
    omega

-- Enumerate a five-vertex tree by successively removing three leaves.
private theorem five_tree_leaf_order {T : Finset V} (ht : TreeOn G T)
    (hT : T.card = 5) :
    ∃ v w x y z a b c : V,
      T = {v, w, x, y, z} ∧
      v ∉ ({w, x, y, z} : Finset V) ∧ w ∉ ({x, y, z} : Finset V) ∧
      x ∉ ({y, z} : Finset V) ∧ y ≠ z ∧
      a ∈ ({w, x, y, z} : Finset V) ∧
      b ∈ ({x, y, z} : Finset V) ∧ c ∈ ({y, z} : Finset V) ∧
      G.Adj v a ∧ G.Adj w b ∧ G.Adj x c ∧ G.Adj y z ∧
      (∀ q ∈ ({w, x, y, z} : Finset V), G.Adj v q → q = a) ∧
      (∀ q ∈ ({x, y, z} : Finset V), G.Adj w q → q = b) ∧
      (∀ q ∈ ({y, z} : Finset V), G.Adj x q → q = c) := by
  obtain ⟨r, hr⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv, _, a, ha, hva, hva'⟩ := tree_leaf_ne ht (by omega) r
  have ht4 := tree_erase_leaf ht hv ha hva hva'
  have h4 : (T.erase v).card = 4 := by simp [Finset.card_erase_of_mem hv, hT]
  obtain ⟨w, hw, _, b, hb, hwb, hwb'⟩ := tree_leaf_ne ht4 (by omega) v
  have ht3 := tree_erase_leaf ht4 hw hb hwb hwb'
  have h3 : ((T.erase v).erase w).card = 3 := by simp [Finset.card_erase_of_mem hw, h4]
  obtain ⟨x, hx, _, c, hc, hxc, hxc'⟩ := tree_leaf_ne ht3 (by omega) w
  have ht2 := tree_erase_leaf ht3 hx hc hxc hxc'
  have h2 : (((T.erase v).erase w).erase x).card = 2 := by
    simp [Finset.card_erase_of_mem hx, h3]
  obtain ⟨y, z, hyz, he⟩ := Finset.card_eq_two.mp h2
  have h3eq : (T.erase v).erase w = {x, y, z} := by
    rw [← he, Finset.insert_erase hx]
  have h4eq : T.erase v = {w, x, y, z} := by
    rw [← h3eq, Finset.insert_erase hw]
  have h5eq : T = {v, w, x, y, z} := by
    rw [← h4eq, Finset.insert_erase hv]
  have hvn : v ∉ ({w, x, y, z} : Finset V) := by rw [← h4eq]; simp
  have hwn : w ∉ ({x, y, z} : Finset V) := by rw [← h3eq]; simp
  have hxn : x ∉ ({y, z} : Finset V) := by rw [← he]; simp
  have haz : a ∈ ({w, x, y, z} : Finset V) := by
    rw [← h4eq]; exact Finset.mem_erase.mpr ⟨hva.ne.symm, ha⟩
  have hbz : b ∈ ({x, y, z} : Finset V) := by
    rw [← h3eq]; exact Finset.mem_erase.mpr ⟨hwb.ne.symm, hb⟩
  have hcz : c ∈ ({y, z} : Finset V) := by
    rw [← he]; exact Finset.mem_erase.mpr ⟨hxc.ne.symm, hc⟩
  have hyzadj : G.Adj y z := by
    obtain ⟨i, hi, j, hj, hjn, hij⟩ := crossing_edge ht2.connected
      (U := {y}) (by simp) (by rw [he]; simp) (by
        intro hh
        have hz : z ∈ ({y} : Finset V) := hh ▸ (by rw [he]; simp)
        exact hyz (Finset.mem_singleton.mp hz).symm)
    have hi' : i = y := Finset.mem_singleton.mp hi
    have hj' : j = z := by
      rw [he] at hj
      rcases Finset.mem_insert.mp hj with hj | hj
      · exact (hjn (by simp [hj])).elim
      · exact Finset.mem_singleton.mp hj
    simpa [hi', hj'] using hij
  refine ⟨v, w, x, y, z, a, b, c, h5eq, hvn, hwn, hxn, hyz,
    haz, hbz, hcz, hva, hwb, hxc, hyzadj, ?_, ?_, ?_⟩
  · intro q hq; exact hva' q (by rw [h5eq]; exact Finset.mem_insert_of_mem hq)
  · intro q hq; exact hwb' q (by rw [h4eq]; exact Finset.mem_insert_of_mem hq)
  · intro q hq; exact hxc' q (by rw [h3eq]; exact Finset.mem_insert_of_mem hq)

-- A finite insertion certificate: insert a new isolated root, or an
-- unmarked vertex with exactly one retained neighbour.
private def ForestStep (U E : Finset V) (v : V) : Prop :=
  (v ∈ U ∧ ∀ x ∈ E, ¬ G.Adj v x) ∨
  (v ∉ U ∧ ∃ a ∈ E, G.Adj v a ∧ ∀ x ∈ E, G.Adj v x → x = a)

private theorem forest_step {U E : Finset V} {v : V}
    (hf : RootedForest G U E) (hs : ForestStep (G := G) U E v)
    (ha : (G.induce ((insert v E : Finset V) : Set V)).IsAcyclic) :
    RootedForest G U (insert v E) := by
  rcases hs with ⟨hv, hi⟩ | ⟨hv, a, haE, hva, hu⟩
  · exact rooted_insert_isolated hf hv ha hi
  · exact rooted_insert_unmarked_leaf hf hv haE hva hu ha

private theorem four_vertex_forest {T U : Finset V} {a b c d : V}
    (ht : TreeOn G T) (hs : ({a, b, c, d} : Finset V) ⊆ T)
    (hd : d ∈ U) (hc : ForestStep (G := G) U {d} c)
    (hb : ForestStep (G := G) U {c, d} b)
    (ha : ForestStep (G := G) U {b, c, d} a) :
    RootedForest G U {a, b, c, d} := by
  apply forest_step (v := a) _ ha (acyclic_subset hs ht.isAcyclic)
  apply forest_step (v := b) _ hb
    (acyclic_subset ((Finset.subset_insert _ _).trans hs) ht.isAcyclic)
  apply forest_step (singleton_rooted_forest hd) hc
    (acyclic_subset ((Finset.subset_insert _ _).trans
      ((Finset.subset_insert _ _).trans hs)) ht.isAcyclic)

-- Finite leaf-order check for the remaining 2 + 3 partition. Each branch
-- exhibits a four-vertex rooted forest by isolated-root and leaf insertions.
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
private theorem five_tree_two_three {T A B : Finset V} (ht : TreeOn G T)
    (hT : T.card = 5) (hAT : A ⊆ T) (hBT : B ⊆ T)
    (hd : Disjoint A B) (hA : A.card = 2) (hB : B.card = 3)
    (hn : ¬ ∃ v ∈ A, ∃ a ∈ T, G.Adj v a ∧
      ∀ x ∈ T, G.Adj v x → x = a) :
    7 ≤ forestNumber G T A + forestNumber G T B := by
  have hloA := half_attachment T A ht (by
    rw [Finset.inter_eq_right.mpr hAT]; exact Finset.card_pos.mp (by omega))
  have hloB := half_attachment T B ht (by
    rw [Finset.inter_eq_right.mpr hBT]; exact Finset.card_pos.mp (by omega))
  have hcover : A ∪ B = T := Finset.eq_of_subset_of_card_le
    (Finset.union_subset hAT hBT) (by rw [Finset.card_union_of_disjoint hd]; omega)
  have hBeq : B = T \ A := by
    ext q
    simp only [Finset.mem_sdiff]
    constructor
    · intro hq; exact ⟨hBT hq, fun ha => Finset.disjoint_left.mp hd ha hq⟩
    · rintro ⟨hq, hqa⟩
      rw [← hcover] at hq
      exact (Finset.mem_union.mp hq).resolve_left hqa
  obtain ⟨v, w, x, y, z, a, b, c, rfl, hv, hw, hx, hyz,
    ha, hb, hc, hva, hwb, hxc, hyza, hvu, hwu, hxu⟩ := five_tree_leaf_order ht hT
  have hvA : v ∉ A := by
    intro hvA
    apply hn ⟨v, hvA, a, Finset.mem_insert_of_mem ha, hva, ?_⟩
    intro q hq hadj
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact (G.irrefl hadj).elim
    · exact hvu q hq hadj
  have hAsub : A ⊆ {w, x, y, z} := by
    intro q hq
    exact (Finset.mem_insert.mp (hAT hq)).resolve_left (fun he => hvA (he ▸ hq))
  have hAcases : A = {w, x} ∨ A = {w, y} ∨ A = {w, z} ∨
      A = {x, y} ∨ A = {x, z} ∨ A = {y, z} := by
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hA
    have hi := hAsub (by simp : i ∈ ({i, j} : Finset V))
    have hj := hAsub (by simp : j ∈ ({i, j} : Finset V))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl <;>
      first | exact (hij rfl).elim | simp [Finset.pair_comm]
  have hvw : G.Adj v w ↔ w = a := ⟨hvu w (by simp), fun h => h ▸ hva⟩
  have hvx : G.Adj v x ↔ x = a := ⟨hvu x (by simp), fun h => h ▸ hva⟩
  have hvy : G.Adj v y ↔ y = a := ⟨hvu y (by simp), fun h => h ▸ hva⟩
  have hvz : G.Adj v z ↔ z = a := ⟨hvu z (by simp), fun h => h ▸ hva⟩
  have hwx : G.Adj w x ↔ x = b := ⟨hwu x (by simp), fun h => h ▸ hwb⟩
  have hwy : G.Adj w y ↔ y = b := ⟨hwu y (by simp), fun h => h ▸ hwb⟩
  have hwz : G.Adj w z ↔ z = b := ⟨hwu z (by simp), fun h => h ▸ hwb⟩
  have hxy : G.Adj x y ↔ y = c := ⟨hxu y (by simp), fun h => h ▸ hxc⟩
  have hxz : G.Adj x z ↔ z = c := ⟨hxu z (by simp), fun h => h ▸ hxc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv hw hx ha hb hc
  clear hn hAT hBT hcover hvA hAsub hA hB hva hwb hxc hvu hwu hxu
  rcases ha with ha | ha | ha | ha <;> subst a <;>
    rcases hb with hb | hb | hb <;> subst b <;>
    rcases hc with hc | hc <;> subst c
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, y, z} {x, w, v, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, y, z} {x, w, v, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({x, w, v, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, w, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, w, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, w, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, w, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, x, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, x, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {y, z} {v, w, x, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {y, z} {v, w, x, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, y, z} {x, w, v, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, y, z} {x, w, v, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({x, w, v, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, w, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, w, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, w, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, w, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {y, z} {v, w, x, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {y, z} {v, w, x, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, z, y, w} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, z, y, w} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, z, y, w} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, x, z} {w, v, x, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, x, z} {w, v, x, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({w, v, x, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, w} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, w} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, w} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {y, z} {v, w, x, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {y, z} {v, w, x, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, z, y, w} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, z, y, w} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, z, y, w} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, x, z} {x, y, w, v} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, x, z} {x, y, w, v} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({x, y, w, v} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, w, x, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, w, x, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, x} {v, y, z, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, x} {v, y, z, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, y, z, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, y, z, w} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, y, z, w} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, y, z, w} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, w, x, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, w, x, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, x, y} {x, z, w, v} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, x, y} {x, z, w, v} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({x, z, w, v} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, x} {v, z, y, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, x} {v, z, y, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, z, y, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, y, z, w} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, y, z, w} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, y, z, w} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, w} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, w} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, w} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, x, y} {w, v, x, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, x, y} {w, v, x, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({w, v, x, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {y, z} {v, w, x, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {y, z} {v, w, x, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, z, y, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, z, y, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, z, y, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, z} {v, w, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, z} {v, w, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, x, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, x, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {y, z} {v, w, x, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {y, z} {v, w, x, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, y, z, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, y, z, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, y, z, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, y} {v, w, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, y} {v, w, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {y, z} {v, w, x, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {y, z} {v, w, x, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, z, y, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, z, y, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, z, y, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, z} {w, x, v, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, z} {w, x, v, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({w, x, v, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, y, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, y, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {y, z} {v, w, x, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {y, z} {v, w, x, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, y, z, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, y, z, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, y, z, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, x, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, x, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, y} {w, z, x, v} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, y} {w, z, x, v} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({w, z, x, v} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, x} {v, z, y, w} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, x} {v, z, y, w} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, z, y, w} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, z, y, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, z, y, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, z, y, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, z} {w, y, x, v} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, z} {w, y, x, v} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({w, y, x, v} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, x, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, x, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, x} {v, y, z, w} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, x} {v, y, z, w} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, y, z, w} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, y, z, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, y, z, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, y, z, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, y} {w, x, v, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, y} {w, x, v, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({w, x, v, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {y, z} {v, w, x, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {y, z} {v, w, x, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, z, y, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, z, y, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, z, y, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, z} {v, x, w, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, z} {v, x, w, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, w, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, y, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, y, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {y, z} {v, w, x, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {y, z} {v, w, x, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, y, z, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, y, z, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, y, z, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, x, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, x, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, y} {v, z, x, w} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, y} {v, z, x, w} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, z, x, w} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, x} {w, z, y, v} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, x} {w, z, y, v} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({w, z, y, v} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, z, y, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, z, y, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, z, y, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {y, z} {v, w, x, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {y, z} {v, w, x, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, y, z, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, y, z, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, y, z, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, x} {v, w, z, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, x} {v, w, z, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, z, y, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, z, y, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, z, y, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, x} {v, x, z, w} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, x} {v, x, z, w} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, w} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, y, z, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, y, z, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, y, z, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, x} {w, x, y, v} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, x} {w, x, y, v} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({w, x, y, v} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, z, y, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, z, y, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, z, y, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, z} {v, y, x, w} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, z} {v, y, x, w} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, y, x, w} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, x, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, x, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, x} {w, y, z, v} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, x} {w, y, z, v} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({w, y, z, v} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, y, z, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, y, z, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, y, z, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, y} {v, x, w, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, y} {v, x, w, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, w, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {y, z} {v, w, x, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {y, z} {v, w, x, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, z, y, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, z, y, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, z, y, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, x} {w, x, z, v} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, x} {w, x, z, v} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({w, x, z, v} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, y, z, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, y, z, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, y, z, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, x} {v, x, y, w} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, x} {v, x, y, w} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, w} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, z, y, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, z, y, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, z, y, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {v, w, x} {v, w, y, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {v, w, x} {v, w, y, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
  · rcases hAcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hBexplicit : B = {v, y, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, x} {v, y, z, x} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, x} {v, y, z, x} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, y, z, x} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, y} {v, x, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, y} {v, x, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, x, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {w, z} {v, x, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {w, z} {v, x, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, x, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, z} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, y} {v, w, z, y} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, y} {v, w, z, y} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, z, y} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, y} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {x, z} {v, w, y, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {x, z} {v, w, y, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, y, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega
    · have hBexplicit : B = {v, w, x} := by
        rw [hBeq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind only
      clear hBeq
      subst B
      simp only [eq_self_iff_true, iff_true, iff_false] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
      have hdif : v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hw.1, hw.2.1, hw.2.2, hx.1, hx.2⟩
      have hf : RootedForest G {y, z} {v, w, x, z} := by
        apply four_vertex_forest ht (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) <;>
          simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      have hh := forest_le_number {v, w, x, y, z} {y, z} {v, w, x, z} (by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]) hf
      have hcard : ({v, w, x, z} : Finset V).card = 4 := by simp_all [SimpleGraph.adj_comm, ne_comm, Finset.insert_subset_iff]
      omega

-- lem:f-mask(a), sec1_foundations.tex:675–680.
theorem disjoint_mask_boost (H U W : Finset V) (hc : ConnectedOn G H)
    (hn : 2 ≤ H.card) (ht : treeNumber G H ≤ 5)
    (hu : U.Nonempty) (hw : W.Nonempty) (huH : U ⊆ H) (hwH : W ⊆ H)
    (hd : Disjoint U W) :
    2 * weight G H + 1 ≤ forestNumber G H U + forestNumber G H W ∧
    (Clique G H → 4 ≤ forestNumber G H U + forestNumber G H W) := by
  refine ⟨?_, fun hk => disjoint_clique_masks_four hk hu hw huH hwH hd⟩
  obtain ⟨T, hTH, htree, hsize⟩ := maximum_tree_on (hu.mono huH)
  have hwgt : weight G H = (T.card + 1) / 2 := by rw [weight, hsize]
  have hT : T.card ≤ 5 := by omega
  by_cases huT : (T ∩ U).Nonempty
  · by_cases hwT : (T ∩ W).Nonempty
    · have hdis : Disjoint (T ∩ U) (T ∩ W) :=
        hd.mono Finset.inter_subset_right Finset.inter_subset_right
      have hh := small_tree_boost_reduction htree Finset.inter_subset_left
        Finset.inter_subset_left huT hwT hdis hT ?_
      · have hU := forest_restrict_ambient (G := G) (U := U) hTH
        have hW := forest_restrict_ambient (G := G) (U := W) hTH
        omega
      · intro A B hAT hBT hAB hT5 hA2 hB3
        -- Remaining finite-tree case from the paper: A is the smaller mask.
        -- A marked leaf already gives four vertices; only two internal A vertices remain.
        by_cases hleaf : ∃ v ∈ A, ∃ a ∈ T, G.Adj v a ∧
            ∀ x ∈ T, G.Adj v x → x = a
        · obtain ⟨v, hv, a, ha, hva, huniq⟩ := hleaf
          have hh := tree_leaf_mask_two htree hAT hA2 hv ha hva huniq
          have hbne : B.Nonempty := Finset.card_pos.mp (by omega)
          have hlo := half_attachment T B htree
            (by simpa [Finset.inter_eq_right.mpr hBT] using hbne)
          omega
        · exact five_tree_two_three htree hT5 hAT hBT hAB hA2 hB3 hleaf
    · have hdWT : Disjoint W T := Finset.disjoint_left.mpr (by
        intro x hxW hxT
        exact hwT ⟨x, Finset.mem_inter.mpr ⟨hxT, hxW⟩⟩)
      have hh := forest_from_disjoint_tree hc hw hwH hTH htree hdWT
      have hlo := component_attachment H U hc hu huH
      omega
  · have hdUT : Disjoint U T := Finset.disjoint_left.mpr (by
      intro x hxU hxT
      exact huT ⟨x, Finset.mem_inter.mpr ⟨hxT, hxU⟩⟩)
    have hh := forest_from_disjoint_tree hc hu huH hTH htree hdUT
    have hlo := component_attachment H W hc hw hwH
    omega

-- lem:f-mask(b), sec1_foundations.tex:681–686. No tree-number bound here.
theorem unique_value_two_mask (H : Finset V) (hc : ConnectedOn G H)
    (hj : ¬ IsJoin G H) (hi : 3 ≤ independenceNumber G H) :
    (∀ U ⊆ H, U.Nonempty → 2 ≤ forestNumber G H U) ∧
    (∀ U ⊆ H, ∀ W ⊆ H, U.Nonempty → W.Nonempty →
      forestNumber G H U = 2 → forestNumber G H W = 2 → U = W) ∧
    (∀ U ⊆ H, U.Nonempty → forestNumber G H U = 2 →
      U ≠ H ∧ 2 ≤ (components G (H \ U)).card) := by
  have hn : ¬ Clique G H := fun h => by
    have hh := clique_independence_le_one h
    omega
  have proper : ∀ U, forestNumber G H U = 2 → U ≠ H :=
    fun U hv => value_two_mask_proper hi hv
  have many : ∀ U ⊆ H, U.Nonempty → forestNumber G H U = 2 →
      2 ≤ (components G (H \ U)).card := by
    intro U hUH hu hv
    exact (value_two_structure H U hc hu hUH hv).2.2.2.2 (proper U hv) hj
  refine ⟨fun U hUH hu => forest_two_le_of_nonclique hc hn hu hUH, ?_, ?_⟩
  · intro U hUH W hWH hu hw hvU hvW
    exact Finset.Subset.antisymm
      (value_two_mask_subset hc hw hWH hvW hUH hvU (proper U hvU) (many W hWH hw hvW))
      (value_two_mask_subset hc hu hUH hvU hWH hvW (proper W hvW) (many U hUH hu hvU))
  · intro U hUH hu hv
    exact ⟨proper U hv, many U hUH hu hv⟩

theorem rooted_insert_isolated_bound {H U E : Finset V} {v : V}
    (hEH : E ⊆ H) (hf : RootedForest G U E) (hvH : v ∈ H) (hvU : v ∈ U)
    (hvE : v ∉ E) (hn : ∀ x ∈ E, ¬ G.Adj v x) :
    E.card + 1 ≤ forestNumber G H U := by
  have h := forest_le_number H U (insert v E) (Finset.insert_subset hvH hEH)
    (rooted_insert_isolated hf hvU (acyclic_insert_isolated hf.1 hn) hn)
  simpa [Finset.card_insert_of_notMem hvE] using h

theorem path_four_tree {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d)
    (hbd : ¬ G.Adj b d) (hbd' : b ≠ d) (had' : a ≠ d) (hac' : a ≠ c) :
    TreeOn G {a, b, c, d} := by
  have ht : TreeOn G {b, c, d} := (edge_tree hcd).induce_insert_of_unique_adj
    (by simp [hbc.ne, hbd']) (by simp) hbc (by
      intro x hx hbx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rfl
      · exact (hbd ((Finset.mem_singleton.mp hx) ▸ hbx)).elim)
  exact ht.induce_insert_of_unique_adj (by simp [hab.ne, hac', had']) (by simp) hab (by
    intro x hx hax
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rfl
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hac hax).elim
      · exact (had ((Finset.mem_singleton.mp hx) ▸ hax)).elim)

theorem independent_le_two_clique_cover {H C D : Finset V}
    (hcover : H ⊆ C ∪ D) (hC : Clique G C) (hD : Clique G D) :
    independenceNumber G H ≤ 2 := by
  apply Finset.sup_le
  intro E hE
  obtain ⟨hEH, hi⟩ := Finset.mem_filter.mp hE
  have hs := (Finset.mem_powerset.mp hEH).trans hcover
  have hc : (E ∩ C).card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    by_contra hn
    exact hi a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
      (hC a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hn))
  have hd : (E ∩ D).card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    by_contra hn
    exact hi a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
      (hD a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hn))
  have hh : E ⊆ (E ∩ C) ∪ (E ∩ D) := by
    intro x hx
    rcases Finset.mem_union.mp (hs hx) with hxC | hxD
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxC⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxD⟩)
  have := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
  omega

theorem disjoint_value_two_four {H A W : Finset V} (hc : ConnectedOn G H)
    (hj : ¬ IsJoin G H) (hi : 3 ≤ independenceNumber G H)
    (ha : A.Nonempty) (hw : W.Nonempty) (hAH : A ⊆ H) (hWH : W ⊆ H)
    (hd : Disjoint A W) (hv : forestNumber G H A = 2) :
    4 ≤ forestNumber G H W := by
  by_contra hlt
  have hsmall : forestNumber G H W ≤ 3 := by omega
  obtain ⟨_, hleaf, hcollar, hdis, hmany⟩ := value_two_structure H A hc ha hAH hv
  have htwo := hmany (value_two_mask_proper hi hv) hj
  have hs : ∀ K ∈ components G (H \ A), K ⊆ H :=
    fun K hK => (Finset.mem_filter.mp hK).2.1.trans Finset.sdiff_subset
  have hnotA : ∀ K ∈ components G (H \ A), ∀ k ∈ K, k ∉ A :=
    fun K hK k hk => (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hK).2.1 hk)).2
  have hnotW : ∀ a ∈ A, a ∉ W := fun a ha hw => Finset.disjoint_left.mp hd ha hw
  have wrong : ∀ K ∈ components G (H \ A), ∀ L ∈ components G (H \ A),
      K ≠ L → ∀ k ∈ K, ∀ a ∈ boundary G L ∩ A, ¬ G.Adj k a := by
    intro K hK L hL hne k hk a ha hka
    have haBK : a ∈ boundary G K ∩ A := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun haK => hnotA K hK a haK (Finset.mem_inter.mp ha).2,
        k, hk, hka.symm⟩, (Finset.mem_inter.mp ha).2⟩
    exact Finset.disjoint_left.mp (hdis K hK L hL hne) haBK ha
  have force : ∀ K ∈ components G (H \ A), ∀ L ∈ components G (H \ A),
      K ≠ L → ∀ k ∈ K, k ∈ W → L ⊆ W := by
    intro K hK L hL hne k hk hkW l hl
    by_contra hlW
    obtain ⟨a, ha⟩ := (hcollar K hK).1
    obtain ⟨b, hb⟩ := (hcollar L hL).1
    have haA := (Finset.mem_inter.mp ha).2
    have hbA := (Finset.mem_inter.mp hb).2
    have hka := (hleaf K hK).2.1 k hk a ha
    have hbl := ((hleaf L hL).2.1 l hl b hb).symm
    have hab := (hcollar K hK).2 a ha b (Finset.mem_sdiff.mpr ⟨hbA,
      fun h => Finset.disjoint_left.mp (hdis K hK L hL hne) h hb⟩)
    have hkb := wrong K hK L hL hne k hk b hb
    have hal : ¬ G.Adj a l := fun h => wrong L hL K hK hne.symm l hl a ha h.symm
    have hanti := components_anticomplete hK hL hne
    have hkl : k ≠ l := fun he => Finset.disjoint_left.mp hanti.1 hk (he ▸ hl)
    have hkb' : k ≠ b := fun he => hnotA K hK k hk (he ▸ hbA)
    have hal' : a ≠ l := fun he => hnotA L hL l hl (he ▸ haA)
    have ht := path_four_tree hka hab hbl hkb (hanti.2 k hk l hl) hal hal' hkl hkb'
    have hf := tree_rooted_forest (U := W) ht (by simp [hkW, hnotW a haA, hnotW b hbA, hlW])
    have hh := forest_le_number H W {k, a, b, l}
      (by simp [Finset.insert_subset_iff, hs K hK hk, hs L hL hl, hAH haA, hAH hbA]) hf
    have hcard : ({k, a, b, l} : Finset V).card = 4 := by
      simp [hka.ne, hkb', hkl, hab.ne, hal', hbl.ne]
    omega
  obtain ⟨k, hkW⟩ := hw
  have hkA : k ∉ A := fun h => hnotW k h hkW
  obtain ⟨K, hK, hk⟩ := component_cover (H \ A) k (Finset.mem_sdiff.mpr ⟨hWH hkW, hkA⟩)
  obtain ⟨L, hL, hKL⟩ : ∃ L ∈ components G (H \ A), K ≠ L := by
    by_contra! hn
    have hh : (components G (H \ A)).card ≤ 1 := Finset.card_le_one.mpr
      (fun L hL M hM => (hn L hL).symm.trans (hn M hM))
    omega
  obtain ⟨l, hl⟩ := component_nonempty hL
  have hLU := force K hK L hL hKL k hk hkW
  have hKU := force L hL K hK hKL.symm l hl (hLU hl)
  have hall : ∀ C ∈ components G (H \ A), C ⊆ W := by
    intro C hC
    by_cases he : K = C
    · exact he ▸ hKU
    · exact force K hK C hC he k hk hkW
  have anti := components_anticomplete hK hL hKL
  have hkl : k ≠ l := fun he => Finset.disjoint_left.mp anti.1 hk (he ▸ hl)
  -- A three-vertex rooted tree at one leaf, plus a vertex of the other leaf,
  -- would already give four vertices.
  have no3 : ∀ C ∈ components G (H \ A), ∀ D ∈ components G (H \ A),
      C ≠ D → ∀ c ∈ C, ∀ d ∈ D, ∀ a ∈ A, ∀ b ∈ A,
      a ≠ b → TreeOn G {c, a, b} → ¬ G.Adj d a → ¬ G.Adj d b → False := by
    intro C hC D hD hCD c hcC d hdD a haA b hbA hab ht hda hdb
    have han := components_anticomplete hC hD hCD
    have hcd : c ≠ d := fun he => Finset.disjoint_left.mp han.1 hcC (he ▸ hdD)
    have hca : c ≠ a := fun he => hnotA C hC c hcC (he ▸ haA)
    have hcb : c ≠ b := fun he => hnotA C hC c hcC (he ▸ hbA)
    have hda' : d ≠ a := fun he => hnotA D hD d hdD (he ▸ haA)
    have hdb' : d ≠ b := fun he => hnotA D hD d hdD (he ▸ hbA)
    have hf := tree_rooted_forest (U := W) ht
      (by simp [hall C hC hcC, hnotW a haA, hnotW b hbA])
    have hh := rooted_insert_isolated_bound
      (H := H) (by simp [Finset.insert_subset_iff, hs C hC hcC, hAH haA, hAH hbA])
      hf (hs D hD hdD) (hall D hD hdD) (by simp [hcd.symm, hda', hdb']) (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with he | he | he
        · rw [he]; exact fun h => han.2 c hcC d hdD h.symm
        · rw [he]; exact hda
        · rw [he]; exact hdb)
    have hcard : ({c, a, b} : Finset V).card = 3 := by simp [hca, hcb, hab]
    omega
  have allC : ∀ C ∈ components G (H \ A), C = K ∨ C = L := by
    intro C hC
    by_contra! hn
    obtain ⟨c, hcC⟩ := component_nonempty hC
    obtain ⟨a, ha⟩ := (hcollar K hK).1
    have haA := (Finset.mem_inter.mp ha).2
    have hka := (hleaf K hK).2.1 k hk a ha
    have hf : RootedForest G W {k, a} := tree_rooted_forest (edge_tree hka)
      (by simp [hkW, hnotW a haA])
    have hil : ∀ x ∈ ({k, a} : Finset V), ¬ G.Adj l x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with he | hx
      · rw [he]; exact fun h => anti.2 k hk l hl h.symm
      · exact (Finset.mem_singleton.mp hx) ▸ wrong L hL K hK hKL.symm l hl a ha
    have hf' := rooted_insert_isolated hf (hall L hL hl) (acyclic_insert_isolated hf.1 hil) hil
    have hcK := components_anticomplete hC hK hn.1
    have hcL := components_anticomplete hC hL hn.2
    have hcl : c ≠ l := fun he => Finset.disjoint_left.mp hcL.1 hcC (he ▸ hl)
    have hck : c ≠ k := fun he => Finset.disjoint_left.mp hcK.1 hcC (he ▸ hk)
    have hca : c ≠ a := fun he => hnotA C hC c hcC (he ▸ haA)
    have hh := rooted_insert_isolated_bound (H := H)
      (by simp [Finset.insert_subset_iff, hs K hK hk, hs L hL hl, hAH haA]) hf'
      (hs C hC hcC) (hall C hC hcC) (by simp [hcl, hck, hca]) (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with he | he | he
        · rw [he]; exact hcL.2 c hcC l hl
        · rw [he]; exact hcK.2 c hcC k hk
        · rw [he]; exact wrong C hC K hK hn.1 c hcC a ha)
    have hla : l ≠ a := fun he => hnotA L hL l hl (he ▸ haA)
    have hcard : ({l, k, a} : Finset V).card = 3 := by simp [hkl.symm, hla, hka.ne]
    omega
  have coverA : A ⊆ (boundary G K ∩ A) ∪ (boundary G L ∩ A) := by
    intro a haA
    by_contra hn
    have haK : a ∉ boundary G K ∩ A := fun h => hn (Finset.mem_union_left _ h)
    have haL : a ∉ boundary G L ∩ A := fun h => hn (Finset.mem_union_right _ h)
    obtain ⟨b, hb⟩ := (hcollar K hK).1
    have hbA := (Finset.mem_inter.mp hb).2
    have hba := (hcollar K hK).2 b hb a (Finset.mem_sdiff.mpr ⟨haA, haK⟩)
    have hka : ¬ G.Adj k a := by
      intro h
      exact haK (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun hh => hnotA K hK a hh haA, k, hk, h.symm⟩, haA⟩)
    have hla : ¬ G.Adj l a := by
      intro h
      exact haL (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun hh => hnotA L hL a hh haA, l, hl, h.symm⟩, haA⟩)
    have hkb := (hleaf K hK).2.1 k hk b hb
    have hka' : k ≠ a := fun he => hnotA K hK k hk (he ▸ haA)
    have ht : TreeOn G {k, b, a} := (edge_tree hba).induce_insert_of_unique_adj
      (by simp [hkb.ne, hka']) (by simp) hkb (by
        intro x hx hkx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rfl
        · exact (hka ((Finset.mem_singleton.mp hx) ▸ hkx)).elim)
    exact no3 K hK L hL hKL k hk l hl b hbA a haA hba.ne ht
      (wrong L hL K hK hKL.symm l hl b hb) hla
  have cliqueB : ∀ C ∈ components G (H \ A), Clique G (boundary G C ∩ A) := by
    intro C hC a ha b hb hab
    have haA := (Finset.mem_inter.mp ha).2
    have hbA := (Finset.mem_inter.mp hb).2
    obtain ⟨D, hD, hCD⟩ : ∃ D ∈ components G (H \ A), C ≠ D := by
      rcases allC C hC with rfl | rfl
      · exact ⟨L, hL, hKL⟩
      · exact ⟨K, hK, hKL.symm⟩
    obtain ⟨c, hcC⟩ := component_nonempty hC
    obtain ⟨d, hdD⟩ := component_nonempty hD
    have hca := (hleaf C hC).2.1 c hcC a ha
    have hcb := (hleaf C hC).2.1 c hcC b hb
    by_contra hn
    have ht : TreeOn G {b, c, a} := (edge_tree hca).induce_insert_of_unique_adj
      (by simp [hcb.ne.symm, hab.symm]) (by simp) hcb.symm (by
        intro x hx hbx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rfl
        · exact (hn (((Finset.mem_singleton.mp hx) ▸ hbx).symm)).elim)
    have ht' : TreeOn G {c, a, b} := by
      simpa [Finset.insert_comm, Finset.pair_comm] using ht
    exact no3 C hC D hD hCD c hcC d hdD a haA b hbA hab ht'
      (wrong D hD C hC hCD.symm d hdD a ha) (wrong D hD C hC hCD.symm d hdD b hb)
  have cliqueUnion : ∀ C ∈ components G (H \ A), Clique G (C ∪ (boundary G C ∩ A)) := by
    intro C hC a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact (hleaf C hC).1 a ha b hb hab
    · exact (hleaf C hC).2.1 a ha b hb
    · exact ((hleaf C hC).2.1 b hb a ha).symm
    · exact cliqueB C hC a ha b hb hab
  have coverH : H ⊆ (K ∪ (boundary G K ∩ A)) ∪ (L ∪ (boundary G L ∩ A)) := by
    intro x hx
    by_cases hxA : x ∈ A
    · rcases Finset.mem_union.mp (coverA hxA) with hxK | hxL
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxK)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hxL)
    · obtain ⟨C, hC, hxC⟩ := component_cover (H \ A) x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
      rcases allC C hC with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxC)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hxC)
  have hh := independent_le_two_clique_cover coverH (cliqueUnion K hK) (cliqueUnion L hL)
  omega

-- lem:f-mask(c), sec1_foundations.tex:687–690; again no tree bound.
theorem disjoint_masks_sum_six (H U W : Finset V) (hc : ConnectedOn G H)
    (hj : ¬ IsJoin G H) (hi : 3 ≤ independenceNumber G H)
    (hu : U.Nonempty) (hw : W.Nonempty) (huH : U ⊆ H) (hwH : W ⊆ H)
    (hd : Disjoint U W) : 6 ≤ forestNumber G H U + forestNumber G H W := by
  have lower := (unique_value_two_mask H hc hj hi).1
  have hU := lower U huH hu
  have hW := lower W hwH hw
  by_cases hvU : forestNumber G H U = 2
  · have hh := disjoint_value_two_four hc hj hi hu hw huH hwH hd hvU
    omega
  · by_cases hvW : forestNumber G H W = 2
    · have hh := disjoint_value_two_four hc hj hi hw hu hwH huH hd.symm hvW
      omega
    · omega

-- Basic finite maximum API, needed by all the attachment constructions.
theorem forest_le_card (H U : Finset V) : forestNumber G H U ≤ H.card := by
  apply Finset.sup_le
  intro E hE
  exact Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)

theorem forest_mono_ambient (H H' U : Finset V) (h : H ⊆ H') :
    forestNumber G H U ≤ forestNumber G H' U := by
  apply Finset.sup_le
  intro E hE
  obtain ⟨hEH, hf⟩ := Finset.mem_filter.mp hE
  exact forest_le_number H' U E ((Finset.mem_powerset.mp hEH).trans h) hf

theorem forest_maximum (H U : Finset V) :
    ∃ E ⊆ H, RootedForest G U E ∧ E.card = forestNumber G H U := by
  have hn : (H.powerset.filter (RootedForest G U)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨by simp, empty_rooted_forest U⟩⟩
  obtain ⟨E, hE, heq⟩ := Finset.exists_mem_eq_sup _ hn Finset.card
  exact ⟨E, Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1,
    (Finset.mem_filter.mp hE).2, heq.symm⟩

theorem forest_empty_mask (H : Finset V) : forestNumber G H ∅ = 0 := by
  obtain ⟨E, hEH, hf, heq⟩ := forest_maximum (G := G) H ∅
  have hE : E = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨K, hK, _⟩ := component_cover E x hx
    have hh := hf.2 K hK
    simp at hh
  simpa [hE] using heq.symm
theorem optimalForest_spec (H U : Finset V) :
    optimalForest G H U ⊆ H ∧ RootedForest G U (optimalForest G H U) ∧
      (optimalForest G H U).card = forestNumber G H U :=
  Classical.epsilon_spec (forest_maximum H U)
end K3


-- Round 3 axiom audit.
#print axioms K3.component_nonempty
#print axioms K3.singleton_tree
#print axioms K3.component_cover
#print axioms K3.empty_rooted_forest
#print axioms K3.rooted_mask_restrict
#print axioms K3.connected_subset_closed
#print axioms K3.component_eq_of_connected
#print axioms K3.tree_rooted_forest
#print axioms K3.singleton_rooted_forest
#print axioms K3.edge_tree
#print axioms K3.crossing_edge
#print axioms K3.forest_le_number
#print axioms K3.forest_pos
#print axioms K3.forest_two_le_of_proper
#print axioms K3.acyclic_subset
#print axioms K3.component_subset_of_meets
#print axioms K3.rooted_insert_isolated
#print axioms K3.rooted_insert_unmarked_leaf
#print axioms K3.tree_leaf_ne
#print axioms K3.tree_erase_leaf
#print axioms K3.parity_partition
#print axioms K3.half_attachment
#print axioms K3.tree_separation
#print axioms K3.tree_union_unique_edge
#print axioms K3.backbone_tree_family
#print axioms K3.components_anticomplete
#print axioms K3.backbone_attachment
#print axioms K3.tree_image
#print axioms K3.treeNumber_le_of_bound
#print axioms K3.shortest_tree_bridge
#print axioms K3.forest_from_disjoint_tree
#print axioms K3.component_attachment
#print axioms K3.rooted_full_iff
#print axioms K3.full_mask_independence
#print axioms K3.clique_independence_le_one
#print axioms K3.clique_of_independence_le_one
#print axioms K3.clique_connected
#print axioms K3.clique_acyclic_card_le_two
#print axioms K3.forest_value_one_iff
#print axioms K3.clique_proper_mask
#print axioms K3.value_two_independence
#print axioms K3.forest_two_le_of_nonclique
#print axioms K3.value_two_mask_proper
#print axioms K3.disjoint_clique_masks_four
#print axioms K3.component_biUnion_mem
#print axioms K3.split_rooted_forest
#print axioms K3.splitting_pair_forests
#print axioms K3.value_two_no_rooted_triple
#print axioms K3.value_two_outside_step
#print axioms K3.value_two_outside_neighbors
#print axioms K3.component_collar_nonempty
#print axioms K3.value_two_component_complete
#print axioms K3.component_collar_anticomplete
#print axioms K3.acyclic_insert_isolated
#print axioms K3.value_two_collar_complete
#print axioms K3.value_two_structure
#print axioms K3.value_two_marks_same_neighbors
#print axioms K3.value_two_path_four_endpoint
#print axioms K3.value_two_mask_subset
#print axioms K3.maximum_tree_on
#print axioms K3.half_tree_in_ambient
#print axioms K3.forest_restrict_ambient
#print axioms K3.tree_leaf_mask_two
#print axioms K3.tree_two_two_boost
#print axioms K3.small_tree_boost_reduction
#print axioms K3.disjoint_mask_boost
#print axioms K3.unique_value_two_mask
#print axioms K3.rooted_insert_isolated_bound
#print axioms K3.path_four_tree
#print axioms K3.independent_le_two_clique_cover
#print axioms K3.disjoint_value_two_four
#print axioms K3.disjoint_masks_sum_six
#print axioms K3.forest_le_card
#print axioms K3.forest_mono_ambient
#print axioms K3.forest_maximum
#print axioms K3.forest_empty_mask
#print axioms K3.optimalForest_spec
#print axioms K3.five_tree_leaf_order
#print axioms K3.forest_step
#print axioms K3.four_vertex_forest
#print axioms K3.five_tree_two_three
