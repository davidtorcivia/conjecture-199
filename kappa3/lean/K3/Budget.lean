/- Weighted interval inequalities from k3hand/sec1_foundations.tex.
Original implementation; no copied Lean proofs. -/
import K3.Forest
import K3.Closure
namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

-- Component separation and indexed forest attachment, shared by the budgets.
private theorem component_propagate {S H K : Finset V}
    (hH : H ∈ components G S) (hK : K ∈ components G S)
    {x : V} (hxH : x ∈ H) (hxK : x ∈ K) : H ⊆ K := by
  intro y hy
  have cH := (Finset.mem_filter.mp hH).2
  have cK := (Finset.mem_filter.mp hK).2
  have hr := (cH.2.1.preconnected ⟨x, hxH⟩ ⟨y, hy⟩)
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  generalize hz : (⟨y, hy⟩ : (H : Set V)) = z at hr
  have hh : z.val ∈ K := by
    clear hz
    induction hr with
    | refl => exact hxK
    | @tail b c hr he ih => exact cK.2.2 b.val ih c.val (cH.1 c.property) he
  simpa [← hz] using hh

private theorem budget_components_anticomplete {S H K : Finset V}
    (hH : H ∈ components G S) (hK : K ∈ components G S)
    (hne : H ≠ K) : Anticomplete G H K := by
  have hd : Disjoint H K := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne (Finset.Subset.antisymm
      (component_propagate hH hK hx hy) (component_propagate hK hH hy hx))
  refine ⟨hd, ?_⟩
  intro x hx y hy he
  have hyH := (Finset.mem_filter.mp hH).2.2.2 x hx y
    ((Finset.mem_filter.mp hK).2.1 hy) he
  exact Finset.disjoint_left.mp hd hyH hy

private theorem indexed_attachment_local (S B : Finset V) (A : Finset (Finset V))
    (E : Finset V → Finset V) (hA : A ⊆ components G S)
    (hB : TreeOn G B) (hd : ∀ H ∈ A, Disjoint B (E H))
    (hE : ∀ H ∈ A, E H ⊆ H)
    (hf : ∀ H ∈ A, (G.induce (E H : Set V)).IsAcyclic)
    (ha : ∀ H ∈ A, ∀ K ∈ components G (E H),
      ((K.product B).filter fun xy => G.Adj xy.1 xy.2).card = 1) :
    TreeOn G (B ∪ A.biUnion E) ∧
      (B ∪ A.biUnion E).card = B.card + ∑ H ∈ A, (E H).card := by
  have hpair : ∀ H ∈ A, ∀ K ∈ A, H ≠ K → Anticomplete G (E H) (E K) := by
    intro H hH K hK hne
    have hh := budget_components_anticomplete (hA hH) (hA hK) hne
    exact ⟨hh.1.mono (hE H hH) (hE K hK),
      fun x hx y hy => hh.2 x (hE H hH hx) y (hE K hK hy)⟩
  constructor
  · have hh := backbone_attachment B (A.image E) hB
      (by intro F hF; obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hF
          exact hd H hH)
      (by intro F hF F' hF' hne
          obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hF
          obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hF'
          exact hpair H hH K hK (fun he => hne (congrArg E he)))
      (by intro F hF; obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hF
          exact hf H hH)
      (by intro F hF; obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hF
          exact ha H hH)
    have heq : (A.image E).biUnion id = A.biUnion E := by
      ext x
      simp
    rw [heq] at hh
    exact hh
  · rw [Finset.card_union_of_disjoint, Finset.card_biUnion]
    · intro H hH K hK hne
      exact (hpair H hH K hK hne).1
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨H, hH, hy⟩ := Finset.mem_biUnion.mp hy
      exact Finset.disjoint_left.mp (hd H hH) hx hy

private theorem indexed_attachment (S B : Finset V) (A : Finset (Finset V))
    (E : Finset V → Finset V) (hA : A ⊆ components G S)
    (hB : TreeOn G B) (hd : Disjoint B S)
    (hE : ∀ H ∈ A, E H ⊆ H)
    (hf : ∀ H ∈ A, (G.induce (E H : Set V)).IsAcyclic)
    (ha : ∀ H ∈ A, ∀ K ∈ components G (E H),
      ((K.product B).filter fun xy => G.Adj xy.1 xy.2).card = 1) :
    TreeOn G (B ∪ A.biUnion E) ∧
      (B ∪ A.biUnion E).card = B.card + ∑ H ∈ A, (E H).card := by
  exact indexed_attachment_local S B A E hA hB
    (fun H hH => hd.mono_right ((hE H hH).trans (Finset.mem_filter.mp (hA hH)).2.1))
    hE hf ha

private theorem root_edge_count (H E : Finset V) (x : V)
    (hE : E ⊆ H) (hf : RootedForest G (mask G H x) E)
    (K : Finset V) (hK : K ∈ components G E) :
    ((K.product {x}).filter fun xy => G.Adj xy.1 xy.2).card = 1 := by
  have hKH := ((Finset.mem_filter.mp hK).2.1).trans hE
  have heq : ((K.product {x}).filter fun xy => G.Adj xy.1 xy.2) =
      (K ∩ mask G H x).product {x} := by
    ext ⟨a, b⟩
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_inter, mask]
    constructor
    · rintro ⟨⟨ha, rfl⟩, he⟩
      exact ⟨⟨ha, hKH ha, he.symm⟩, rfl⟩
    · rintro ⟨⟨ha, _, he⟩, rfl⟩
      exact ⟨⟨ha, rfl⟩, he.symm⟩
  rw [heq, Finset.product_eq_sprod, Finset.card_product, hf.2 K hK]
  simp

private theorem root_tree_supported (s : Setup G) (x : V) (hx : x ∉ s.P) :
    ∃ T : Finset V, TreeOn G T ∧ T.card = 1 + s.F x ∧
      x ∈ T ∧ T ⊆ insert x s.P ∧
      ∀ y ∈ T, y ≠ x → ∃ H ∈ s.support x, y ∈ H := by
  let E := fun H => optimalForest G H (mask G H x)
  have hs H := optimalForest_spec (G := G) H (mask G H x)
  have hh := indexed_attachment s.P {x} s.Hs E (by intro H hH; exact hH)
    (singleton_tree x) (by simpa) (fun H _ => (hs H).1)
    (fun H _ => (hs H).2.1.1)
    (fun H _ => root_edge_count H (E H) x (hs H).1 (hs H).2.1)
  refine ⟨{x} ∪ s.Hs.biUnion E, hh.1, ?_, by simp, ?_, ?_⟩
  · rw [hh.2]
    simp only [Finset.card_singleton, Setup.F, attachment]
    congr 1
    exact Finset.sum_congr rfl (fun H _ => (hs H).2.2)
  · intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hy))
    · obtain ⟨H, hH, hy⟩ := Finset.mem_biUnion.mp hy
      exact Finset.mem_insert_of_mem
        ((Finset.mem_filter.mp hH).2.1 ((hs H).1 hy))

  · intro y hy hne
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (hne (Finset.mem_singleton.mp hy)).elim
    · obtain ⟨H, hH, hy⟩ := Finset.mem_biUnion.mp hy
      have hmask : (mask G H x).Nonempty := by
        by_contra hn
        have he := Finset.not_nonempty_iff_eq_empty.mp hn
        have hfzero : forestNumber G H (mask G H x) = 0 := by rw [he, forest_empty_mask]
        have hc : (E H).card = 0 := (hs H).2.2.trans hfzero
        exact Finset.notMem_empty y ((Finset.card_eq_zero.mp hc) ▸ hy)
      exact ⟨H, Finset.mem_filter.mpr ⟨hH, hmask⟩, (hs H).1 hy⟩

private theorem root_tree (s : Setup G) (x : V) (hx : x ∉ s.P) :
    ∃ T : Finset V, TreeOn G T ∧ T.card = 1 + s.F x ∧
      x ∈ T ∧ T ⊆ insert x s.P := by
  obtain ⟨T, hT, hc, hxT, hsub, _⟩ := root_tree_supported s x hx
  exact ⟨T, hT, hc, hxT, hsub⟩

-- Setup observation, sec1_foundations.tex:73–76.
theorem root_budget (s : Setup G) (x : V) (hx : x ∉ s.P) : s.F x ≤ 4 := by
  obtain ⟨T, hT, hc, _⟩ := root_tree s x hx
  have hle := (card_le_largestInducedTreeSize hT).trans s.bad.2.2.1
  omega

private theorem induced_path_tree {R : List V} (hR : InducedPath G R) :
    TreeOn G R.toFinset := by
  induction R with
  | nil => exact (hR.1.1 rfl).elim
  | cons a L ih =>
    cases L with
    | nil => simpa using singleton_tree (G := G) a
    | cons b L =>
      have ht : InducedPath G (b :: L) := by
        refine ⟨⟨by simp, hR.1.2.1.of_cons, hR.1.2.2.tail⟩, ?_⟩
        intro i j
        simpa using hR.2 ⟨i.val + 1, by simpa using i.isLt⟩
          ⟨j.val + 1, by simpa using j.isLt⟩
      have htree := ih ht
      have hn : a ∉ (b :: L).toFinset := by
        simpa using (List.nodup_cons.mp hR.1.2.1).1
      have hab : G.Adj a b := (List.isChain_cons_cons.mp hR.1.2.2).1
      have hh := htree.induce_insert_of_unique_adj hn (by simp : b ∈ (b :: L).toFinset) hab
        (by
          intro c hc he
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hc)
          have hz := (hR.2 ⟨0, by simp⟩ ⟨i + 1, by simpa using hi⟩).mp he
          have heq : i = 0 := by dsimp only at hz; omega
          subst i
          rfl)
      have heq : (a :: b :: L).toFinset = insert a (b :: L).toFinset := by
        ext x
        simp
      rw [heq]
      exact hh

private theorem pair_edge_count (P H E B : Finset V) (w u : V)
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

private theorem pair_backbone_budget (s : Setup G) (B : Finset V) (w u : V)
    (hB : TreeOn G B) (hwR : w ∈ B) (huR : u ∈ B)
    (hw : w ∉ s.P) (hu : u ∉ s.P)
    (hint : Anticomplete G (B \ {w, u}) s.P)
    (hm : Disjoint (mask G s.P w) (mask G s.P u)) :
    (∀ H ∈ s.support w ∪ s.support u, ∃ E ⊆ H,
      weight G H ≤ E.card ∧ (G.induce (E : Set V)).IsAcyclic ∧
      ∀ K ∈ components G E,
        ((K.product B).filter fun xy => G.Adj xy.1 xy.2).card = 1) ∧
    B.card + s.wt (s.support w ∪ s.support u) ≤ 5 := by
  let A := s.support w ∪ s.support u
  let E := fun H => optimalForest G H (mask G H w ∪ mask G H u)
  have hA : A ⊆ s.Hs := by
    intro H hH
    rcases Finset.mem_union.mp hH with hH | hH <;> exact (Finset.mem_filter.mp hH).1
  have hs H := optimalForest_spec (G := G) H (mask G H w ∪ mask G H u)
  have hweight : ∀ H ∈ A, weight G H ≤ (E H).card := by
    intro H hH
    rw [(hs H).2.2]
    apply component_attachment H _ (Finset.mem_filter.mp (hA hH)).2.2.1
    · rcases Finset.mem_union.mp hH with hH | hH
      · exact (Finset.mem_filter.mp hH).2.mono Finset.subset_union_left
      · exact (Finset.mem_filter.mp hH).2.mono Finset.subset_union_right
    · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcount : ∀ H ∈ A, ∀ K ∈ components G (E H),
      ((K.product B).filter fun xy => G.Adj xy.1 xy.2).card = 1 := by
    intro H hH
    exact pair_edge_count s.P H (E H) B w u
      (Finset.mem_filter.mp (hA hH)).2.1 (hs H).1 hwR huR hint hm (hs H).2.1
  refine ⟨fun H hH => ⟨E H, (hs H).1, hweight H hH, (hs H).2.1.1, hcount H hH⟩, ?_⟩
  have hd : Disjoint B s.P := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    by_cases he : x ∈ ({w, u} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hw hp
      · exact hu hp
    · exact Finset.disjoint_left.mp hint.1 (Finset.mem_sdiff.mpr ⟨hx, he⟩) hp
  have hh := indexed_attachment s.P B A E hA hB hd
    (fun H _ => (hs H).1) (fun H _ => (hs H).2.1.1) hcount
  have hle := (card_le_largestInducedTreeSize hh.1).trans s.bad.2.2.1
  rw [hh.2] at hle
  exact (Nat.add_le_add_left (Finset.sum_le_sum hweight) B.card).trans hle

-- lem:f-pair, sec1_foundations.tex:403–416.
theorem pair_attachment (s : Setup G) (R : List V) (w u : V)
    (hR : InducedPath G R) (he : Ends R w u) (hne : w ≠ u)
    (hw : w ∉ s.P) (hu : u ∉ s.P)
    (hint : Anticomplete G (R.toFinset \ {w, u}) s.P)
    (hm : Disjoint (mask G s.P w) (mask G s.P u)) :
    (∀ H ∈ s.support w ∪ s.support u, ∃ E ⊆ H,
      weight G H ≤ E.card ∧ (G.induce (E : Set V)).IsAcyclic ∧
      ∀ K ∈ components G E,
        ((K.product R.toFinset).filter fun xy => G.Adj xy.1 xy.2).card = 1) ∧
    R.length + s.wt (s.support w ∪ s.support u) ≤ 5 := by
  have hh := pair_backbone_budget s R.toFinset w u (induced_path_tree hR)
    (List.mem_toFinset.mpr (List.mem_of_mem_head? he.1))
    (List.mem_toFinset.mpr (List.mem_of_mem_getLast? he.2)) hw hu hint hm
  simpa only [List.toFinset_card_of_nodup hR.1.2.1] using hh

private theorem path_connected {R : List V} (hR : PathList G R) :
    ConnectedOn G R.toFinset := by
  induction R with
  | nil => exact (hR.1 rfl).elim
  | cons a L ih =>
    cases L with
    | nil =>
      have hh : ConnectedOn G {a} := (singleton_tree (G := G) a).connected
      simpa using hh
    | cons b L =>
      have ht : PathList G (b :: L) :=
        ⟨by simp, hR.2.1.of_cons, hR.2.2.tail⟩
      have hh := connected_induce_union (singleton_tree (G := G) a).connected.preconnected
        (ih ht).preconnected (by simp : a ∈ ({a} : Finset V))
        (by simp : b ∈ (b :: L).toFinset) (List.isChain_cons_cons.mp hR.2.2).1
      have heq : (({a} : Finset V) : Set V) ∪ ((b :: L).toFinset : Set V) =
          ((a :: b :: L).toFinset : Set V) := by ext x; simp; tauto
      rw [heq] at hh
      exact hh

private theorem tree_in_connected (S : Finset V) (hc : ConnectedOn G S)
    (w u : V) (hw : w ∈ S) (hu : u ∈ S) :
    ∃ B ⊆ S, w ∈ B ∧ u ∈ B ∧ TreeOn G B := by
  obtain ⟨T, hwT, huT, hT⟩ := hc.exists_induced_tree_containing_pair ⟨w, hw⟩ ⟨u, hu⟩
  let B := T.image Subtype.val
  have hBS : B ⊆ S := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  let f : ((G.induce (S : Set V)).induce (T : Set (S : Set V))) ≃g
      G.induce (B : Set V) := {
    toEquiv := {
      toFun := fun x => ⟨x.val.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩
      invFun := fun x => ⟨⟨x.val, hBS x.property⟩, by
        obtain ⟨y, hy, he⟩ := Finset.mem_image.mp x.property
        have he' : y = ⟨x.val, hBS x.property⟩ := Subtype.ext he
        exact he' ▸ hy⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
    map_rel_iff' := by intro x y; rfl }
  exact ⟨B, hBS, Finset.mem_image.mpr ⟨⟨w, hw⟩, hwT, rfl⟩,
    Finset.mem_image.mpr ⟨⟨u, hu⟩, huT, rfl⟩, f.isTree_iff.mp hT⟩

private theorem interval_subset (s : Setup G) (t : ℕ × ℕ) (ht : t ∈ s.intervals) :
    (s.interval t).toFinset ⊆ s.W \ s.P := by
  have hr := (Finset.mem_filter.mp ht).2
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
  have hil : i < t.2 - t.1 := by
    have hh : i < min (t.2 - t.1) (s.Q₀.length - t.1) := by
      simpa [Setup.interval] using hi
    omega
  have hlen : t.1 + i < s.Q₀.length := by
    have hh : i < min (t.2 - t.1) (s.Q₀.length - t.1) := by
      simpa [Setup.interval] using hi
    omega
  simpa [Setup.interval] using hr.2.2.1 (t.1 + i) hlen (by omega) (by omega)

private theorem interval_path (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t) :
    PathList G (s.interval t) := by
  refine ⟨by intro he; have := ht.2; rw [he] at this; simp at this,
    s.cover.path_valid.2.1.drop.take,
    (s.cover.path_valid.2.2.drop t.1).take _⟩

private theorem ends_ne {R : List V} (hn : R.Nodup) (hl : 2 ≤ R.length)
    {w u : V} (he : Ends R w u) : w ≠ u := by
  have h0 : 0 < R.length := by omega
  have hl' : R.length - 1 < R.length := by omega
  have hw : R[0] = w := by
    simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] using he.1
  have hu : R[R.length - 1] = u := by
    simpa [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl'] using he.2
  intro heq
  have hi := (List.Nodup.getElem_inj_iff hn).mp (hw.trans (heq.trans hu.symm))
  omega

private theorem portal_data (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t)
    (w u : V) (he : Ends (s.interval t) w u) :
    s.portals t = {w, u} ∧ w ∉ s.P ∧ u ∉ s.P ∧ w ≠ u ∧
      s.intervalSupport t = s.support w ∪ s.support u := by
  have hp : s.portals t = {w, u} := by simp [Setup.portals, he.1, he.2]
  have hw := interval_subset s t ht.1 (List.mem_toFinset.mpr (List.mem_of_mem_head? he.1))
  have hu := interval_subset s t ht.1 (List.mem_toFinset.mpr (List.mem_of_mem_getLast? he.2))
  refine ⟨hp, (Finset.mem_sdiff.mp hw).2, (Finset.mem_sdiff.mp hu).2,
    ends_ne (interval_path s t ht).2.1 ht.2 he, ?_⟩
  simp [Setup.intervalSupport, hp]

private theorem interval_backbone (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t)
    (w u : V) (he : Ends (s.interval t) w u) :
    ∃ B ⊆ (s.interval t).toFinset, w ∈ B ∧ u ∈ B ∧ TreeOn G B ∧
      B.card + s.wt (s.intervalSupport t) ≤ 5 := by
  obtain ⟨B, hB, hw, hu, htree⟩ := tree_in_connected (s.interval t).toFinset
    (path_connected (interval_path s t ht)) w u
    (List.mem_toFinset.mpr (List.mem_of_mem_head? he.1))
    (List.mem_toFinset.mpr (List.mem_of_mem_getLast? he.2))
  obtain ⟨hp, hwP, huP, hne, hsup⟩ := portal_data s t ht w u he
  have hint : Anticomplete G (B \ {w, u}) s.P := by
    refine ⟨?_, ?_⟩
    · apply Finset.disjoint_left.mpr
      intro x hx hxP
      exact (Finset.mem_sdiff.mp (interval_subset s t ht.1
        (hB (Finset.mem_sdiff.mp hx).1))).2 hxP
    · intro x hx p hpP
      apply (interval_rigidity s).2.1 t ht.1 x
      simpa [hp] using Finset.mem_sdiff.mpr ⟨hB (Finset.mem_sdiff.mp hx).1,
        (Finset.mem_sdiff.mp hx).2⟩
      exact hpP
  have hh := (pair_backbone_budget s B w u htree hw hu hwP huP hint
    ((interval_rigidity s).2.2.1 t ht w u he)).2
  rw [← hsup] at hh
  exact ⟨B, hB, hw, hu, htree, hh⟩

theorem interval_budget (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t) :
    s.wt (s.intervalSupport t) ≤ 3 ∧ 0 ≤ s.deficit t ∧ s.deficit t ≤ 2 := by
  have hn := (interval_path s t ht).1
  let w := (s.interval t).head hn
  let u := (s.interval t).getLast hn
  have he : Ends (s.interval t) w u :=
    ⟨List.head?_eq_some_head hn, List.getLast?_eq_some_getLast hn⟩
  obtain ⟨hp, hwP, huP, hne, hsup⟩ := portal_data s t ht w u he
  obtain ⟨B, _, hw, hu, _, hle⟩ := interval_backbone s t ht w u he
  have htwo : 2 ≤ B.card := by
    have hh := Finset.card_le_card (Finset.insert_subset hw (Finset.singleton_subset_iff.mpr hu))
    simpa [hne] using hh
  have hwS : w ∈ s.Sall := Finset.mem_biUnion.mpr ⟨t, ht.1, by simp [hp]⟩
  obtain ⟨v, hv⟩ := (interval_rigidity s).2.2.2 w hwS
  obtain ⟨hvP, hwv⟩ := Finset.mem_filter.mp hv
  obtain ⟨H, hH, hvH⟩ := component_cover s.P v hvP
  have hHw : H ∈ s.support w := Finset.mem_filter.mpr
    ⟨hH, ⟨v, Finset.mem_filter.mpr ⟨hvH, hwv⟩⟩⟩
  have hHI : H ∈ s.intervalSupport t := by rw [hsup]; exact Finset.mem_union_left _ hHw
  have hwpos : 1 ≤ weight G H := by
    let : Nonempty (H : Set V) := ⟨⟨v, hvH⟩⟩
    have hh := one_le_largestInducedTreeSize (G.induce (H : Set V))
    unfold weight treeNumber
    omega
  have hpos : 1 ≤ s.wt (s.intervalSupport t) := hwpos.trans
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hHI)
  unfold Setup.deficit
  omega

private theorem anticomplete_tree_budget (s : Setup G) (T U : Finset V)
    (hT : TreeOn G T) (hU : TreeOn G U) (ha : Anticomplete G T U) :
    (T.card + 1) / 2 + (U.card + 1) / 2 + 1 ≤ 5 := by
  obtain ⟨x⟩ := hT.connected.nonempty
  obtain ⟨y⟩ := hU.connected.nonempty
  have hn : (T.product U).Nonempty := ⟨(x.val, y.val),
    Finset.mem_product.mpr ⟨x.property, y.property⟩⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (T.product U) (fun p => G.dist p.1 p.2) hn
  have hpm := Finset.mem_product.mp hp
  have hne : p.1 ≠ p.2 := by intro he; exact Finset.disjoint_left.mp ha.1 (he ▸ hpm.1) hpm.2
  have hd0 := dist_ne_zero_iff_ne_and_reachable.mpr ⟨hne, s.bad.1 p.1 p.2⟩
  have hd1 : G.dist p.1 p.2 ≠ 1 := by
    intro he
    exact ha.2 p.1 hpm.1 p.2 hpm.2 (dist_eq_one_iff_adj.mp he)
  have hh := tree_separation s.bad.1 T U hT hU ha (G.dist p.1 p.2)
    ⟨p.1, hpm.1, p.2, hpm.2, rfl⟩
    (fun a ha b hb => hmin (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩))
  have hb := s.bad.2.2.1
  omega

private theorem root_separation_budget (s : Setup G) (x y : V)
    (hx : x ∉ s.P) (hy : y ∉ s.P) (hne : x ≠ y)
    (hxy : ¬ G.Adj x y) (hcommon : ¬ (s.support x ∩ s.support y).Nonempty) :
    (1 + s.F x + 1) / 2 + (1 + s.F y + 1) / 2 + 1 ≤ 5 := by
  obtain ⟨T, hT, hcT, hxT, hTP, hTs⟩ := root_tree_supported s x hx
  obtain ⟨U, hU, hcU, hyU, hUP, hUs⟩ := root_tree_supported s y hy
  have diff : ∀ H ∈ s.support x, ∀ K ∈ s.support y, H ≠ K := by
    intro H hH K hK he
    subst K
    exact hcommon ⟨H, Finset.mem_inter.mpr ⟨hH, hK⟩⟩
  have missx : ∀ b ∈ U, ¬ G.Adj x b := by
    intro b hb he
    by_cases hby : b = y
    · exact hxy (hby ▸ he)
    obtain ⟨H, hH, hbH⟩ := hUs b hb hby
    have hHx : H ∈ s.support x := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hH).1, ⟨b, Finset.mem_filter.mpr ⟨hbH, he⟩⟩⟩
    exact diff H hHx H hH rfl
  have missy : ∀ a ∈ T, ¬ G.Adj a y := by
    intro a ha he
    by_cases hax : a = x
    · exact hxy (hax ▸ he)
    obtain ⟨H, hH, haH⟩ := hTs a ha hax
    have hHy : H ∈ s.support y := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hH).1, ⟨a, Finset.mem_filter.mpr ⟨haH, he.symm⟩⟩⟩
    exact diff H hH H hHy rfl
  have hanti : Anticomplete G T U := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro a ha hb
      have hax : a ≠ x := by
        intro he
        have hh := hUP hb
        rw [he] at hh
        rcases Finset.mem_insert.mp hh with hh | hh
        · exact hne hh
        · exact hx hh
      have hay : a ≠ y := by
        intro he
        have hh := hTP ha
        rw [he] at hh
        rcases Finset.mem_insert.mp hh with hh | hh
        · exact hne hh.symm
        · exact hy hh
      obtain ⟨H, hH, haH⟩ := hTs a ha hax
      obtain ⟨K, hK, haK⟩ := hUs a hb hay
      exact Finset.disjoint_left.mp
        (budget_components_anticomplete (Finset.mem_filter.mp hH).1
          (Finset.mem_filter.mp hK).1 (diff H hH K hK)).1 haH haK
    · intro a ha b hb he
      by_cases hax : a = x
      · exact missx b hb (hax ▸ he)
      by_cases hby : b = y
      · exact missy a ha (hby ▸ he)
      obtain ⟨H, hH, haH⟩ := hTs a ha hax
      obtain ⟨K, hK, hbK⟩ := hUs b hb hby
      exact (budget_components_anticomplete (Finset.mem_filter.mp hH).1
        (Finset.mem_filter.mp hK).1 (diff H hH K hK)).2 a haH b hbK he
  simpa only [hcT, hcU] using anticomplete_tree_budget s T U hT hU hanti

private theorem exclusive_backbone_budget (s : Setup G) (x y : V)
    (B : Finset V) (hB : TreeOn G B) (hxB : x ∈ B) (hyB : y ∈ B)
    (hd : ∀ H ∈ s.exclusive x y ∪ s.exclusive y x, Disjoint B H)
    (hi : ∀ H ∈ s.exclusive x y ∪ s.exclusive y x,
      ∀ b ∈ B, b ≠ x → b ≠ y → ∀ v ∈ H, ¬ G.Adj b v) :
    B.card + (∑ H ∈ s.exclusive x y, attachment G H x) +
      (∑ H ∈ s.exclusive y x, attachment G H y) ≤ 5 := by
  let A := s.exclusive x y ∪ s.exclusive y x
  let r := fun H => if H ∈ s.exclusive x y then x else y
  let E := fun H => optimalForest G H (mask G H (r H))
  have hs H := optimalForest_spec (G := G) H (mask G H (r H))
  have hA : A ⊆ s.Hs := by
    intro H hH
    rcases Finset.mem_union.mp hH with hH | hH <;>
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hH).1).1
  have hr : ∀ H ∈ A, r H ∈ B := by
    intro H _; dsimp [r]; split_ifs <;> assumption
  have contact : ∀ H ∈ A, ∀ b ∈ B, ∀ v ∈ H, G.Adj v b → b = r H := by
    intro H hH b hb v hv he
    have hn : b = x ∨ b = y := by
      by_contra hn
      exact hi H hH b hb (not_or.mp hn).1 (not_or.mp hn).2 v hv he.symm
    by_cases hh : H ∈ s.exclusive x y
    · have hny := (Finset.mem_sdiff.mp hh).2
      have hby : b ≠ y := by
        intro e; subst b
        exact hny (Finset.mem_filter.mpr ⟨hA hH, v, Finset.mem_filter.mpr ⟨hv, he.symm⟩⟩)
      simpa [r, hh] using hn.resolve_right hby
    · have hHy := (Finset.mem_union.mp hH).resolve_left hh
      have hnx := (Finset.mem_sdiff.mp hHy).2
      have hbx : b ≠ x := by
        intro e; subst b
        exact hnx (Finset.mem_filter.mpr ⟨hA hH, v, Finset.mem_filter.mpr ⟨hv, he.symm⟩⟩)
      simpa [r, hh] using hn.resolve_left hbx
  have hc : ∀ H ∈ A, ∀ K ∈ components G (E H),
      ((K.product B).filter fun xy => G.Adj xy.1 xy.2).card = 1 := by
    intro H hH K hK
    have heq : ((K.product B).filter fun xy => G.Adj xy.1 xy.2) =
        ((K.product {r H}).filter fun xy => G.Adj xy.1 xy.2) := by
      ext ⟨v, b⟩
      simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hp, hb⟩, he⟩
        exact ⟨⟨hp, contact H hH b hb v
          ((hs H).1 ((Finset.mem_filter.mp hK).2.1 hp)) he⟩, he⟩
      · rintro ⟨⟨hp, heq⟩, he⟩
        exact ⟨⟨hp, heq ▸ hr H hH⟩, he⟩
    rw [heq]
    exact root_edge_count H (E H) (r H) (hs H).1 (hs H).2.1 K hK
  have ht := indexed_attachment_local s.P B A E hA hB
    (fun H hH => (hd H hH).mono_right (hs H).1)
    (fun H _ => (hs H).1) (fun H _ => (hs H).2.1.1) hc
  have hle := (card_le_largestInducedTreeSize ht.1).trans s.bad.2.2.1
  rw [ht.2] at hle
  have heq : (∑ H ∈ A, (E H).card) =
      (∑ H ∈ s.exclusive x y, attachment G H x) +
      (∑ H ∈ s.exclusive y x, attachment G H y) := by
    rw [Finset.sum_union (show Disjoint (s.exclusive x y) (s.exclusive y x) from by
      apply Finset.disjoint_left.mpr
      intro H hx hy
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1)]
    congr 1
    · apply Finset.sum_congr rfl
      intro H hH
      simpa [E, r, hH, attachment] using (hs H).2.2
    · apply Finset.sum_congr rfl
      intro H hH
      have hn : H ∉ s.exclusive x y := by
        intro hh; exact (Finset.mem_sdiff.mp hH).2 (Finset.mem_sdiff.mp hh).1
      simpa [E, r, hn, attachment] using (hs H).2.2
  rw [heq] at hle
  omega

-- lem:f-cohesion(b), sec1_foundations.tex:485–497.
theorem support_overlap_roots (s : Setup G) (x y : V) (hx : x ∉ s.P) (hy : y ∉ s.P)
    (hne : x ≠ y) :
    (5 < (1 + s.F x + 1) / 2 + (1 + s.F y + 1) / 2 + 1 →
      G.Adj x y ∨ (s.support x ∩ s.support y).Nonempty) ∧
    ((G.Adj x y ∨ (s.support x ∩ s.support y).Nonempty) →
      (s.F x : ℤ) + s.F y - 3 + (if G.Adj x y then 0 else 1) ≤
        ∑ H ∈ s.support x ∩ s.support y, (attachment G H x + attachment G H y : ℕ)) := by
  constructor
  · intro hlarge
    by_contra hn
    exact (not_le_of_gt hlarge) (root_separation_budget s x y hx hy hne
      (not_or.mp hn).1 (not_or.mp hn).2)
  · intro hmeet
    have hback : ∃ B : Finset V, TreeOn G B ∧ x ∈ B ∧ y ∈ B ∧
        2 + (if G.Adj x y then 0 else 1) ≤ B.card ∧
        (∀ K ∈ s.exclusive x y ∪ s.exclusive y x, Disjoint B K) ∧
        (∀ K ∈ s.exclusive x y ∪ s.exclusive y x,
          ∀ b ∈ B, b ≠ x → b ≠ y → ∀ v ∈ K, ¬ G.Adj b v) := by
      have hK (K : Finset V) (hk : K ∈ s.exclusive x y ∪ s.exclusive y x) :
          K ∈ s.Hs := by
        rcases Finset.mem_union.mp hk with hk | hk <;>
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).1
      have hroots (K : Finset V) (hk : K ∈ s.exclusive x y ∪ s.exclusive y x) :
          x ∉ K ∧ y ∉ K :=
        ⟨fun h => hx ((Finset.mem_filter.mp (hK K hk)).2.1 h),
         fun h => hy ((Finset.mem_filter.mp (hK K hk)).2.1 h)⟩
      by_cases he : G.Adj x y
      · refine ⟨{x, y}, edge_tree he, by simp, by simp, by simp [he, hne], ?_, ?_⟩
        · intro K hk; simpa using hroots K hk
        · intro K hk b hb hbx hby
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          exact (hb.elim hbx hby).elim
      · obtain ⟨H, hH⟩ := hmeet.resolve_left he
        obtain ⟨hHx, hHy⟩ := Finset.mem_inter.mp hH
        have hHH := (Finset.mem_filter.mp hHx).1
        obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hHx).2
        obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hHy).2
        have hc : ConnectedOn G (insert y (insert x H)) := by
          have hc1 := connected_induce_union (singleton_tree (G := G) x).connected.preconnected
            (Finset.mem_filter.mp hHH).2.2.1.preconnected
            (by simp : x ∈ ({x} : Finset V)) (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
          have hc1' : ConnectedOn G (insert x H) := by
            have eq : (({x} : Finset V) : Set V) ∪ (H : Set V) =
                ((insert x H : Finset V) : Set V) := by ext v; simp
            rw [eq] at hc1
            exact hc1
          have hc2 := connected_induce_union (singleton_tree (G := G) y).connected.preconnected
            hc1'.preconnected (by simp : y ∈ ({y} : Finset V))
            (Finset.mem_insert_of_mem (Finset.mem_filter.mp hz).1) (Finset.mem_filter.mp hz).2
          have eq : (({y} : Finset V) : Set V) ∪ ((insert x H : Finset V) : Set V) =
              ((insert y (insert x H) : Finset V) : Set V) := by ext v; simp; tauto
          rw [eq] at hc2
          exact hc2
        obtain ⟨B, hsub, hxB, hyB, hB⟩ := tree_in_connected _ hc x y (by simp) (by simp)
        have hthree : 3 ≤ B.card := by
          by_contra hn
          have heq : B = {x, y} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset hxB (Finset.singleton_subset_iff.mpr hyB))
            (by simp [hne]; omega)).symm
          obtain ⟨p⟩ := hB.connected.preconnected ⟨x, hxB⟩ ⟨y, hyB⟩
          cases p with
          | nil => exact hne rfl
          | @cons z a b hab p =>
            have ha : a.val ∈ ({x, y} : Finset V) := heq ▸ a.property
            rcases Finset.mem_insert.mp ha with ha | ha
            · exact hab.ne (Subtype.ext ha.symm)
            · exact he (by simpa only [SimpleGraph.induce_adj, Finset.mem_singleton.mp ha] using hab)
        have hanti (K : Finset V) (hk : K ∈ s.exclusive x y ∪ s.exclusive y x) :
            Anticomplete G H K := by
          apply budget_components_anticomplete hHH (hK K hk)
          intro eq; subst K
          rcases Finset.mem_union.mp hk with hk | hk
          · exact (Finset.mem_sdiff.mp hk).2 hHy
          · exact (Finset.mem_sdiff.mp hk).2 hHx
        refine ⟨B, hB, hxB, hyB, by simpa [he] using hthree, ?_, ?_⟩
        · intro K hk
          apply Finset.disjoint_left.mpr
          intro b hb hbK
          rcases Finset.mem_insert.mp (hsub hb) with rfl | hb
          · exact (hroots K hk).2 hbK
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (hroots K hk).1 hbK
          exact Finset.disjoint_left.mp (hanti K hk).1 hb hbK
        · intro K hk b hb hbx hby v hv
          exact (hanti K hk).2 b
            ((Finset.mem_insert.mp ((Finset.mem_insert.mp (hsub hb)).resolve_left hby)).resolve_left hbx) v hv
    obtain ⟨B, hB, hxB, hyB, hcard, hd, hi⟩ := hback
    have hbound := exclusive_backbone_budget s x y B hB hxB hyB hd hi
    have hsplit (a b : V) :
        s.F a = (∑ H ∈ s.exclusive a b, attachment G H a) +
          ∑ H ∈ s.support a ∩ s.support b, attachment G H a := by
      have hs : s.F a = ∑ H ∈ s.support a, attachment G H a := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro H hH hn
        have hm : mask G H a = ∅ := Finset.not_nonempty_iff_eq_empty.mp
          (fun hh => hn (Finset.mem_filter.mpr ⟨hH, hh⟩))
        simp [attachment, hm, forest_empty_mask]
      rw [hs]
      symm
      exact (Finset.sum_union (Finset.disjoint_sdiff_inter (s.support a) (s.support b))).symm.trans
        (by rw [Finset.sdiff_union_inter])
    have hsum : (∑ H ∈ s.support x ∩ s.support y,
        (attachment G H x + attachment G H y : ℕ)) =
        (∑ H ∈ s.support x ∩ s.support y, attachment G H x) +
        (∑ H ∈ s.support y ∩ s.support x, attachment G H y) := by
      rw [Finset.sum_add_distrib, Finset.inter_comm (s.support y)]
    have hsx := hsplit x y
    have hsy := hsplit y x
    simp only [← Nat.cast_add]
    rw [hsum]
    split_ifs at * <;> omega

-- lem:f-wp, sec1_foundations.tex:177–181.
theorem weight_four_overlap (s : Setup G) (x y : V) (hx : x ∉ s.P) (hy : y ∉ s.P)
    (hne : x ≠ y) (hfx : s.wt (s.support x) = 4) (hfy : s.wt (s.support y) = 4) :
    3 ≤ s.wt (s.support x ∩ s.support y) := by
  have saturated (z : V) (hz : z ∉ s.P) (hwt : s.wt (s.support z) = 4) :
      s.F z = 4 ∧ ∀ H ∈ s.support z, attachment G H z = weight G H := by
    have hpoint : ∀ H ∈ s.support z, weight G H ≤ attachment G H z := by
      intro H hH
      obtain ⟨hHH, hmask⟩ := Finset.mem_filter.mp hH
      exact component_attachment H (mask G H z) (Finset.mem_filter.mp hHH).2.2.1
        hmask (Finset.filter_subset _ _)
    have hF : s.F z = ∑ H ∈ s.support z, attachment G H z := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro H hH hn
      have he : mask G H z = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        intro hh
        exact hn (Finset.mem_filter.mpr ⟨hH, hh⟩)
      simp only [attachment, he, forest_empty_mask]
    have hle := Finset.sum_le_sum hpoint
    change s.wt (s.support z) ≤ _ at hle
    rw [← hF, hwt] at hle
    have hval : s.F z = 4 := Nat.le_antisymm (root_budget s z hz) hle
    refine ⟨hval, ?_⟩
    have heq : (∑ H ∈ s.support z, weight G H) =
        ∑ H ∈ s.support z, attachment G H z := by
      rw [← hF, hval]
      exact hwt
    exact fun H hH => ((Finset.sum_eq_sum_iff_of_le hpoint).mp heq H hH).symm
  obtain ⟨hFx, hxval⟩ := saturated x hx hfx
  obtain ⟨hFy, hyval⟩ := saturated y hy hfy
  have hc := support_overlap_roots s x y hx hy hne
  have hh := hc.2 (hc.1 (by rw [hFx, hFy]; decide))
  have heq : (∑ H ∈ s.support x ∩ s.support y,
      (attachment G H x + attachment G H y : ℕ)) =
      2 * s.wt (s.support x ∩ s.support y) := by
    calc
      _ = ∑ H ∈ s.support x ∩ s.support y, (weight G H + weight G H) := by
        apply Finset.sum_congr rfl
        intro H hH
        rw [hxval H (Finset.mem_inter.mp hH).1, hyval H (Finset.mem_inter.mp hH).2]
      _ = _ := by rw [Finset.sum_add_distrib]; unfold Setup.wt; omega
  simp only [← Nat.cast_add] at hh
  rw [heq, hFx, hFy] at hh
  split_ifs at hh <;> omega

private theorem pair_tree (s : Setup G) (B : Finset V) (w u : V)
    (hB : TreeOn G B) (hwB : w ∈ B) (huB : u ∈ B)
    (hw : w ∉ s.P) (hu : u ∉ s.P)
    (hint : Anticomplete G (B \ {w, u}) s.P)
    (hm : Disjoint (mask G s.P w) (mask G s.P u)) :
    ∃ T, TreeOn G T ∧ B ⊆ T ∧ T ⊆ B ∪ s.P ∧
      B.card + s.wt (s.support w ∪ s.support u) ≤ T.card ∧
      ∀ v ∈ T, v ∉ B → ∃ H ∈ s.support w ∪ s.support u, v ∈ H := by
  have hf := (pair_backbone_budget s B w u hB hwB huB hw hu hint hm).1
  let A := s.support w ∪ s.support u
  let E := fun H => if h : H ∈ A then Classical.choose (hf H h) else ∅
  have hs : ∀ H ∈ A, E H ⊆ H ∧ weight G H ≤ (E H).card ∧
      (G.induce (E H : Set V)).IsAcyclic ∧ ∀ K ∈ components G (E H),
      ((K.product B).filter fun xy => G.Adj xy.1 xy.2).card = 1 := by
    intro H hH
    have heq : E H = Classical.choose (hf H hH) := dif_pos hH
    rw [heq]
    exact Classical.choose_spec (hf H hH)
  have hA : A ⊆ s.Hs := by
    intro H hH
    rcases Finset.mem_union.mp hH with hH | hH <;> exact (Finset.mem_filter.mp hH).1
  have hd : Disjoint B s.P := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    by_cases he : x ∈ ({w, u} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hw hp
      · exact hu hp
    · exact Finset.disjoint_left.mp hint.1 (Finset.mem_sdiff.mpr ⟨hx, he⟩) hp
  have hh := indexed_attachment s.P B A E hA hB hd
    (fun H hH => (hs H hH).1) (fun H hH => (hs H hH).2.2.1)
    (fun H hH => (hs H hH).2.2.2)
  refine ⟨B ∪ A.biUnion E, hh.1, Finset.subset_union_left, ?_, ?_, ?_⟩
  · apply Finset.union_subset_union_right
    intro x hx
    obtain ⟨H, hH, hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp (hA hH)).2.1 ((hs H hH).1 hx)
  · rw [hh.2]
    exact Nat.add_le_add_left (Finset.sum_le_sum (fun H hH => (hs H hH).2.1)) _
  · intro v hv hn
    obtain ⟨H, hH, hv⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hv).resolve_left hn)
    exact ⟨H, hH, (hs H hH).1 hv⟩

private theorem interval_root_separation_impossible (s : Setup G) (t : ℕ × ℕ)
    (ht : s.type2 t) (w u : V) (R : List V) (hR : s.ShortestPortalPath t w u R)
    (a : V) (ha : a ∉ s.P ∪ R.toFinset) (hwa : s.wt (s.support a) = 4)
    (hn : ¬ (s.support a ∩ s.intervalSupport t).Nonempty)
    (hm : ¬ (mask G R.toFinset a).Nonempty) : False := by
  obtain ⟨hp, hw, hu, hne, hsup⟩ := portal_data s t ht w u hR.1
  have haP : a ∉ s.P := fun h => ha (Finset.mem_union_left _ h)
  have haR : a ∉ R.toFinset := fun h => ha (Finset.mem_union_right _ h)
  obtain ⟨B, hBR, hwB, huB, hB⟩ := tree_in_connected R.toFinset (path_connected hR.2.1)
    w u (List.mem_toFinset.mpr (List.mem_of_mem_head? hR.2.2.1.1))
      (List.mem_toFinset.mpr (List.mem_of_mem_getLast? hR.2.2.1.2))
  have hBI := hBR.trans hR.2.2.2.1
  have hBP : Disjoint B s.P := by
    apply Finset.disjoint_left.mpr
    intro b hb hbP
    exact (Finset.mem_sdiff.mp (interval_subset s t ht.1 (hBI hb))).2 hbP
  have hint : Anticomplete G (B \ {w, u}) s.P := by
    refine ⟨hBP.mono_left Finset.sdiff_subset, ?_⟩
    intro b hb p hpP
    apply (interval_rigidity s).2.1 t ht.1 b
    · simpa [hp] using Finset.mem_sdiff.mpr ⟨hBI (Finset.mem_sdiff.mp hb).1,
        (Finset.mem_sdiff.mp hb).2⟩
    · exact hpP
  obtain ⟨U, hU, hBU, hUP, hcU, hUs⟩ := pair_tree s B w u hB hwB huB hw hu hint
    ((interval_rigidity s).2.2.1 t ht w u hR.1)
  obtain ⟨T, hT, hcT, haT, hTP, hTs⟩ := root_tree_supported s a haP
  have comp (H : Finset V) (hH : H ∈ s.support w ∪ s.support u) : H ∈ s.Hs := by
    rcases Finset.mem_union.mp hH with hH | hH <;> exact (Finset.mem_filter.mp hH).1
  have diff (H K : Finset V) (hH : H ∈ s.support a)
      (hK : K ∈ s.support w ∪ s.support u) : H ≠ K := by
    intro e; subst K
    exact hn ⟨H, Finset.mem_inter.mpr ⟨hH, by rwa [hsup]⟩⟩
  have missB : ∀ v ∈ T, ∀ b ∈ B, ¬ G.Adj v b := by
    intro v hv b hb he
    by_cases hva : v = a
    · exact hm ⟨b, Finset.mem_filter.mpr ⟨hBR hb, hva ▸ he⟩⟩
    obtain ⟨H, hH, hvH⟩ := hTs v hv hva
    have hvP := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2.1 hvH
    by_cases hbw : b = w
    · have hHw : H ∈ s.support w := Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hH).1, v, Finset.mem_filter.mpr ⟨hvH, hbw ▸ he.symm⟩⟩
      exact diff H H hH (Finset.mem_union_left _ hHw) rfl
    by_cases hbu : b = u
    · have hHu : H ∈ s.support u := Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hH).1, v, Finset.mem_filter.mpr ⟨hvH, hbu ▸ he.symm⟩⟩
      exact diff H H hH (Finset.mem_union_right _ hHu) rfl
    exact hint.2 b (by simp [hb, hbw, hbu]) v hvP he.symm
  have hanti : Anticomplete G T U := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro v hv hvU
      by_cases hva : v = a
      · rcases Finset.mem_union.mp (hUP hvU) with hvB | hvP
        · exact haR (hva ▸ hBR hvB)
        · exact haP (hva ▸ hvP)
      obtain ⟨H, hH, hvH⟩ := hTs v hv hva
      have hvP := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2.1 hvH
      have hvB : v ∉ B := fun hh => Finset.disjoint_left.mp hBP hh hvP
      obtain ⟨K, hK, hvK⟩ := hUs v hvU hvB
      exact Finset.disjoint_left.mp (budget_components_anticomplete
        (Finset.mem_filter.mp hH).1 (comp K hK) (diff H K hH hK)).1 hvH hvK
    · intro v hv b hb he
      by_cases hbB : b ∈ B
      · exact missB v hv b hbB he
      obtain ⟨K, hK, hbK⟩ := hUs b hb hbB
      by_cases hva : v = a
      · have hKa : K ∈ s.support a := Finset.mem_filter.mpr
          ⟨comp K hK, b, Finset.mem_filter.mpr ⟨hbK, hva ▸ he⟩⟩
        exact diff K K hKa hK rfl
      obtain ⟨H, hH, hvH⟩ := hTs v hv hva
      exact (budget_components_anticomplete (Finset.mem_filter.mp hH).1
        (comp K hK) (diff H K hH hK)).2 v hvH b hbK he
  have hF : 4 ≤ s.F a := by
    rw [← hwa]
    exact (Finset.sum_le_sum (fun H hH => component_attachment H (mask G H a)
      (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2.2.1
      (Finset.mem_filter.mp hH).2 (Finset.filter_subset _ _))).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have hbcard : 2 ≤ B.card := by
    have hh := Finset.card_le_card (Finset.insert_subset hwB (Finset.singleton_subset_iff.mpr huB))
    simpa [hne] using hh
  have hpos : 1 ≤ s.wt (s.support w ∪ s.support u) := by
    have hd := (interval_budget s t ht).2.2
    unfold Setup.deficit at hd
    rw [hsup] at hd
    omega
  have hh := anticomplete_tree_budget s T U hT hU hanti
  omega

-- Unlike pair_edge_count, this counts both root incidences separately and
-- therefore permits overlapping masks (the split forests exclude double marks).
private theorem split_pair_edge_count (P H E B : Finset V) (x y : V)
    (hHP : H ⊆ P) (hEH : E ⊆ H) (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y)
    (hint : Anticomplete G (B \ {x, y}) P)
    (hf : PairForest G (mask G H x) (mask G H y) E)
    (K : Finset V) (hK : K ∈ components G E) :
    ((K.product B).filter fun xy => G.Adj xy.1 xy.2).card = 1 := by
  have hKH := ((Finset.mem_filter.mp hK).2.1).trans hEH
  have heq : ((K.product B).filter fun xy => G.Adj xy.1 xy.2) =
      (K ∩ mask G H x).product {x} ∪ (K ∩ mask G H y).product {y} := by
    ext ⟨v, b⟩
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
      Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, mask]
    constructor
    · rintro ⟨⟨hv, hb⟩, he⟩
      have hby : b = x ∨ b = y := by
        by_contra hn
        exact hint.2 b (by simp_all) v (hHP (hKH hv)) he.symm
      rcases hby with rfl | rfl
      · exact Or.inl ⟨⟨hv, hKH hv, he.symm⟩, rfl⟩
      · exact Or.inr ⟨⟨hv, hKH hv, he.symm⟩, rfl⟩
    · rintro (⟨⟨hv, _, he⟩, rfl⟩ | ⟨⟨hv, _, he⟩, rfl⟩)
      · exact ⟨⟨hv, hx⟩, he.symm⟩
      · exact ⟨⟨hv, hy⟩, he.symm⟩
  rw [heq, Finset.card_union_of_disjoint]
  · simpa only [Finset.product_eq_sprod, Finset.card_product,
      Finset.card_singleton, Nat.mul_one] using hf.2 K hK
  · apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hne ((Finset.mem_singleton.mp (Finset.mem_product.mp hp).2).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hq).2))

private theorem pair_number_maximum (H U W : Finset V) :
    ∃ E ⊆ H, PairForest G U W E ∧ E.card = pairNumber G H U W := by
  have hn : (H.powerset.filter (PairForest G U W)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨by simp, ?_⟩⟩
    refine ⟨(empty_rooted_forest (G := G) U).1, ?_⟩
    intro K hK
    obtain ⟨v, hv⟩ := component_nonempty hK
    exact (Finset.notMem_empty v ((Finset.mem_filter.mp hK).2.1 hv)).elim
  obtain ⟨E, hE, he⟩ := Finset.exists_mem_eq_sup _ hn Finset.card
  exact ⟨E, Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1,
    (Finset.mem_filter.mp hE).2, he.symm⟩

-- A two-root backbone can carry optimal pair forests even when the root
-- masks overlap. This is the attachment needed in the third cohesion case.
private theorem split_pair_backbone_budget (s : Setup G) (B : Finset V) (x y : V)
    (hB : TreeOn G B) (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y)
    (hd : Disjoint B s.P) (hint : Anticomplete G (B \ {x, y}) s.P) :
    B.card + ∑ H ∈ s.Hs, pairNumber G H (mask G H x) (mask G H y) ≤ 5 := by
  choose E hEH hf hc using fun H => pair_number_maximum (G := G) H (mask G H x) (mask G H y)
  have hh := indexed_attachment s.P B s.Hs E (fun _ h => h) hB hd
    (fun H _ => hEH H) (fun H _ => (hf H).1)
    (fun H hH => split_pair_edge_count s.P H (E H) B x y
      (Finset.mem_filter.mp hH).2.1 (hEH H) hx hy hne hint (hf H))
  have hb := (card_le_largestInducedTreeSize hh.1).trans s.bad.2.2.1
  simpa only [hh.2, hc] using hb

-- The two symmetric differences and the triple intersection account for
-- all of the weight used in the first/last-contact construction.
private theorem cohesion_component_count (s : Setup G) (a w u : V)
    (hm : Disjoint (mask G s.P w) (mask G s.P u)) (H : Finset V) (hH : H ∈ s.Hs) :
    2 * (if H ∈ s.support a then weight G H else 0) +
      (if H ∈ s.support w ∪ s.support u then weight G H else 0) +
      (if H ∈ s.common w u \ s.support a then weight G H else 0) ≤
    pairNumber G H (mask G H a) (mask G H w) +
      pairNumber G H (mask G H a) (mask G H u) +
      2 * (if H ∈ s.support a ∩ (s.support w ∪ s.support u) then weight G H else 0) := by
  have hc := (Finset.mem_filter.mp hH).2.2.1
  have nonempty (x : V) (hx : H ∈ s.support x) := (Finset.mem_filter.mp hx).2
  have empty (x : V) (hx : H ∉ s.support x) : mask G H x = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    exact fun hn => hx (Finset.mem_filter.mpr ⟨hH, hn⟩)
  have side (x y : V) (hx : H ∈ s.support x) (hy : H ∉ s.support y) :
      weight G H ≤ pairNumber G H (mask G H x) (mask G H y) := by
    obtain ⟨E, hEH, hf, he⟩ := forest_maximum (G := G) H (mask G H x)
    have hp : PairForest G (mask G H x) (mask G H y) E := by
      refine ⟨hf.1, ?_⟩
      intro K hK
      simpa only [empty y hy, Finset.inter_empty, Finset.card_empty, Nat.add_zero] using hf.2 K hK
    exact (component_attachment H _ hc (nonempty x hx) (Finset.filter_subset _ _)).trans
      (he ▸ Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEH, hp⟩))
  have symm (x y : V) : pairNumber G H (mask G H x) (mask G H y) =
      pairNumber G H (mask G H y) (mask G H x) := by
    unfold pairNumber
    congr 2
    ext E
    simp only [Finset.mem_filter, PairForest]
    constructor <;> rintro ⟨ha, hh⟩ <;>
      exact ⟨ha, fun K hK => by simpa only [Nat.add_comm] using hh K hK⟩
  have rev (x y : V) (hx : H ∉ s.support x) (hy : H ∈ s.support y) :
      weight G H ≤ pairNumber G H (mask G H x) (mask G H y) := by
    rw [symm]; exact side y x hy hx
  by_cases ha : H ∈ s.support a <;> by_cases hw : H ∈ s.support w <;>
    by_cases hu : H ∈ s.support u
  · have hs := splitting_pair_forests H (mask G H a) (mask G H w) (mask G H u)
      hc (nonempty a ha) (nonempty w hw) (nonempty u hu)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (hm.mono (fun v hv => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hH).2.1 (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩)
        (fun v hv => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hH).2.1 (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩))
    simp only [Setup.common, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union,
      ha, hw, hu, and_self, or_self, not_true_eq_false, and_false, if_true, if_false]
    omega
  all_goals
    have h₁ := side a w
    have h₂ := side a u
    have h₃ := rev a w
    have h₄ := rev a u
    simp_all [Setup.common] <;> omega


private theorem cohesion_two_backbones (s : Setup G) (a w u : V)
    (B₁ B₂ : Finset V) (hB₁ : TreeOn G B₁) (hB₂ : TreeOn G B₂)
    (ha₁ : a ∈ B₁) (hw : w ∈ B₁) (ha₂ : a ∈ B₂) (hu : u ∈ B₂)
    (hne₁ : a ≠ w) (hne₂ : a ≠ u)
    (hd₁ : Disjoint B₁ s.P) (hd₂ : Disjoint B₂ s.P)
    (hi₁ : Anticomplete G (B₁ \ {a, w}) s.P)
    (hi₂ : Anticomplete G (B₂ \ {a, u}) s.P)
    (hm : Disjoint (mask G s.P w) (mask G s.P u))
    (hwa : s.wt (s.support a) = 4) :
    2 + s.wt (s.support w ∪ s.support u) + s.wt (s.common w u \ s.support a) ≤
      2 * s.wt (s.support a ∩ (s.support w ∪ s.support u)) := by
  have h₁ := split_pair_backbone_budget s B₁ a w hB₁ ha₁ hw hne₁ hd₁ hi₁
  have h₂ := split_pair_backbone_budget s B₂ a u hB₂ ha₂ hu hne₂ hd₂ hi₂
  have hc₁ : 2 ≤ B₁.card := by
    have hh := Finset.card_le_card (Finset.insert_subset ha₁ (Finset.singleton_subset_iff.mpr hw))
    simpa [hne₁] using hh
  have hc₂ : 2 ≤ B₂.card := by
    have hh := Finset.card_le_card (Finset.insert_subset ha₂ (Finset.singleton_subset_iff.mpr hu))
    simpa [hne₂] using hh
  have hsum := Finset.sum_le_sum (fun H hH => cohesion_component_count s a w u hm H hH)
  have count (A : Finset (Finset V)) (hA : A ⊆ s.Hs) :
      (∑ H ∈ s.Hs, if H ∈ A then weight G H else 0) = s.wt A := by
    rw [← Finset.sum_filter]
    congr 1
    ext H
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩
  have hs (x : V) : s.support x ⊆ s.Hs := Finset.filter_subset _ _
  have hwu : s.support w ∪ s.support u ⊆ s.Hs := Finset.union_subset (hs w) (hs u)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [count _ (hs a), count _ hwu,
    count (s.common w u \ s.support a) (Finset.sdiff_subset.trans (Finset.inter_subset_left.trans (hs w))),
    count _ (Finset.inter_subset_left.trans (hs a)), hwa] at hsum
  omega

-- A contact before the last portal gives a two-root induced backbone
-- avoiding that portal. Choosing an induced tree replaces the explicit
-- first-contact prefix while retaining all needed attachment properties.
private theorem contact_backbone (P : Finset V) (R : List V) (a w u : V)
    (hR : PathList G R) (he : Ends R w u) (hne : w ≠ u)
    (ha : a ∉ P ∪ R.toFinset) (hd : Disjoint R.toFinset P)
    (hi : Anticomplete G (R.toFinset \ {w, u}) P)
    (hv : ∃ v ∈ R, v ≠ u ∧ G.Adj a v) :
    ∃ B, TreeOn G B ∧ a ∈ B ∧ w ∈ B ∧ Disjoint B P ∧
      Anticomplete G (B \ {a, w}) P := by
  have hwu : w ∈ R.dropLast := List.mem_dropLast_of_mem_of_ne_getLast?
    (List.mem_of_mem_head? he.1) (by simpa [he.2] using hne)
  have hlast : u ∉ R.dropLast := by
    have heq : R.dropLast ++ [u] = R := List.dropLast_append_getLast? u he.2
    have hn := hR.2.1
    rw [← heq, List.nodup_append] at hn
    exact fun hu => hn.2.2 u hu u (by simp) rfl
  have hpath : PathList G R.dropLast :=
    ⟨List.ne_nil_of_mem hwu, hR.2.1.sublist (List.dropLast_sublist R), hR.2.2.dropLast⟩
  obtain ⟨v, hvR, hvu, hav⟩ := hv
  have hv' : v ∈ R.dropLast := List.mem_dropLast_of_mem_of_ne_getLast? hvR
    (by simpa [he.2] using hvu)
  have hc := connected_induce_union (singleton_tree (G := G) a).connected.preconnected
    (path_connected hpath).preconnected (by simp : a ∈ ({a} : Finset V))
    (List.mem_toFinset.mpr hv') hav
  have hc' : ConnectedOn G (insert a R.dropLast.toFinset) := by
    have eq : (({a} : Finset V) : Set V) ∪ (R.dropLast.toFinset : Set V) =
        ((insert a R.dropLast.toFinset : Finset V) : Set V) := by ext x; simp
    rw [eq] at hc
    exact hc
  obtain ⟨B, hsub, haB, hwB, hB⟩ := tree_in_connected _ hc' a w (by simp) (by simp [hwu])
  have hBP : Disjoint B P := by
    apply Finset.disjoint_left.mpr
    intro x hx hxP
    rcases Finset.mem_insert.mp (hsub hx) with rfl | hx
    · exact ha (Finset.mem_union_left _ hxP)
    · exact Finset.disjoint_left.mp hd
        (List.mem_toFinset.mpr (List.mem_of_mem_dropLast (List.mem_toFinset.mp hx))) hxP
  refine ⟨B, hB, haB, hwB, hBP, hBP.mono_left Finset.sdiff_subset, ?_⟩
  intro x hx p hp
  have hxa : x ≠ a := by
    intro hh; exact (Finset.mem_sdiff.mp hx).2 (by simp [hh])
  have hxw : x ≠ w := by
    intro hh; exact (Finset.mem_sdiff.mp hx).2 (by simp [hh])
  have hxL := (Finset.mem_insert.mp (hsub (Finset.mem_sdiff.mp hx).1)).resolve_left hxa
  have hxu : x ≠ u := fun hh => hlast (hh ▸ List.mem_toFinset.mp hxL)
  exact hi.2 x (by simp [List.mem_of_mem_dropLast (List.mem_toFinset.mp hxL), hxw, hxu]) p hp

private theorem cohesion_many_contacts (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t)
    (w u : V) (R : List V) (hR : s.ShortestPortalPath t w u R)
    (a : V) (ha : a ∉ s.P ∪ R.toFinset) (hwa : s.wt (s.support a) = 4)
    (hmany : 2 ≤ (mask G R.toFinset a).card) :
    5 - s.deficit t ≤ 2 * (s.wt (s.support a ∩ s.intervalSupport t) : ℤ) := by
  obtain ⟨hp, _, _, hne, hsup⟩ := portal_data s t ht w u hR.1
  have hd : Disjoint R.toFinset s.P := by
    apply Finset.disjoint_left.mpr
    intro x hx hxP
    exact (Finset.mem_sdiff.mp (interval_subset s t ht.1 (hR.2.2.2.1 hx))).2 hxP
  have hi : Anticomplete G (R.toFinset \ {w, u}) s.P := by
    refine ⟨hd.mono_left Finset.sdiff_subset, ?_⟩
    intro x hx p hpP
    exact (interval_rigidity s).2.1 t ht.1 x
      (by simpa [hp] using (Finset.mem_sdiff.mpr
        ⟨hR.2.2.2.1 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩)) p hpP
  have contact (x : V) : ∃ v ∈ R, v ≠ x ∧ G.Adj a v := by
    by_contra hn
    have hsub : mask G R.toFinset a ⊆ {x} := by
      intro v hv
      obtain ⟨hvR, hav⟩ := Finset.mem_filter.mp hv
      simp only [Finset.mem_singleton]
      by_contra hne
      exact hn ⟨v, List.mem_toFinset.mp hvR, hne, hav⟩
    have hh := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hh
    omega
  obtain ⟨B₁, hb₁, ha₁, hw₁, hd₁, hi₁⟩ := contact_backbone s.P R a w u hR.2.1
    hR.2.2.1 hne ha hd hi (contact u)
  have her : Ends R.reverse u w := by
    simpa only [Ends, List.head?_reverse, List.getLast?_reverse] using hR.2.2.1.symm
  obtain ⟨B₂, hb₂, ha₂, hu₂, hd₂, hi₂⟩ := contact_backbone s.P R.reverse a u w
    (reverse_pathList hR.2.1) her hne.symm (by simpa using ha) (by simpa using hd)
    (by simpa only [List.toFinset_reverse, Finset.pair_comm] using hi)
    (by simpa using contact w)
  have hneaw : a ≠ w := fun hh => ha (Finset.mem_union_right _
    (hh ▸ List.mem_toFinset.mpr (List.mem_of_mem_head? hR.2.2.1.1)))
  have hneau : a ≠ u := fun hh => ha (Finset.mem_union_right _
    (hh ▸ List.mem_toFinset.mpr (List.mem_of_mem_getLast? hR.2.2.1.2)))
  have hh := cohesion_two_backbones s a w u B₁ B₂ hb₁ hb₂ ha₁ hw₁ ha₂ hu₂ hneaw hneau
    hd₁ hd₂ hi₁ hi₂ ((interval_rigidity s).2.2.1 t ht w u hR.1) hwa
  unfold Setup.deficit
  rw [hsup]
  omega

private theorem unique_incidence_budget (s : Setup G) (B : Finset V) (A : Finset (Finset V))
    (hB : TreeOn G B) (hA : A ⊆ s.Hs) (hd : ∀ H ∈ A, Disjoint B H)
    (hhit : ∀ H ∈ A, ∃ v ∈ H, ∃ b ∈ B, G.Adj v b)
    (huniq : ∀ H ∈ A, ∀ v ∈ H, ∀ b ∈ B, ∀ c ∈ B, G.Adj v b → G.Adj v c → b = c) :
    B.card + s.wt A ≤ 5 := by
  let M := fun (H : Finset V) => H.filter (fun v => ∃ b ∈ B, G.Adj v b)
  let E := fun H => optimalForest G H (M H)
  have hs H := optimalForest_spec (G := G) H (M H)
  have hv : ∀ H ∈ A, weight G H ≤ (E H).card := by
    intro H hH
    rw [(hs H).2.2]
    exact component_attachment H (M H) (Finset.mem_filter.mp (hA hH)).2.2.1
      (by obtain ⟨v, hv, hb⟩ := hhit H hH; exact ⟨v, Finset.mem_filter.mpr ⟨hv, hb⟩⟩)
      (Finset.filter_subset _ _)
  have hedge : ∀ H ∈ A, ∀ K ∈ components G (E H),
      ((K.product B).filter fun xy => G.Adj xy.1 xy.2).card = 1 := by
    intro H hH K hK
    have hKH := ((Finset.mem_filter.mp hK).2.1).trans (hs H).1
    rw [← (hs H).2.1.2 K hK]
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hv, hb⟩ := Finset.mem_product.mp hp
      exact Finset.mem_inter.mpr ⟨hv, Finset.mem_filter.mpr ⟨hKH hv, p.2, hb, he⟩⟩
    · intro p hp q hq heq
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq, he'⟩ := Finset.mem_filter.mp hq
      obtain ⟨hv, hb⟩ := Finset.mem_product.mp hp
      obtain ⟨_, hc⟩ := Finset.mem_product.mp hq
      exact Prod.ext heq (huniq H hH p.1 (hKH hv) p.2 hb q.2 hc he (heq.symm ▸ he'))
    · intro v hv
      obtain ⟨hvK, hvM⟩ := Finset.mem_inter.mp hv
      obtain ⟨b, hb, he⟩ := (Finset.mem_filter.mp hvM).2
      exact ⟨(v,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvK,hb⟩, he⟩, rfl⟩
  have hh := indexed_attachment_local s.P B A E hA hB
    (fun H hH => (hd H hH).mono_right (hs H).1)
    (fun H _ => (hs H).1) (fun H _ => (hs H).2.1.1) hedge
  have hb := (card_le_largestInducedTreeSize hh.1).trans s.bad.2.2.1
  rw [hh.2] at hb
  exact (Nat.add_le_add_left (Finset.sum_le_sum hv) _).trans hb

private theorem cohesion_exclusive_backbone (s : Setup G) (a w u : V) (B : Finset V)
    (hB : TreeOn G B) (ha : a ∈ B) (hw : w ∈ B) (hu : u ∈ B)
    (hthree : 3 ≤ B.card) (hwa : s.wt (s.support a) = 4)
    (hm : Disjoint (mask G s.P w) (mask G s.P u))
    (hd : ∀ H ∈ (s.support a \ (s.support w ∪ s.support u)) ∪
        ((s.support w ∪ s.support u) \ s.support a), Disjoint B H)
    (hi : ∀ H ∈ (s.support a \ (s.support w ∪ s.support u)) ∪
        ((s.support w ∪ s.support u) \ s.support a), ∀ b ∈ B,
        b ≠ a → b ≠ w → b ≠ u → ∀ v ∈ H, ¬ G.Adj b v) :
    2 + s.wt (s.support w ∪ s.support u) ≤
      2 * s.wt (s.support a ∩ (s.support w ∪ s.support u)) := by
  let A := (s.support a \ (s.support w ∪ s.support u)) ∪
      ((s.support w ∪ s.support u) \ s.support a)
  have hs (x : V) : s.support x ⊆ s.Hs := Finset.filter_subset _ _
  have hA : A ⊆ s.Hs := Finset.union_subset (Finset.sdiff_subset.trans (hs a))
    (Finset.sdiff_subset.trans (Finset.union_subset (hs w) (hs u)))
  have hhit : ∀ H ∈ A, ∃ v ∈ H, ∃ b ∈ B, G.Adj v b := by
    intro H hH
    rcases Finset.mem_union.mp hH with hH | hH
    · obtain ⟨v, hv⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hH).1).2
      exact ⟨v, (Finset.mem_filter.mp hv).1, a, ha, (Finset.mem_filter.mp hv).2.symm⟩
    · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hH).1 with hH | hH
      · obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hH).2
        exact ⟨v, (Finset.mem_filter.mp hv).1, w, hw, (Finset.mem_filter.mp hv).2.symm⟩
      · obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hH).2
        exact ⟨v, (Finset.mem_filter.mp hv).1, u, hu, (Finset.mem_filter.mp hv).2.symm⟩
  have hh := unique_incidence_budget s B A hB hA hd hhit (by
    intro H hH v hv b hb c hc hvb hvc
    have root (b : V) (hb : b ∈ B) (he : G.Adj v b) : b = a ∨ b = w ∨ b = u := by
      by_contra hn
      simp only [not_or] at hn
      exact hi H hH b hb hn.1 hn.2.1 hn.2.2 v hv he.symm
    have mem (x : V) (he : G.Adj v x) : H ∈ s.support x :=
      Finset.mem_filter.mpr ⟨hA hH, v, Finset.mem_filter.mpr ⟨hv, he.symm⟩⟩
    have noaw : ¬ (G.Adj v a ∧ (G.Adj v w ∨ G.Adj v u)) := by
      rintro ⟨hva, hvs⟩
      have hHw : H ∈ s.support w ∪ s.support u := hvs.elim
        (fun he => Finset.mem_union_left _ (mem w he))
        (fun he => Finset.mem_union_right _ (mem u he))
      rcases Finset.mem_union.mp hH with hH | hH
      · exact (Finset.mem_sdiff.mp hH).2 hHw
      · exact (Finset.mem_sdiff.mp hH).2 (mem a hva)
    have nowu : ¬ (G.Adj v w ∧ G.Adj v u) := by
      rintro ⟨hvw, hvu⟩
      have hvP := (Finset.mem_filter.mp (hA hH)).2.1 hv
      exact Finset.disjoint_left.mp hm (Finset.mem_filter.mpr ⟨hvP, hvw.symm⟩)
        (Finset.mem_filter.mpr ⟨hvP, hvu.symm⟩)
    rcases root b hb hvb with rfl | rfl | rfl <;>
      rcases root c hc hvc with rfl | rfl | rfl <;> first | rfl | tauto)
  have hsplit : s.wt A + 2 * s.wt (s.support a ∩ (s.support w ∪ s.support u)) =
      s.wt (s.support a) + s.wt (s.support w ∪ s.support u) := by
    have hdis : Disjoint (s.support a \ (s.support w ∪ s.support u))
        ((s.support w ∪ s.support u) \ s.support a) := by
      apply Finset.disjoint_left.mpr
      intro H h₁ h₂
      exact (Finset.mem_sdiff.mp h₂).2 (Finset.mem_sdiff.mp h₁).1
    have eq₁ := Finset.sum_sdiff (f := weight G) (s₂ := s.support a)
      (s₁ := s.support a ∩ (s.support w ∪ s.support u)) Finset.inter_subset_left
    have eq₂ := Finset.sum_sdiff (f := weight G) (s₂ := s.support w ∪ s.support u)
      (s₁ := s.support a ∩ (s.support w ∪ s.support u)) Finset.inter_subset_right
    simp only [Setup.wt, A, Finset.sum_union hdis]
    have e₁ : s.support a \ (s.support a ∩ (s.support w ∪ s.support u)) =
        s.support a \ (s.support w ∪ s.support u) := by ext H; simp
    have e₂ : (s.support w ∪ s.support u) \ (s.support a ∩ (s.support w ∪ s.support u)) =
        (s.support w ∪ s.support u) \ s.support a := by ext H; simp
    rw [e₁] at eq₁
    rw [e₂] at eq₂
    omega
  omega

private theorem shortest_portal_tree (s : Setup G) (t : ℕ × ℕ) (w u : V) (R : List V)
    (hR : s.ShortestPortalPath t w u R) : TreeOn G R.toFinset := by
  have hw : w ∈ R.toFinset := List.mem_toFinset.mpr (List.mem_of_mem_head? hR.2.2.1.1)
  have hu : u ∈ R.toFinset := List.mem_toFinset.mpr (List.mem_of_mem_getLast? hR.2.2.1.2)
  obtain ⟨B, hBR, hwB, huB, hB⟩ := tree_in_connected _ (path_connected hR.2.1) w u hw hu
  obtain ⟨p, hp⟩ := hB.connected.exists_isPath ⟨w, hwB⟩ ⟨u, huB⟩
  let q : G.Walk w u := p.map (SimpleGraph.Embedding.induce (G := G) (B : Set V)).toHom
  have hq : q.IsPath := hp.map (by intro x y he; exact Subtype.ext he)
  have hpath : PathList G q.support := ⟨q.support_ne_nil, hq.support_nodup, q.isChain_adj_support⟩
  have he : Ends q.support w u := by
    constructor <;> simp [Ends, List.head?_eq_some_head, List.getLast?_eq_some_getLast]
  have hqB : q.support.toFinset ⊆ B := by
    intro x hx
    have heqs : q.support = p.support.map Subtype.val :=
      Walk.support_map (SimpleGraph.Embedding.induce (G := G) (B : Set V)).toHom p
    have hx' : x ∈ p.support.map Subtype.val := heqs ▸ List.mem_toFinset.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx'
    exact v.property
  have hlen := hR.2.2.2.2 q.support hpath he (hqB.trans (hBR.trans hR.2.2.2.1))
  have hcard := Finset.card_le_card hqB
  rw [List.toFinset_card_of_nodup hq.support_nodup] at hcard
  have hEq : B = R.toFinset := Finset.eq_of_subset_of_card_le hBR (by
    rw [List.toFinset_card_of_nodup hR.2.1.2.1]; omega)
  exact hEq ▸ hB

private theorem cohesion_few_contacts (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t)
    (w u : V) (R : List V) (hR : s.ShortestPortalPath t w u R)
    (a : V) (ha : a ∉ s.P ∪ R.toFinset) (hwa : s.wt (s.support a) = 4)
    (hfew : (mask G R.toFinset a).card ≤ 1)
    (hmeet : (s.support a ∩ s.intervalSupport t).Nonempty ∨ (mask G R.toFinset a).Nonempty) :
    5 - s.deficit t ≤ 2 * (s.wt (s.support a ∩ s.intervalSupport t) : ℤ) := by
  obtain ⟨hp, hwP, huP, hne, hsup⟩ := portal_data s t ht w u hR.1
  have htree := shortest_portal_tree s t w u R hR
  have hw : w ∈ R.toFinset := List.mem_toFinset.mpr (List.mem_of_mem_head? hR.2.2.1.1)
  have hu : u ∈ R.toFinset := List.mem_toFinset.mpr (List.mem_of_mem_getLast? hR.2.2.1.2)
  have haP : a ∉ s.P := fun hh => ha (Finset.mem_union_left _ hh)
  have haR : a ∉ R.toFinset := fun hh => ha (Finset.mem_union_right _ hh)
  have hdR : Disjoint R.toFinset s.P := by
    apply Finset.disjoint_left.mpr
    intro x hx hxP
    exact (Finset.mem_sdiff.mp (interval_subset s t ht.1 (hR.2.2.2.1 hx))).2 hxP
  have hiR : ∀ b ∈ R.toFinset, b ≠ w → b ≠ u → ∀ v ∈ s.P, ¬ G.Adj b v := by
    intro b hb hbw hbu v hv
    exact (interval_rigidity s).2.1 t ht.1 b
      (by simpa [hp, hbw, hbu] using hR.2.2.2.1 hb) v hv
  have hm := (interval_rigidity s).2.2.1 t ht w u hR.1
  let A := (s.support a \ (s.support w ∪ s.support u)) ∪
      ((s.support w ∪ s.support u) \ s.support a)
  have hA : A ⊆ s.Hs := by
    intro H hH
    rcases Finset.mem_union.mp hH with hH | hH
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hH).1).1
    · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hH).1 with hH | hH <;>
        exact (Finset.mem_filter.mp hH).1
  -- X is empty for a direct contact; otherwise it is the omitted shared
  -- component carrying the shortest bridge in the paper's first case.
  have hX : ∃ X : Finset V, X ⊆ s.P ∧
      (∀ H ∈ A, Anticomplete G X H) ∧ ConnectedOn G (insert a (X ∪ R.toFinset)) := by
    by_cases hc : (mask G R.toFinset a).Nonempty
    · obtain ⟨v, hv⟩ := hc
      have hh := connected_induce_union (singleton_tree (G := G) a).connected.preconnected
        htree.connected.preconnected (by simp : a ∈ ({a} : Finset V))
        (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
      have heq : (({a} : Finset V) : Set V) ∪ (R.toFinset : Set V) =
          ((insert a (∅ ∪ R.toFinset) : Finset V) : Set V) := by ext x; simp
      rw [heq] at hh
      exact ⟨∅, Finset.empty_subset _, by intro H hH; exact ⟨by simp, by simp⟩, hh⟩
    · obtain ⟨X, hX⟩ := hmeet.resolve_right hc
      obtain ⟨hXa, hXs⟩ := Finset.mem_inter.mp hX
      have hXX := (Finset.mem_filter.mp hXa).1
      have hXP := (Finset.mem_filter.mp hXX).2.1
      have hxc := (Finset.mem_filter.mp hXX).2.2.1
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hXa).2
      have hit : ∃ z ∈ X, ∃ b ∈ R.toFinset, G.Adj z b := by
        rw [hsup] at hXs
        rcases Finset.mem_union.mp hXs with hx | hx
        · obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hx).2
          exact ⟨z, (Finset.mem_filter.mp hz).1, w, hw, (Finset.mem_filter.mp hz).2.symm⟩
        · obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hx).2
          exact ⟨z, (Finset.mem_filter.mp hz).1, u, hu, (Finset.mem_filter.mp hz).2.symm⟩
      obtain ⟨z, hz, b, hb, hzb⟩ := hit
      have hh := connected_induce_union hxc.preconnected htree.connected.preconnected hz hb hzb
      have hh' : ConnectedOn G (X ∪ R.toFinset) := by
        have heq : (X : Set V) ∪ (R.toFinset : Set V) =
            ((X ∪ R.toFinset : Finset V) : Set V) := by ext x; simp
        rw [heq] at hh
        exact hh
      have htot := connected_induce_union (singleton_tree (G := G) a).connected.preconnected
        hh'.preconnected (by simp : a ∈ ({a} : Finset V))
        (Finset.mem_union_left _ (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2
      have heq : (({a} : Finset V) : Set V) ∪ ((X ∪ R.toFinset : Finset V) : Set V) =
          ((insert a (X ∪ R.toFinset) : Finset V) : Set V) := by ext x; simp
      rw [heq] at htot
      refine ⟨X, hXP, ?_, htot⟩
      intro H hH
      apply budget_components_anticomplete hXX (hA hH)
      intro he; subst H
      rcases Finset.mem_union.mp hH with hH | hH
      · exact (Finset.mem_sdiff.mp hH).2 (hsup ▸ hXs)
      · exact (Finset.mem_sdiff.mp hH).2 hXa
  obtain ⟨X, hXP, hXanti, hconn⟩ := hX
  obtain ⟨B, hBsub, r, hr, hB, hBR, hmark, hhit, hlast⟩ := shortest_tree_bridge hconn
    (Finset.singleton_nonempty a) (by simp : ({a} : Finset V) ⊆ insert a (X ∪ R.toFinset))
    (by intro x hx; simp [hx] : R.toFinset ⊆ insert a (X ∪ R.toFinset)) htree
    (by simpa using haR : Disjoint ({a} : Finset V) R.toFinset)
  have haB : a ∈ B := by
    by_contra hn
    have he : B ∩ {a} = ∅ := by simp [hn]
    rw [he] at hmark
    simp at hmark
  have hBX (b : V) (hb : b ∈ B) : b = a ∨ b ∈ X := by
    rcases Finset.mem_insert.mp (hBsub hb) with hh | hh
    · exact Or.inl hh
    · exact Or.inr ((Finset.mem_union.mp hh).resolve_right
        (fun hh => Finset.disjoint_left.mp hBR hb hh))
  have unique (v : V) (hv : v ∈ B) (b c : V) (hb : b ∈ R.toFinset)
      (hc : c ∈ R.toFinset) (hvb : G.Adj v b) (hvc : G.Adj v c) : b = c := by
    rcases hBX v hv with rfl | hvX
    · exact Finset.card_le_one.mp hfew b (Finset.mem_filter.mpr ⟨hb,hvb⟩)
        c (Finset.mem_filter.mpr ⟨hc,hvc⟩)
    · have hvP := hXP hvX
      have portal (b : V) (hb : b ∈ R.toFinset) (hvb : G.Adj v b) : b = w ∨ b = u := by
        by_contra hn
        exact hiR b hb (not_or.mp hn).1 (not_or.mp hn).2 v hvP hvb.symm
      rcases portal b hb hvb with rfl | rfl <;> rcases portal c hc hvc with rfl | rfl
      · rfl
      · exact (Finset.disjoint_left.mp hm (Finset.mem_filter.mpr ⟨hvP,hvb.symm⟩)
          (Finset.mem_filter.mpr ⟨hvP,hvc.symm⟩)).elim
      · exact (Finset.disjoint_left.mp hm (Finset.mem_filter.mpr ⟨hvP,hvc.symm⟩)
          (Finset.mem_filter.mpr ⟨hvP,hvb.symm⟩)).elim
      · rfl
  obtain ⟨b, hb'⟩ := hhit
  obtain ⟨hb, hrb⟩ := Finset.mem_filter.mp hb'
  have hU : TreeOn G (R.toFinset ∪ B) := tree_union_unique_edge htree hB hBR.symm hr hb hrb
    (by intro v hv c hc hvc; have he := hlast v hv c hc hvc
        exact ⟨he, unique r hr c b hc hb (he ▸ hvc) hrb⟩)
  have hthree : 3 ≤ (R.toFinset ∪ B).card := by
    have hneaw : a ≠ w := fun he => haR (he ▸ hw)
    have hneau : a ≠ u := fun he => haR (he ▸ hu)
    have hh := Finset.card_le_card (show ({a,w,u} : Finset V) ⊆ R.toFinset ∪ B from by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [haB, hw, hu])
    simpa [hneaw, hneau, hne] using hh
  have hh := cohesion_exclusive_backbone s a w u (R.toFinset ∪ B) hU
    (Finset.mem_union_right _ haB) (Finset.mem_union_left _ hw) (Finset.mem_union_left _ hu)
    hthree hwa hm (by
      intro H hH
      apply Finset.disjoint_left.mpr
      intro v hv hvH
      have hvP := (Finset.mem_filter.mp (hA hH)).2.1 hvH
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.disjoint_left.mp hdR hv hvP
      · rcases hBX v hv with rfl | hv
        · exact haP hvP
        · exact Finset.disjoint_left.mp (hXanti H hH).1 hv hvH)
    (by
      intro H hH v hv hva hvw hvu z hz
      rcases Finset.mem_union.mp hv with hv | hv
      · exact hiR v hv hvw hvu z ((Finset.mem_filter.mp (hA hH)).2.1 hz)
      · exact (hXanti H hH).2 v ((hBX v hv).resolve_left hva) z hz)
  unfold Setup.deficit
  rw [hsup]
  omega

-- lem:f-cohesion(a), sec1_foundations.tex:475–484.
theorem support_overlap_interval (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t)
    (w u : V) (R : List V) (hR : s.ShortestPortalPath t w u R)
    (a : V) (ha : a ∉ s.P ∪ R.toFinset) (hwa : s.wt (s.support a) = 4) :
    (((s.support a ∩ s.intervalSupport t).Nonempty ∨ (mask G R.toFinset a).Nonempty) →
      5 - s.deficit t ≤ 2 * (s.wt (s.support a ∩ s.intervalSupport t) : ℤ)) ∧
    (¬ (s.support a ∩ s.intervalSupport t).Nonempty →
      ¬ (mask G R.toFinset a).Nonempty → (R.length : ℤ) + 1 ≤ s.deficit t) := by
  constructor
  · intro hmeet
    by_cases hmany : 2 ≤ (mask G R.toFinset a).card
    · exact cohesion_many_contacts s t ht w u R hR a ha hwa hmany
    · exact cohesion_few_contacts s t ht w u R hR a ha hwa (by omega) hmeet
  · intro hn hm
    exact (interval_root_separation_impossible s t ht w u R hR a ha hwa hn hm).elim

-- lem:f-full, sec1_foundations.tex:572–580, all conclusions.
theorem full_interval (s : Setup G) (t : ℕ × ℕ) (ht : s.full t)
    (w u : V) (he : Ends (s.interval t) w u) :
    G.Adj w u ∧
    (∀ v, v ∉ s.P ∪ {w, u} → mask G s.P v = ∅ → (G.Adj v w ↔ G.Adj v u)) := by
  obtain ⟨hp, hwP, huP, hne, hsup⟩ := portal_data s t ht.1 w u he
  obtain ⟨B, hBI, hwB, huB, hB, hbound⟩ := interval_backbone s t ht.1 w u he
  have hwt : s.wt (s.intervalSupport t) = 3 := by
    have hh := ht.2
    unfold Setup.deficit at hh
    omega
  have hBeq : B = {w, u} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hwB (Finset.singleton_subset_iff.mpr huB)
    · rw [hwt] at hbound
      simp only [Finset.card_insert_of_notMem (by simpa using hne : w ∉ ({u} : Finset V)), Finset.card_singleton]
      omega
  have hadj : G.Adj w u := by
    obtain ⟨p⟩ := hB.connected.preconnected ⟨w, hwB⟩ ⟨u, huB⟩
    cases p with
    | nil => exact (hne rfl).elim
    | @cons z a b he p =>
      have ha : a.val ∈ ({w, u} : Finset V) := (Finset.ext_iff.mp hBeq a.val).mp a.property
      rcases Finset.mem_insert.mp ha with ha | ha
      · exact (he.ne (Subtype.ext ha.symm)).elim
      · have ha' := Finset.mem_singleton.mp ha
        simpa only [SimpleGraph.induce_adj, ha'] using he
  refine ⟨hadj, ?_⟩
  have hint : Anticomplete G (B \ {w, u}) s.P := by simp [hBeq, Anticomplete]
  obtain ⟨T, hT, hBT, hTP, hcard, _⟩ := pair_tree s B w u hB hwB huB hwP huP hint
    ((interval_rigidity s).2.2.1 t ht.1 w u he)
  rw [← hsup, hwt, hBeq] at hcard
  have hc : 5 ≤ T.card := by simpa [hne] using hcard
  intro v hv hm
  have hvT : v ∉ T := by
    intro hvT
    have hh := hTP hvT
    rw [hBeq, Finset.union_comm] at hh
    exact hv hh
  have no_single : ∀ a ∈ B, G.Adj v a →
      (∀ b ∈ B, G.Adj v b → b = a) → False := by
    intro a ha hva huniq
    have htree := hT.induce_insert_of_unique_adj hvT (hBT ha) hva (by
      intro b hb hvb
      rcases Finset.mem_union.mp (hTP hb) with hb | hb
      · exact huniq b hb hvb
      · have hh : b ∈ mask G s.P v := Finset.mem_filter.mpr ⟨hb, hvb⟩
        rw [hm] at hh
        exact (Finset.notMem_empty _ hh).elim)
    have hh := (card_le_largestInducedTreeSize htree).trans s.bad.2.2.1
    rw [Finset.card_insert_of_notMem hvT] at hh
    omega
  constructor
  · intro hvw
    by_contra hvu
    apply no_single w hwB hvw
    intro b hb hvb
    rw [hBeq] at hb
    rcases Finset.mem_insert.mp hb with hb | hb
    · exact hb
    · exact (hvu (Finset.mem_singleton.mp hb ▸ hvb)).elim
  · intro hvu
    by_contra hvw
    apply no_single u huB hvu
    intro b hb hvb
    rw [hBeq] at hb
    rcases Finset.mem_insert.mp hb with hb | hb
    · exact (hvw (hb ▸ hvb)).elim
    · exact Finset.mem_singleton.mp hb

theorem saturated_root_no_free_neighbor (s : Setup G) (x : V) (hx : x ∉ s.P)
    (hf : s.F x = 4) : ∀ v, v ≠ x → v ∉ s.P → mask G s.P v = ∅ → ¬ G.Adj x v := by
  intro v hne hvP hm hxv
  obtain ⟨T, hT, hc, hxT, hsub⟩ := root_tree s x hx
  have hvT : v ∉ T := by
    intro hv
    rcases Finset.mem_insert.mp (hsub hv) with he | hp
    · exact hne he
    · exact hvP hp
  have htree := hT.induce_insert_of_unique_adj hvT hxT hxv.symm (by
    intro b hb hvb
    rcases Finset.mem_insert.mp (hsub hb) with he | hp
    · exact he
    · have hh : b ∈ mask G s.P v := Finset.mem_filter.mpr ⟨hp, hvb⟩
      rw [hm] at hh
      exact (Finset.notMem_empty _ hh).elim)
  have hle := (card_le_largestInducedTreeSize htree).trans s.bad.2.2.1
  rw [Finset.card_insert_of_notMem hvT, hc, hf] at hle
  omega

theorem interval_overlap_lower (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t)
    (w u : V) (R : List V) (hR : s.ShortestPortalPath t w u R)
    (a : V) (ha : a ∉ s.P ∪ R.toFinset) (hwa : s.wt (s.support a) = 4) :
    (s.deficit t = 0 → 3 ≤ s.wt (s.support a ∩ s.intervalSupport t)) ∧
    (s.deficit t = 1 ∨ s.deficit t = 2 → 2 ≤ s.wt (s.support a ∩ s.intervalSupport t)) := by
  have hne := (portal_data s t ht w u hR.1).2.2.2.1
  have hlen : 2 ≤ R.length := by
    have he := hR.2.2.1
    rcases R with _ | ⟨x, _ | ⟨y, L⟩⟩ <;> simp_all [Ends]
    exact hne (he.1.symm.trans he.2)
  have hco := support_overlap_interval s t ht w u R hR a ha hwa
  have hd := (interval_budget s t ht).2.2
  have hor : (s.support a ∩ s.intervalSupport t).Nonempty ∨
      (mask G R.toFinset a).Nonempty := by
    by_contra hn
    have hh := hco.2 (not_or.mp hn).1 (not_or.mp hn).2
    omega
  have hh := hco.1 hor
  constructor <;> intro he <;> omega

private theorem residual_free (s : Setup G) (D : Finset V) (hD : s.ResidualComponent D)
    (v : V) (hv : v ∈ D) : v ∉ s.P ∪ s.Sall ∧ mask G s.P v = ∅ := by
  have hvout := (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hD.1).2.1 hv)).2
  refine ⟨hvout, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro p hp
  obtain ⟨hpP, hvp⟩ := Finset.mem_filter.mp hp
  have hvb : v ∈ boundary G s.P := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun hvP => hvout (Finset.mem_union_left _ hvP), p, hpP, hvp⟩
  exact hvout ((endpoint_confinement s).2.2.2.1 hvb)

private theorem full_residual_masks (s : Setup G) (D : Finset V) (hD : s.ResidualComponent D)
    (t : ℕ × ℕ) (ht : s.full t) (w u : V) (he : Ends (s.interval t) w u)
    (hit : (mask G D w).Nonempty ∨ (mask G D u).Nonempty) :
    mask G D w = mask G D u ∧ (mask G D w).Nonempty := by
  have hp := (portal_data s t ht.1 w u he).1
  have hwS : w ∈ s.Sall := Finset.mem_biUnion.mpr ⟨t, ht.1.1, by simp [hp]⟩
  have huS : u ∈ s.Sall := Finset.mem_biUnion.mpr ⟨t, ht.1.1, by simp [hp]⟩
  have heq : mask G D w = mask G D u := by
    ext v
    simp only [mask, Finset.mem_filter]
    by_cases hv : v ∈ D
    · have hf := residual_free s D hD v hv
      have hvo : v ∉ s.P ∪ {w, u} := by
        intro hmem
        rcases Finset.mem_union.mp hmem with hmem | hmem
        · exact hf.1 (Finset.mem_union_left _ hmem)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hf.1 (Finset.mem_union_right _ hwS)
          · exact hf.1 (Finset.mem_union_right _ huS)
      have hh := (full_interval s t ht w u he).2 v hvo hf.2
      exact and_congr_right fun _ => ⟨fun h => (hh.mp h.symm).symm,
        fun h => (hh.mpr h.symm).symm⟩
    · simp [hv]
  exact ⟨heq, hit.elim id (fun h => heq ▸ h)⟩

-- The proper residual mask supplies the paper's two-vertex Z_x directly.
private theorem residual_proper_budget (s : Setup G) (D : Finset V)
    (hD : s.ResidualComponent D) (x : V) (hx : x ∉ s.P)
    (hxD : x ∉ D) (hn : (mask G D x).Nonempty) (hp : mask G D x ≠ D) :
    s.F x ≤ 2 := by
  obtain ⟨d₁, hd₁, d₂, hd₂, hd₂m, he⟩ := crossing_edge
    (Finset.mem_filter.mp hD.1).2.2.1 hn (Finset.filter_subset _ _) hp
  obtain ⟨hd₁D, hxd₁⟩ := Finset.mem_filter.mp hd₁
  have hf₁ := residual_free s D hD d₁ hd₁D
  have hf₂ := residual_free s D hD d₂ hd₂
  have hd₁x : d₁ ≠ x := fun e => hxD (e ▸ hd₁D)
  have hd₂x : d₂ ≠ x := fun e => hxD (e ▸ hd₂)
  have hxd₂ : ¬ G.Adj x d₂ := fun hh => hd₂m (Finset.mem_filter.mpr ⟨hd₂, hh⟩)
  obtain ⟨T, hT, hc, hxT, hTP⟩ := root_tree s x hx
  have miss (d : V) (hdx : d ≠ x) (hf : d ∉ s.P ∪ s.Sall ∧ mask G s.P d = ∅) :
      d ∉ T ∧ ∀ b ∈ T, G.Adj d b → b = x := by
    constructor
    · intro hd
      rcases Finset.mem_insert.mp (hTP hd) with he | he
      · exact hdx he
      · exact hf.1 (Finset.mem_union_left _ he)
    · intro b hb he
      rcases Finset.mem_insert.mp (hTP hb) with hb | hb
      · exact hb
      · have hm : b ∈ mask G s.P d := Finset.mem_filter.mpr ⟨hb, he⟩
        rw [hf.2] at hm
        exact (Finset.notMem_empty _ hm).elim
  have hm₁ := miss d₁ hd₁x hf₁
  have hm₂ := miss d₂ hd₂x hf₂
  have ht₁ := hT.induce_insert_of_unique_adj hm₁.1 hxT hxd₁.symm hm₁.2
  have hn₂ : d₂ ∉ insert d₁ T := by simp [he.ne.symm, hm₂.1]
  have ht₂ := ht₁.induce_insert_of_unique_adj hn₂ (Finset.mem_insert_self _ _) he.symm (by
    intro b hb hadj
    rcases Finset.mem_insert.mp hb with hb | hb
    · exact hb
    · exact (hxd₂ ((hm₂.2 b hb hadj) ▸ hadj.symm)).elim)
  have hbound := (card_le_largestInducedTreeSize ht₂).trans s.bad.2.2.1
  rw [Finset.card_insert_of_notMem hn₂, Finset.card_insert_of_notMem hm₁.1, hc] at hbound
  omega

private theorem factor_edge_cycle (F : TwoFactor G) {x y : V} (hxy : F.graph.Adj x y) :
    ∃ q : List V, CycleList F.graph q ∧ Ends q x y := by
  obtain ⟨p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp (F.reachable_delete_edge hxy)
  let r := p.toPath
  have hmiss : s(y, x) ∉ (r : F.graph.Walk x y).edges := by
    rw [Sym2.eq_swap]
    exact fun hh => hp (Walk.edges_toPath_subset_edges p hh)
  have hc := r.cons_isCycle hxy.symm hmiss
  refine ⟨(r : F.graph.Walk x y).support, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa only [Walk.length_cons, ← Walk.length_support] using hc.three_le_length
  · exact ⟨r.val.support_ne_nil, r.property.support_nodup, r.val.isChain_adj_support⟩
  · intro a b he
    have ha : a = x := by simpa [List.head?_eq_some_head] using he.1.symm
    have hb : b = y := by simpa [List.getLast?_eq_some_getLast] using he.2.symm
    simpa [ha, hb] using hxy.symm
  · exact ⟨by simp [List.head?_eq_some_head], by simp [List.getLast?_eq_some_getLast]⟩

private theorem minimum_factor_no_matching (F : TwoFactor G) (hmin : F.Minimum)
    {x v d c : V} (hxv : F.graph.Adj x v) (hdc : F.graph.Adj d c)
    (hsep : ¬ F.graph.Reachable x d) (hvd : G.Adj v d) (hcx : G.Adj c x) : False := by
  obtain ⟨a, ha, hea⟩ := factor_edge_cycle F hxv
  obtain ⟨b, hb, heb⟩ := factor_edge_cycle F hdc
  have hd : Disjoint a.toFinset b.toFinset := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzB
    have hxa := (factor_cycle_reachable_iff F ha (List.mem_of_mem_head? hea.1) z).mpr
      (List.mem_toFinset.mp hzA)
    have hdz := (factor_cycle_reachable_iff F hb (List.mem_of_mem_head? heb.1) z).mpr
      (List.mem_toFinset.mp hzB)
    exact hsep (hxa.trans hdz.symm)
  obtain ⟨F', hcount⟩ := two_cycle_merge F a b x v d c ha hb hea heb hd hvd hcx
  have hh := hmin F'
  omega

private theorem cycle_edge_mem {q : List V} {x y : V} (h : CycleEdge q x y) :
    x ∈ q ∧ y ∈ q := by
  rcases h with (h | h) | h | h
  · exact ⟨(List.of_mem_zip h).1, List.mem_of_mem_tail (List.of_mem_zip h).2⟩
  · exact ⟨List.mem_of_mem_tail (List.of_mem_zip h).2, (List.of_mem_zip h).1⟩
  · exact ⟨List.mem_of_mem_head? h.1, List.mem_of_mem_getLast? h.2⟩
  · exact ⟨List.mem_of_mem_getLast? h.2, List.mem_of_mem_head? h.1⟩

private theorem cover_path_cycle_disjoint (s : Setup G) {c : List V}
    (hc : c ∈ s.cover.cycles) : Disjoint s.Q₀.toFinset c.toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hh := (List.nodup_append.mp s.cover.partition).2.2
  exact hh x (List.mem_toFinset.mp hx) x
    (List.mem_flatten.mpr ⟨c, hc, List.mem_toFinset.mp hy⟩) rfl

private theorem factor_path_cycle_separate (s : Setup G) {c : List V}
    (hc : c ∈ s.cover.cycles) {x d : V} (hx : x ∈ s.Q₀) (hd : d ∈ c) :
    ¬ s.factor.graph.Reachable (some x) (some d) := by
  let A := none :: s.Q₀.map some
  have hdA : some d ∉ A := by
    simpa [A] using (fun hh : d ∈ s.Q₀ => Finset.disjoint_left.mp
      (cover_path_cycle_disjoint s hc) (List.mem_toFinset.mpr hh) (List.mem_toFinset.mpr hd))
  have closed : ∀ a ∈ A, ∀ b, s.factor.graph.Adj a b → b ∈ A := by
    intro a ha b hab
    rcases (s.factor_edges a b).mp hab with h | ⟨c', hc', h⟩
    · exact (cycle_edge_mem h).2
    · have hmem := (cycle_edge_mem h).1
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
      have hvQ : v ∈ s.Q₀ := by simpa [A] using ha
      exact (Finset.disjoint_left.mp (cover_path_cycle_disjoint s hc')
        (List.mem_toFinset.mpr hvQ) (List.mem_toFinset.mpr hv)).elim
  intro hr
  rw [reachable_iff_reflTransGen] at hr
  apply hdA
  generalize heq : some d = z at hr ⊢
  clear heq hdA hd hc
  induction hr with
  | refl => simpa [A] using hx
  | tail hr he ih => exact closed _ ih _ he

private theorem list_edge_chain (q : List V) : q.IsChain (ListEdge q) := by
  induction q with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L =>
      apply List.isChain_cons_cons.mpr
      refine ⟨Or.inl (by simp), ih.imp ?_⟩
      intro x y h
      rcases h with h | h
      · exact Or.inl (by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr h)
      · exact Or.inr (by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr h)

private theorem list_edge_some {q : List V} {x y : V} (h : ListEdge q x y) :
    ListEdge (q.map some) (some x) (some y) := by
  rcases h with h | h
  · exact Or.inl (by simpa only [← List.map_tail, List.zip_map] using
      (List.mem_map.mpr ⟨(x,y), h, rfl⟩ : (some x, some y) ∈ (q.zip q.tail).map (Prod.map some some)))
  · exact Or.inr (by simpa only [← List.map_tail, List.zip_map] using
      (List.mem_map.mpr ⟨(y,x), h, rfl⟩ : (some y, some x) ∈ (q.zip q.tail).map (Prod.map some some)))

private theorem list_edge_cons (a : V) {q : List V} {x y : V} (h : ListEdge q x y) :
    ListEdge (a :: q) x y := by
  cases q with
  | nil => simp [ListEdge] at h
  | cons b L =>
    rcases h with h | h
    · exact Or.inl (by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr h)
    · exact Or.inr (by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr h)

private theorem chain_neighbor {r : V → V → Prop} (hs : ∀ ⦃x y⦄, r x y → r y x)
    {q : List V} (hq : q.IsChain r) (hl : 2 ≤ q.length) {x : V} (hx : x ∈ q) :
    ∃ v ∈ q, r x v := by
  induction q with
  | nil => simp at hx
  | cons a L ih =>
    cases L with
    | nil => simp at hl
    | cons b L =>
      have hab := (List.isChain_cons_cons.mp hq).1
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, by simp, hab⟩
      by_cases he : x = b
      · exact ⟨a, by simp, he ▸ hs hab⟩
      have hlen : 2 ≤ (b :: L).length := by
        cases L with
        | nil => simp at hx; exact (he hx).elim
        | cons c L => simp
      obtain ⟨v, hv, he⟩ := ih hq.tail hlen hx
      exact ⟨v, List.mem_cons_of_mem _ hv, he⟩

private theorem interval_factor_neighbor (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t)
    {x : V} (hx : x ∈ (s.interval t)) :
    ∃ v ∈ s.interval t, s.factor.graph.Adj (some x) (some v) := by
  have hchain : s.Q₀.IsChain (fun x y => s.factor.graph.Adj (some x) (some y)) := by
    apply (list_edge_chain s.Q₀).imp
    intro x y he
    exact (s.factor_edges _ _).mpr (Or.inl (Or.inl (list_edge_cons none (list_edge_some he))))
  exact chain_neighbor (fun _ _ h => h.symm) ((hchain.drop t.1).take _) ht.2 hx

private theorem cover_cycle_factor_neighbor (s : Setup G) {c : List V}
    (hc : c ∈ s.cover.cycles) {x : V} (hx : x ∈ c) :
    ∃ v ∈ c, s.factor.graph.Adj (some x) (some v) := by
  have hchain : c.IsChain (fun x y => s.factor.graph.Adj (some x) (some y)) := by
    apply (list_edge_chain c).imp
    intro x y he
    exact (s.factor_edges _ _).mpr (Or.inr ⟨c, hc, Or.inl (list_edge_some he)⟩)
  exact chain_neighbor (fun _ _ h => h.symm) hchain (by have := (s.cover.cycles_valid c hc).1; omega) hx

private theorem full_mask_free_pair (s : Setup G) (D : Finset V) (hD : s.ResidualComponent D)
    (t : ℕ × ℕ) (ht : s.full t) (w u : V) (he : Ends (s.interval t) w u)
    (hmaskw : mask G D w = D) (hmasku : mask G D u = D)
    (x : V) (hx : x = w ∨ x = u) :
    ∃ v c : V, v ≠ c ∧ v ≠ x ∧ c ≠ x ∧
      v ∉ s.P ∧ c ∉ s.P ∧ mask G s.P v = ∅ ∧ mask G s.P c = ∅ ∧
      G.Adj x v ∧ G.Adj x c ∧ ¬ G.Adj v c := by
  have hp := (portal_data s t ht.1 w u he).1
  have hxi : x ∈ s.interval t := hx.elim
    (fun h => h ▸ List.mem_of_mem_head? he.1) (fun h => h ▸ List.mem_of_mem_getLast? he.2)
  have hxQ : x ∈ s.Q₀ := List.mem_toFinset.mp
    (Finset.mem_sdiff.mp (interval_subset s t ht.1.1 (List.mem_toFinset.mpr hxi))).1
  have hmask : mask G D x = D := hx.elim (fun h => h ▸ hmaskw) (fun h => h ▸ hmasku)
  have hit (a : V) (ha : a ∈ D) : G.Adj x a :=
    (Finset.mem_filter.mp (hmask.symm ▸ ha : a ∈ mask G D x)).2
  obtain ⟨c, hc, hcD⟩ := hD.2
  have hcne : c ≠ [] := (s.cover.cycles_valid c hc).2.1.1
  obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil c hcne
  obtain ⟨v, hv, hxv⟩ := interval_factor_neighbor s t ht.1 hxi
  have hvQ : v ∈ s.Q₀ := List.mem_toFinset.mp
    (Finset.mem_sdiff.mp (interval_subset s t ht.1.1 (List.mem_toFinset.mpr hv))).1
  have no_contact : ∀ d ∈ c, ¬ G.Adj v d := by
    intro d hd hvd
    obtain ⟨c', hc', hdc'⟩ := cover_cycle_factor_neighbor s hc hd
    exact minimum_factor_no_matching s.factor s.minimal hxv hdc'
      (factor_path_cycle_separate s hc hxQ hd) hvd (hit c' (hcD (List.mem_toFinset.mpr hc'))).symm
  have hvportal : v ∉ s.portals t := by
    intro h
    have hvD : G.Adj v c₀ := by
      have hm : mask G D v = D := by
        have hvwu : v = w ∨ v = u := by simpa [hp] using h
        exact hvwu.elim (fun e => e ▸ hmaskw) (fun e => e ▸ hmasku)
      exact (Finset.mem_filter.mp (hm.symm ▸ hcD (List.mem_toFinset.mpr hc₀))).2
    exact no_contact c₀ hc₀ hvD
  have hvP : v ∉ s.P :=
    (Finset.mem_sdiff.mp (interval_subset s t ht.1.1 (List.mem_toFinset.mpr hv))).2
  have hvfree : mask G s.P v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp'
    exact (interval_rigidity s).2.1 t ht.1.1 v
      (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv, hvportal⟩) p
      (Finset.mem_filter.mp hp').1 (Finset.mem_filter.mp hp').2
  have hcfree := residual_free s D hD c₀ (hcD (List.mem_toFinset.mpr hc₀))
  have hxvG : G.Adj x v := s.factor.subgraph hxv
  have hxcG := hit c₀ (hcD (List.mem_toFinset.mpr hc₀))
  refine ⟨v, c₀, ?_, hxvG.ne.symm, hxcG.ne.symm, hvP,
    fun hh => hcfree.1 (Finset.mem_union_left _ hh), hvfree, hcfree.2,
    hxvG, hxcG, no_contact c₀ hc₀⟩
  intro eq
  exact Finset.disjoint_left.mp (cover_path_cycle_disjoint s hc)
    (List.mem_toFinset.mpr hvQ) (List.mem_toFinset.mpr (eq.symm ▸ hc₀))

private theorem two_free_leaves_budget (s : Setup G) (x v c : V) (hx : x ∉ s.P)
    (hvc : v ≠ c) (hvx : v ≠ x) (hcx : c ≠ x) (hvP : v ∉ s.P) (hcP : c ∉ s.P)
    (hvm : mask G s.P v = ∅) (hcm : mask G s.P c = ∅)
    (hxv : G.Adj x v) (hxc : G.Adj x c) (hn : ¬ G.Adj v c) : s.F x ≤ 2 := by
  obtain ⟨T, hT, hcard, hxT, hsub⟩ := root_tree s x hx
  have miss (d : V) (hdx : d ≠ x) (hdP : d ∉ s.P) (hm : mask G s.P d = ∅) :
      d ∉ T ∧ ∀ b ∈ T, G.Adj d b → b = x := by
    constructor
    · intro hd
      exact (Finset.mem_insert.mp (hsub hd)).elim hdx hdP
    · intro b hb he
      rcases Finset.mem_insert.mp (hsub hb) with hb | hb
      · exact hb
      · have hh : b ∈ mask G s.P d := Finset.mem_filter.mpr ⟨hb, he⟩
        rw [hm] at hh
        exact (Finset.notMem_empty _ hh).elim
  have hv := miss v hvx hvP hvm
  have hc := miss c hcx hcP hcm
  have ht := hT.induce_insert_of_unique_adj hv.1 hxT hxv.symm hv.2
  have hc' : c ∉ insert v T := by simp [hvc.symm, hc.1]
  have ht' := ht.induce_insert_of_unique_adj hc' (Finset.mem_insert_of_mem hxT) hxc.symm (by
    intro b hb he
    rcases Finset.mem_insert.mp hb with hb | hb
    · exact (hn (hb ▸ he.symm)).elim
    · exact hc.2 b hb he)
  have hh := (card_le_largestInducedTreeSize ht').trans s.bad.2.2.1
  rw [Finset.card_insert_of_notMem hc', Finset.card_insert_of_notMem hv.1, hcard] at hh
  omega

-- lem:f-z2, sec1_foundations.tex:596–600.
theorem full_residual_interval (s : Setup G) (D : Finset V) (hD : s.ResidualComponent D)
    (t : ℕ × ℕ) (ht : s.full t) (w u : V) (he : Ends (s.interval t) w u)
    (hit : (mask G D w).Nonempty ∨ (mask G D u).Nonempty) :
    mask G D w = mask G D u ∧ (mask G D w).Nonempty ∧ s.F w ≤ 2 ∧ s.F u ≤ 2 := by
  obtain ⟨heq, hn⟩ := full_residual_masks s D hD t ht w u he hit
  refine ⟨heq, hn, ?_⟩
  have portals := portal_data s t ht.1 w u he
  have hxD (x : V) (hx : x ∈ s.portals t) : x ∉ D := by
    intro hxd
    exact (residual_free s D hD x hxd).1 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨t, ht.1.1, hx⟩))
  by_cases hp : mask G D w = D
  · have hu : mask G D u = D := heq.symm.trans hp
    have bound (x : V) (hx : x = w ∨ x = u) : s.F x ≤ 2 := by
      obtain ⟨v, c, hvc, hvx, hcx, hvP, hcP, hvm, hcm, hxv, hxc, hn⟩ :=
        full_mask_free_pair s D hD t ht w u he hp hu x hx
      have hxP : x ∉ s.P := hx.elim (fun h => h ▸ portals.2.1) (fun h => h ▸ portals.2.2.1)
      exact two_free_leaves_budget s x v c hxP hvc hvx hcx hvP hcP hvm hcm hxv hxc hn
    exact ⟨bound w (Or.inl rfl), bound u (Or.inr rfl)⟩
  · exact ⟨residual_proper_budget s D hD w portals.2.1
        (hxD w (by simp [portals.1])) hn hp,
      residual_proper_budget s D hD u portals.2.2.1
        (hxD u (by simp [portals.1])) (heq ▸ hn) (by rwa [← heq])⟩

private theorem portal_side_budget (s : Setup G) (w u : V)
    (hm : Disjoint (mask G s.P w) (mask G s.P u)) :
    s.wt (s.exclusive w u) + s.wt (s.common w u) +
      ((s.common w u).filter (Clique G)).card ≤ s.F w := by
  have hpoint : ∀ H ∈ s.support w,
      weight G H + (if H ∈ s.support u ∧ Clique G H then 1 else 0) ≤ attachment G H w := by
    intro H hH
    obtain ⟨hHH, hmask⟩ := Finset.mem_filter.mp hH
    have hcomp := (Finset.mem_filter.mp hHH).2
    have hbase := component_attachment H (mask G H w) hcomp.2.1 hmask
      (Finset.filter_subset _ _)
    by_cases hh : H ∈ s.support u ∧ Clique G H
    · obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hh.1).2
      obtain ⟨hvH, huv⟩ := Finset.mem_filter.mp hv
      have hproper : mask G H w ≠ H := by
        intro heq
        have hvw : v ∈ mask G H w := by rw [heq]; exact hvH
        exact Finset.disjoint_left.mp hm
          (Finset.mem_filter.mpr ⟨hcomp.1 hvH, (Finset.mem_filter.mp hvw).2⟩)
          (Finset.mem_filter.mpr ⟨hcomp.1 hvH, huv⟩)
      have hatt := clique_proper_mask H (mask G H w) hh.2 hmask
        (Finset.filter_subset _ _) hproper
      have hfull := (forest_value_one_iff H H hcomp.2.1 (component_nonempty hHH)
        (Finset.Subset.refl H)).mpr ⟨hh.2, rfl⟩
      have hwt := component_attachment H H hcomp.2.1 (component_nonempty hHH)
        (Finset.Subset.refl H)
      rw [hfull] at hwt
      simp only [if_pos hh, attachment, hatt]
      omega
    · simpa only [if_neg hh, Nat.add_zero, attachment] using hbase
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_boole] at hsum
  have hfilt : (s.support w).filter (fun H => H ∈ s.support u ∧ Clique G H) =
      (s.common w u).filter (Clique G) := by
    ext H
    simp [Setup.common, and_assoc]
  rw [hfilt] at hsum
  have hsplit : s.wt (s.exclusive w u) + s.wt (s.common w u) = s.wt (s.support w) := by
    unfold Setup.wt Setup.exclusive Setup.common
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  rw [hsplit]
  exact hsum.trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

-- lem:f-boost, sec1_foundations.tex:918–925.
theorem portal_budgets (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t)
    (w u : V) (he : Ends (s.interval t) w u) :
    s.wt (s.exclusive w u) + s.wt (s.common w u) +
      ((s.common w u).filter (Clique G)).card ≤ s.F w ∧ s.F w ≤ 4 ∧
    s.wt (s.exclusive u w) + s.wt (s.common w u) +
      ((s.common w u).filter (Clique G)).card ≤ s.F u ∧ s.F u ≤ 4 := by
  obtain ⟨_, hw, hu, _⟩ := portal_data s t ht w u he
  have hm := (interval_rigidity s).2.2.1 t ht w u he
  refine ⟨portal_side_budget s w u hm, root_budget s w hw, ?_, root_budget s u hu⟩
  simpa only [Setup.common, Finset.inter_comm] using portal_side_budget s u w hm.symm

private theorem component_weight_pos (s : Setup G) {H : Finset V} (hH : H ∈ s.Hs) :
    0 < weight G H := by
  obtain ⟨v, hv⟩ := component_nonempty hH
  let : Nonempty (H : Set V) := ⟨⟨v, hv⟩⟩
  have hh := one_le_largestInducedTreeSize (G.induce (H : Set V))
  unfold weight treeNumber
  omega

private theorem portal_support_nonempty (s : Setup G) (t : ℕ × ℕ)
    (ht : t ∈ s.intervals) (x : V) (hx : x ∈ s.portals t) : (s.support x).Nonempty := by
  obtain ⟨v, hv⟩ := (interval_rigidity s).2.2.2 x (Finset.mem_biUnion.mpr ⟨t, ht, hx⟩)
  obtain ⟨hvP, hxv⟩ := Finset.mem_filter.mp hv
  obtain ⟨H, hH, hvH⟩ := component_cover s.P v hvP
  exact ⟨H, Finset.mem_filter.mpr ⟨hH, ⟨v, Finset.mem_filter.mpr ⟨hvH, hxv⟩⟩⟩⟩

-- The integer overlap bounds exhaust an interval's weight. In particular every
-- component met by this interval is also met by the weight-four root.
private theorem interval_support_contained (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t)
    (w u : V) (R : List V) (hR : s.ShortestPortalPath t w u R)
    (a : V) (ha : a ∉ s.P ∪ R.toFinset) (hwa : s.wt (s.support a) = 4) :
    s.intervalSupport t ⊆ s.support a := by
  have hlo := interval_overlap_lower s t ht w u R hR a ha hwa
  have hd := interval_budget s t ht
  have hdef : s.deficit t = 3 - (s.wt (s.intervalSupport t) : ℤ) := rfl
  have hge : s.wt (s.intervalSupport t) ≤ s.wt (s.support a ∩ s.intervalSupport t) := by
    by_cases hz : s.deficit t = 0
    · have hh := hlo.1 hz
      omega
    · have hh := hlo.2 (by omega)
      omega
  intro H hH
  by_contra hn
  have hHI : H ∈ s.Hs := by
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hH
    exact (Finset.mem_filter.mp hx).1
  have hh := Finset.sum_lt_sum_of_subset (f := weight G)
    (s := s.support a ∩ s.intervalSupport t) (t := s.intervalSupport t)
    Finset.inter_subset_right hH
    (by simp [hn]) (component_weight_pos s hHI) (fun _ _ _ => Nat.zero_le _)
  exact (not_lt_of_ge hge) hh

-- lem:f-boost, sec1_foundations.tex:926–943; all block counts allowed.
theorem boosted_overlap (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t)
    (w u : V) (R : List V) (hR : s.ShortestPortalPath t w u R)
    (a : V) (ha : a ∉ s.P ∪ R.toFinset) (hwa : s.wt (s.support a) = 4) :
    (s.support a ∩ s.intervalSupport t).Nonempty ∧
    (((G.Adj a w ∨ (s.support a ∩ s.support w).Nonempty) ∧
      (G.Adj a u ∨ (s.support a ∩ s.support u).Nonempty)) →
      5 - s.deficit t + (s.wt (s.common w u \ s.support a) : ℤ) +
        2 * (((s.common w u \ s.support a).filter (Clique G)).card : ℤ) ≤
        2 * (s.wt (s.support a ∩ s.intervalSupport t) : ℤ)) ∧
    (¬ (G.Adj a u ∨ (s.support a ∩ s.support u).Nonempty) →
      s.wt (s.exclusive u w) + s.wt (s.common w u) +
        ((s.common w u).filter (Clique G)).card ≤ 1 ∧ s.common w u = ∅) ∧
    (¬ (G.Adj a w ∨ (s.support a ∩ s.support w).Nonempty) →
      s.wt (s.exclusive w u) + s.wt (s.common w u) +
        ((s.common w u).filter (Clique G)).card ≤ 1 ∧ s.common w u = ∅) := by
  have hsub := interval_support_contained s t ht w u R hR a ha hwa
  obtain ⟨hp, _, _, _, hsup⟩ := portal_data s t ht w u hR.1
  have hwsub : s.support w ⊆ s.intervalSupport t := by rw [hsup]; exact Finset.subset_union_left
  have husub : s.support u ⊆ s.intervalSupport t := by rw [hsup]; exact Finset.subset_union_right
  obtain ⟨Hw, hHw⟩ := portal_support_nonempty s t ht.1 w (by simp [hp])
  obtain ⟨Hu, hHu⟩ := portal_support_nonempty s t ht.1 u (by simp [hp])
  have hwmeet : (s.support a ∩ s.support w).Nonempty :=
    ⟨Hw, Finset.mem_inter.mpr ⟨hsub (hwsub hHw), hHw⟩⟩
  have humeet : (s.support a ∩ s.support u).Nonempty :=
    ⟨Hu, Finset.mem_inter.mpr ⟨hsub (husub hHu), hHu⟩⟩
  have hmeet : (s.support a ∩ s.intervalSupport t).Nonempty :=
    ⟨Hw, Finset.mem_inter.mpr ⟨hsub (hwsub hHw), hwsub hHw⟩⟩
  have hCo : s.common w u \ s.support a = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr
    (fun H hH => hsub (hwsub (Finset.mem_inter.mp hH).1))
  refine ⟨hmeet, ?_, ?_, ?_⟩
  · intro _
    have hh := (support_overlap_interval s t ht w u R hR a ha hwa).1 (Or.inl hmeet)
    simpa [hCo, Setup.wt] using hh
  · intro hn
    exact (hn (Or.inr humeet)).elim
  · intro hn
    exact (hn (Or.inr hwmeet)).elim
-- Axiom audit of the public theorems.
#print axioms root_budget
#print axioms pair_attachment
#print axioms interval_budget
#print axioms support_overlap_interval
#print axioms support_overlap_roots
#print axioms weight_four_overlap
#print axioms full_interval
#print axioms saturated_root_no_free_neighbor
#print axioms interval_overlap_lower
#print axioms full_residual_interval
#print axioms portal_budgets
#print axioms boosted_overlap
end K3
