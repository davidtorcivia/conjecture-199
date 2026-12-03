/- Final cycle surgeries for Step 6 of sec3_endgame.tex. -/
import K3.EndgameSteps

namespace K3.EndgameCases
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
noncomputable section

/-- Delete a prescribed factor edge, retaining the requested orientation and
all vertices of its cycle. The closing edge is retained in `CycleList`. -/
theorem deleted_edge_path (F : TwoFactor G) {q : List V}
    (hq : CycleList F.graph q) {a b : V} (hab : CycleEdge q a b) :
    ∃ l, CycleList F.graph l ∧ Ends l a b ∧ l.Perm q := by
  have ha := (cycleEdge_mem hab).1
  have he := (factor_cycle_edges F hq ha b).mpr hab
  obtain ⟨p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp (F.reachable_delete_edge he)
  let r := p.toPath
  have hc : (Walk.cons he.symm r.val).IsCycle := by
    apply Path.cons_isCycle
    intro hh
    apply hp
    simpa only [Sym2.eq_swap] using Walk.edges_toPath_subset_edges p hh
  have hl : 3 ≤ r.val.support.length := by
    have h := hc.three_le_length
    simpa only [Walk.length_cons, Walk.length_support] using h
  have hlist : CycleList F.graph r.val.support := by
    refine ⟨hl, ⟨r.val.support_ne_nil, r.property.support_nodup,
      r.val.isChain_adj_support⟩, ?_⟩
    intro x y hxy
    have hx : a = x := by simpa [List.head?_eq_some_head] using hxy.1
    have hy : b = y := by simpa [List.getLast?_eq_some_getLast] using hxy.2
    simpa [← hx, ← hy] using he.symm
  refine ⟨r.val.support, hlist, ⟨by simp [List.head?_eq_some_head],
    by simp [List.getLast?_eq_some_getLast]⟩, ?_⟩
  apply (List.perm_ext_iff_of_nodup hlist.2.1.2.1 hq.2.1.2.1).mpr
  intro x
  exact (factor_cycle_reachable_iff F hlist r.val.start_mem_support x).symm.trans
    (factor_cycle_reachable_iff F hq ha x)

/-- Coalescing precisely three connected components loses two components. -/
theorem component_count_three_merge (H K : SimpleGraph V) (a b c : V)
    (hab : ¬ H.Reachable a b) (hac : ¬ H.Reachable a c) (hbc : ¬ H.Reachable b c)
    (hr : ∀ x y, K.Reachable x y ↔ H.Reachable x y ∨
      ((H.Reachable x a ∨ H.Reachable x b ∨ H.Reachable x c) ∧
       (H.Reachable y a ∨ H.Reachable y b ∨ H.Reachable y c))) :
    Nat.card K.ConnectedComponent + 2 = Nat.card H.ConnectedComponent := by
  classical
  let A := H.connectedComponentMk a
  let B := H.connectedComponentMk b
  let C := H.connectedComponentMk c
  have hAB : A ≠ B := fun h => hab (ConnectedComponent.exact h)
  have hAC : A ≠ C := fun h => hac (ConnectedComponent.exact h)
  have hBC : B ≠ C := fun h => hbc (ConnectedComponent.exact h)
  let f : H.ConnectedComponent → K.ConnectedComponent :=
    ConnectedComponent.lift K.connectedComponentMk
      (fun x y p _ => ConnectedComponent.sound ((hr x y).mpr (Or.inl p.reachable)))
  have hf : ∀ X Y, f X = f Y ↔ X = Y ∨
      ((X = A ∨ X = B ∨ X = C) ∧ (Y = A ∨ Y = B ∨ Y = C)) := by
    intro X Y
    refine ConnectedComponent.ind₂ ?_ X Y
    intro x y
    simpa only [f, A, B, C, ConnectedComponent.lift_mk, ConnectedComponent.eq] using hr x y
  have hsurj : Function.Surjective f := by
    intro X
    refine ConnectedComponent.ind ?_ X
    intro x
    exact ⟨H.connectedComponentMk x, rfl⟩
  let g : {X : H.ConnectedComponent // X ∉ ({B, C} : Finset _)} →
      K.ConnectedComponent := fun X => f X
  have hg : Function.Bijective g := by
    constructor
    · intro X Y he
      apply Subtype.ext
      have hx : X.val ≠ B ∧ X.val ≠ C := by simpa using X.property
      have hy : Y.val ≠ B ∧ Y.val ≠ C := by simpa using Y.property
      rcases (hf X Y).mp he with h | ⟨hX, hY⟩
      · exact h
      · rcases hX with hX | hX | hX <;> rcases hY with hY | hY | hY <;> first | exact hX.trans hY.symm | tauto
    · intro Y
      obtain ⟨X, rfl⟩ := hsurj Y
      by_cases hx : X ∈ ({B, C} : Finset _)
      · refine ⟨⟨A, by simp [hAB, hAC]⟩, ?_⟩
        apply (hf A X).mpr
        exact Or.inr ⟨Or.inl rfl, Or.inr (by simpa using hx)⟩
      · exact ⟨⟨X, hx⟩, rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective g hg)
  letI := Fintype.ofFinite H.ConnectedComponent
  rw [← hcard]
  simp only [Nat.card_eq_fintype_card]
  have he := Fintype.card_subtype_compl (fun X : H.ConnectedComponent => X ∈ ({B, C} : Finset _))
  have htwo : Fintype.card {X : H.ConnectedComponent // X ∈ ({B, C} : Finset _)} = 2 := by
    rw [Fintype.card_coe, Finset.card_pair hBC]
  have hle : 2 ≤ Fintype.card H.ConnectedComponent := by
    rw [← htwo]
    exact Fintype.card_subtype_le _
  rw [he, htwo]
  omega

/-- Replace three disjoint factor cycles by a cycle with the same vertex set. -/
theorem three_cycle_replace (F : TwoFactor G) {a b c r : List V}
    (ha : CycleList F.graph a) (hb : CycleList F.graph b) (hc : CycleList F.graph c)
    (hab : Disjoint a.toFinset b.toFinset) (hac : Disjoint a.toFinset c.toFinset)
    (hbc : Disjoint b.toFinset c.toFinset) (hr : CycleList G r)
    (hmem : ∀ x, x ∈ r ↔ x ∈ a ∨ x ∈ b ∨ x ∈ c) :
    ∃ F' : TwoFactor G, F'.count + 2 = F.count := by
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil a ha.2.1.1
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil b hb.2.1.1
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil c hc.2.1.1
  obtain ⟨z, p, hp, hs⟩ := cycleList_to_cycle hr
  have hs' (x : V) : x ∈ p.support ↔ x ∈ a ∨ x ∈ b ∨ x ∈ c :=
    (hs x).trans (hmem x)
  have hclosed : ∀ x ∈ p.support, ∀ y, F.graph.Adj x y → y ∈ p.support := by
    intro x hx y hxy
    apply (hs' y).mpr
    rcases (hs' x).mp hx with hx | hx | hx
    · exact Or.inl (factor_cycle_closed F ha hx hxy)
    · exact Or.inr (Or.inl (factor_cycle_closed F hb hx hxy))
    · exact Or.inr (Or.inr (factor_cycle_closed F hc hx hxy))
  obtain ⟨F', he⟩ := F.replace_by_cycle p hp hclosed
  refine ⟨F', component_count_three_merge F.graph F'.graph u v w ?_ ?_ ?_ ?_⟩
  · intro h
    exact Finset.disjoint_left.mp hab
      (List.mem_toFinset.mpr ((factor_cycle_reachable_iff F ha hu v).mp h))
      (List.mem_toFinset.mpr hv)
  · intro h
    exact Finset.disjoint_left.mp hac
      (List.mem_toFinset.mpr ((factor_cycle_reachable_iff F ha hu w).mp h))
      (List.mem_toFinset.mpr hw)
  · intro h
    exact Finset.disjoint_left.mp hbc
      (List.mem_toFinset.mpr ((factor_cycle_reachable_iff F hb hv w).mp h))
      (List.mem_toFinset.mpr hw)
  · intro x y
    have ha' (z : V) : z ∈ a ↔ F.graph.Reachable z u :=
      (factor_cycle_reachable_iff F ha hu z).symm.trans ⟨Reachable.symm, Reachable.symm⟩
    have hb' (z : V) : z ∈ b ↔ F.graph.Reachable z v :=
      (factor_cycle_reachable_iff F hb hv z).symm.trans ⟨Reachable.symm, Reachable.symm⟩
    have hc' (z : V) : z ∈ c ↔ F.graph.Reachable z w :=
      (factor_cycle_reachable_iff F hc hw z).symm.trans ⟨Reachable.symm, Reachable.symm⟩
    rw [cycle_replacement_reachable F F' p hclosed he]
    simp only [hs', ha', hb', hc']

private theorem cycleEdge_map_some {q : List V} {a b : V} (h : CycleEdge q a b) :
    CycleEdge (q.map some) (some a) (some b) := by
  rcases h with h | h | h
  · left
    have aux {a b : V} (h : (a, b) ∈ q.zip q.tail) :
        (some a, some b) ∈ (q.map some).zip (q.map some).tail := by
      rw [← List.map_tail, List.zip_map]
      exact List.mem_map.mpr ⟨(a, b), h, rfl⟩
    exact h.elim (fun h => Or.inl (aux h)) (fun h => Or.inr (aux h))
  · exact Or.inr (Or.inl ⟨by simpa [List.head?_map, h.1], by simpa [List.getLast?_map, h.2]⟩)
  · exact Or.inr (Or.inr ⟨by simpa [List.head?_map, h.1], by simpa [List.getLast?_map, h.2]⟩)

private theorem residual_cycles_disjoint (s : Setup G) {c j : List V}
    (hc : c ∈ s.cover.cycles) (hj : j ∈ s.cover.cycles) (hne : c ≠ j) :
    Disjoint c.toFinset j.toFinset := by
  have h := (List.nodup_flatten.mp (List.nodup_append.mp s.cover.partition).2.1).2
  letI : Std.Symm (List.Disjoint (α := V)) := ⟨fun _ _ h => h.symm⟩
  have hh := h.forall hc hj hne
  exact Finset.disjoint_left.mpr (fun x hx hy => hh (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy))

private theorem map_some_disjoint {a b : List V} (h : Disjoint a.toFinset b.toFinset) :
    Disjoint (a.map some).toFinset (b.map some).toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  have hw : v ∈ b := by simpa using hy
  exact Finset.disjoint_left.mp h (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hw)

private theorem main_residual_disjoint (s : Setup G) {c : List V}
    (hc : c ∈ s.cover.cycles) :
    Disjoint (none :: s.Q₀.map some).toFinset (c.map some).toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  have hw : v ∈ s.Q₀ := by simpa using hx
  exact Finset.disjoint_left.mp (setup_cycle_disjoint s hc)
    (List.mem_toFinset.mpr hw) (List.mem_toFinset.mpr hv)

/-- An interval supplies the oriented edge used to open the cycle through z. -/
theorem portal_interior_edge (s : Setup G) {D D₀ : Finset V} {c : List V}
    (hi : s.EndgameInteriors D D₀ c) (hn : 0 < (s.pairedIntervals D).card) :
    ∃ x v, x ∈ s.X₂ D ∧ v ∈ s.endgameU D₀ c ∧ v ∈ s.Q₀ ∧
      CycleEdge (none :: s.Q₀.map some) (some v) (some x) := by
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hn
  obtain ⟨x, u, l, heq, hl, _, hx, _, hv, _⟩ := hi.intervals t ht
  cases l with
  | nil => exact (hl rfl).elim
  | cons v l =>
    have ht' : t ∈ s.intervals := (Finset.mem_filter.mp ht).1
    have hf := interval_infix s t
    rw [heq] at hf
    have hfm := hf.map (some : V → Option V)
    have hchain := (setup_main_cycle s).2.1.2.2.tail.infix hfm
    have hedge : s.factor.graph.Adj (some x) (some v) := by
      simp only [List.map_cons, List.cons_append, List.isChain_cons_cons] at hchain
      exact hchain.1
    have hvm : v ∈ s.Q₀ := hf.sublist.subset (by simp)
    refine ⟨x, v, hx, hv v rfl, hvm, ?_⟩
    exact (factor_cycle_edges s.factor (setup_main_cycle s) (by simp [hvm]) _).mp hedge.symm

/-- The three-path sequence, together with its factor replacement certificate. -/
theorem three_path_reduction (s : Setup G) (A B C : List (Option V))
    (a b c d e f : Option V)
    (hA : CycleList s.factor.graph A) (hB : CycleList s.factor.graph B)
    (hC : CycleList s.factor.graph C)
    (heA : Ends A a b) (heB : Ends B c d) (heC : Ends C e f)
    (hAB : Disjoint A.toFinset B.toFinset) (hAC : Disjoint A.toFinset C.toFinset)
    (hBC : Disjoint B.toFinset C.toFinset)
    (hbc : (plus G).Adj b c) (hde : (plus G).Adj d e) (hfa : (plus G).Adj f a) :
    EndgameReduction s (A ++ B ++ C) 2 := by
  have path {l : List (Option V)} (h : CycleList s.factor.graph l) :
      PathList (plus G) l := (cycleList_mono s.factor.subgraph h).2.1
  have hdAB := List.disjoint_toFinset_iff_disjoint.mp hAB
  have hdAC := List.disjoint_toFinset_iff_disjoint.mp hAC
  have hdBC := List.disjoint_toFinset_iff_disjoint.mp hBC
  have hnd : (A ++ B ++ C).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨hA.2.1.2.1, hB.2.1.2.1, ?_⟩, hC.2.1.2.1, ?_⟩
    · intro x hx y hy hxy
      subst y
      exact hdAB hx hy
    · intro x hx y hy hxy
      subst y
      exact (List.mem_append.mp hx).elim (fun hx => hdAC hx hy) (fun hx => hdBC hx hy)
  have hl : 3 ≤ (A ++ B ++ C).length := by
    simp only [List.length_append]
    have := hA.1
    omega
  have hcycle := endgame_three_path_sequence A B C a b c d e f
    (path hA) (path hB) (path hC) heA heB heC hnd hl hbc hde hfa
  exact ⟨hcycle, three_cycle_replace s.factor hA hB hC hAB hAC hBC hcycle
    (fun x => by simp only [List.mem_append]; tauto)⟩

private theorem perm_disjoint {a b c d : List V} (ha : a.Perm c) (hb : b.Perm d)
    (h : Disjoint c.toFinset d.toFinset) : Disjoint a.toFinset b.toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp h
    (List.mem_toFinset.mpr (ha.mem_iff.mp (List.mem_toFinset.mp hx)))
    (List.mem_toFinset.mpr (hb.mem_iff.mp (List.mem_toFinset.mp hy)))

/-- A cycle that meets both sides of a vertex set has an old crossing edge. -/
theorem cycle_crossing {q : List V} (hq : CycleList G q) (U : Finset V)
    (hin : ∃ a ∈ q, a ∈ U) (hout : ∃ b ∈ q, b ∉ U) :
    ∃ a ∈ q, ∃ b ∈ q, a ∈ U ∧ b ∉ U ∧ CycleEdge q a b := by
  obtain ⟨a, ha, hau⟩ := hin
  obtain ⟨b, hb, hbu⟩ := hout
  by_contra! hn
  have prop : ∀ x ∈ q, ∀ y ∈ q, CycleEdge q x y → (x ∈ U ↔ y ∈ U) := by
    intro x hx y hy he
    exact ⟨fun h => by_contra (fun h' => hn x hx y hy h h' he),
      fun h => by_contra (fun h' => hn y hy x hx h h' (endgame_cycleEdge_symm he))⟩
  obtain ⟨v, w, p, hs, hp⟩ := pathList_to_walk hq.2.1
  have hconstant : ∀ x ∈ p.support, x ∈ U ↔ v ∈ U := by
    have chain := p.isChain_adj_support
    have step : p.support.IsChain (fun x y => x ∈ U ↔ y ∈ U) := by
      apply List.isChain_iff_getElem.mpr
      intro i hi
      apply prop _ (by rw [← hs]; exact List.getElem_mem _) _ (by rw [← hs]; exact List.getElem_mem _)
      rw [← hs]
      exact Or.inl (listEdge_getElem p.support i hi)
    have hpw := step.pairwise
    intro x hx
    have hv : v ∈ p.support := p.start_mem_support
    exact List.Pairwise.forall_of_forall (R := fun x y : V => x ∈ U ↔ y ∈ U)
      (fun _ _ => Iff.rfl) hpw hx hv
  have hau' := (hconstant a (by simpa [hs] using ha)).mp hau
  exact hbu ((hconstant b (by simpa [hs] using hb)).mpr hau')

private theorem pair_infix_tail {a b x : V} {q : List V}
    (h : [a,b].IsInfix (x :: q)) (hne : a ≠ x) : [a,b].IsInfix q := by
  rcases List.infix_cons_iff.mp h with ⟨r, hr⟩ | h
  · exact (hne (List.cons.inj hr).1).elim
  · exact h

/-- Disjoint directed edges occur in one of the two possible linear orders. -/
theorem two_pair_split {q : List V} {a b c d : V}
    (hab : [a,b].IsInfix q) (hcd : [c,d].IsInfix q)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) :
    (∃ A B C, q = A ++ a :: b :: (B ++ c :: d :: C)) ∨
    (∃ A B C, q = A ++ c :: d :: (B ++ a :: b :: C)) := by
  induction q with
  | nil => simpa using hab
  | cons x q ih =>
    rcases List.infix_cons_iff.mp hab with hab | hab
    · obtain ⟨r, hr⟩ := hab
      have he : x :: q = a :: b :: r := hr.symm
      rw [he] at hcd
      have ht := pair_infix_tail (pair_infix_tail hcd hac.symm) hbc.symm
      obtain ⟨B, C, hBC⟩ := ht
      exact Or.inl ⟨[], B, C, by simpa [← hBC] using he⟩
    · rcases List.infix_cons_iff.mp hcd with hcd | hcd
      · obtain ⟨r, hr⟩ := hcd
        have he : x :: q = c :: d :: r := hr.symm
        have hab' : [a,b].IsInfix (c :: d :: r) := he ▸ (List.infix_cons hab)
        have ht := pair_infix_tail (pair_infix_tail hab' hac) had
        obtain ⟨B, C, hBC⟩ := ht
        exact Or.inr ⟨[], B, C, by simpa [← hBC] using he⟩
      · rcases ih hab hcd with ⟨A, B, C, he⟩ | ⟨A, B, C, he⟩
        · exact Or.inl ⟨x :: A, B, C, by simp [he]⟩
        · exact Or.inr ⟨x :: A, B, C, by simp [he]⟩

/-- Rotate a cycle by swapping two nonempty contiguous segments. -/
theorem cycle_swap {A B : List V} (h : CycleList G (A ++ B))
    (hA : A ≠ []) (hB : B ≠ []) : CycleList G (B ++ A) := by
  have hp := (List.perm_append_comm : (B ++ A).Perm (A ++ B))
  have hchain := List.isChain_append.mp h.2.1.2.2
  refine ⟨by simpa [List.length_append, Nat.add_comm] using h.1,
    ⟨by simp [hB], hp.nodup_iff.mpr h.2.1.2.1, ?_⟩, ?_⟩
  · apply List.isChain_append.mpr
    refine ⟨hchain.2.1, hchain.1, ?_⟩
    intro y hy x hx
    apply h.2.2 x y
    exact ⟨by simpa [List.head?_append, hA] using hx,
      by simpa [List.getLast?_append, hB] using hy⟩
  · intro x y hxy
    apply hchain.2.2 y _ x _
    · simpa [List.getLast?_append, hA] using hxy.2
    · simpa [List.head?_append, hB] using hxy.1

/-- Removing the directed edges a→y and w→u partitions the old cycle into
Q₁=(u,...,a) and Q₂=(y,...,w). -/
theorem two_edge_paths {q : List V} (hq : CycleList G q) {a y w u : V}
    (hay : [a,y].IsInfix q) (hwu : [w,u].IsInfix q)
    (haw : a ≠ w) (hau : a ≠ u) (hyw : y ≠ w) :
    ∃ Q₁ Q₂, PathList G Q₁ ∧ PathList G Q₂ ∧ Ends Q₁ u a ∧ Ends Q₂ y w ∧
      (Q₁ ++ Q₂).Perm q := by
  have build {Q₁ Q₂ : List V} (hc : CycleList G (Q₁ ++ Q₂))
      (h₁ : Ends Q₁ u a) (h₂ : Ends Q₂ y w) (hp : (Q₁ ++ Q₂).Perm q) :
      ∃ Q₁ Q₂, PathList G Q₁ ∧ PathList G Q₂ ∧ Ends Q₁ u a ∧ Ends Q₂ y w ∧
        (Q₁ ++ Q₂).Perm q := by
    have hn₁ : Q₁ ≠ [] := by intro h; simp [h, Ends] at h₁
    have hn₂ : Q₂ ≠ [] := by intro h; simp [h, Ends] at h₂
    exact ⟨Q₁, Q₂, ⟨hn₁, (List.nodup_append.mp hc.2.1.2.1).1,
      (List.isChain_append.mp hc.2.1.2.2).1⟩,
      ⟨hn₂, (List.nodup_append.mp hc.2.1.2.1).2.1,
      (List.isChain_append.mp hc.2.1.2.2).2.1⟩, h₁, h₂, hp⟩
  rcases two_pair_split hay hwu haw hau hyw with ⟨A, B, C, rfl⟩ | ⟨A, B, C, rfl⟩
  · let P := A ++ a :: y :: (B ++ [w])
    have hq' : CycleList G (P ++ (u :: C)) := by simpa [P, List.append_assoc] using hq
    have hs := cycle_swap hq' (by simp [P]) (by simp)
    apply build (Q₁ := (u :: C) ++ A ++ [a]) (Q₂ := y :: (B ++ [w]))
    · simpa [P, List.append_assoc] using hs
    · simp [Ends, List.getLast?_cons, List.getLast?_append]
    · simp [Ends, List.getLast?_cons, List.getLast?_append]
    · simpa [P, List.append_assoc] using (List.perm_append_comm : ((u :: C) ++ P).Perm (P ++ (u :: C)))
  · let P := A ++ w :: []
    let R := u :: (B ++ a :: y :: C)
    have hq' : CycleList G (P ++ R) := by simpa [P, R, List.append_assoc] using hq
    have hs := cycle_swap hq' (by simp [P]) (by simp [R])
    apply build (Q₁ := u :: (B ++ [a])) (Q₂ := (y :: C) ++ A ++ [w])
    · simpa [P, R, List.append_assoc] using hs
    · simp [Ends, List.getLast?_cons, List.getLast?_append]
    · simp [Ends, List.getLast?_cons, List.getLast?_append]
    · simpa [P, R, List.append_assoc] using (List.perm_append_comm : (R ++ P).Perm (P ++ R))

/-- A list starting inside U and meeting its complement has a directed crossing. -/
theorem first_crossing (U : Finset V) {q : List V}
    (hh : ∀ x, q.head? = some x → x ∈ U) (hout : ∃ y ∈ q, y ∉ U) :
    ∃ a y, a ∈ U ∧ y ∉ U ∧ [a,y].IsInfix q := by
  induction q with
  | nil => simpa using hout
  | cons x q ih =>
    have hx : x ∈ U := hh x rfl
    have ho : ∃ y ∈ q, y ∉ U := by
      obtain ⟨y, hy, hyU⟩ := hout
      exact ⟨y, (List.mem_cons.mp hy).resolve_left (fun h => hyU (h ▸ hx)), hyU⟩
    cases q with
    | nil => simpa using ho
    | cons z q =>
      by_cases hz : z ∈ U
      · obtain ⟨a, y, ha, hy, hf⟩ := ih (by
          intro v hv
          have he : z = v := by simpa using hv
          exact he ▸ hz) ho
        exact ⟨a, y, ha, hy, List.infix_cons hf⟩
      · exact ⟨x, z, hx, hz, ⟨[], q, rfl⟩⟩

/-- The last interior vertex and exit portal form a directed old edge. -/
theorem interval_exit (s : Setup G) {D D₀ : Finset V} {c : List V}
    (hi : s.EndgameInteriors D D₀ c) {t : ℕ × ℕ} (ht : t ∈ s.pairedIntervals D) :
    ∃ w u, w ∈ s.endgameU D₀ c ∧ u ∈ s.X₂ D ∧ [w,u].IsInfix (s.interval t) := by
  obtain ⟨x, u, l, heq, hl, _, _, hu, _, hlast⟩ := hi.intervals t ht
  have hw := List.getLast?_eq_some_getLast hl
  generalize hw' : l.getLast hl = w at hw
  obtain ⟨L, hL⟩ := List.getLast?_eq_some_iff.mp hw
  refine ⟨w, u, hlast _ hw, hu, ?_⟩
  rw [heq, hL]
  exact ⟨x :: L, [], by simp [List.append_assoc]⟩

/-- Certify the 6A sequence on the partition obtained by deleting two old edges. -/
theorem two_paths_reduction (s : Setup G) {c : List V} (hc : c ∈ s.cover.cycles)
    (Q₁ Q₂ L₁ : List (Option V)) (u a y w dstar d : Option V)
    (hQ₁ : PathList (plus G) Q₁) (hQ₂ : PathList (plus G) Q₂)
    (hL₁ : CycleList s.factor.graph L₁)
    (he₁ : Ends Q₁ u a) (he₂ : Ends Q₂ y w) (heL : Ends L₁ dstar d)
    (hpQ : (Q₁ ++ Q₂).Perm (none :: s.Q₀.map some)) (hpL : L₁.Perm (c.map some))
    (hud : (plus G).Adj u dstar) (hdy : (plus G).Adj d y) (hwa : (plus G).Adj w a) :
    EndgameReduction s (Q₁.reverse ++ L₁ ++ Q₂) 1 := by
  have hperm : (Q₁.reverse ++ L₁ ++ Q₂).Perm ((none :: s.Q₀.map some) ++ c.map some) := by
    calc
      List.Perm _ (Q₁ ++ (L₁ ++ Q₂)) := by
        simpa [List.append_assoc] using (List.reverse_perm Q₁).append (List.Perm.refl (L₁ ++ Q₂))
      List.Perm _ (Q₁ ++ (Q₂ ++ L₁)) := (List.Perm.refl Q₁).append List.perm_append_comm
      List.Perm _ _ := by simpa [List.append_assoc] using hpQ.append hpL
  have hnd : (((none :: s.Q₀.map some) ++ c.map some)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(setup_main_cycle s).2.1.2.1, (setup_residual_cycle s hc).2.1.2.1, ?_⟩
    intro x hx y hy he
    subst y
    exact Finset.disjoint_left.mp (main_residual_disjoint s hc)
      (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  have hlen : 3 ≤ (Q₁.reverse ++ L₁ ++ Q₂).length := by
    have := hL₁.1
    simp only [List.length_append, List.length_reverse]
    omega
  have hcycle := endgame_merge6A_sequence Q₁ Q₂ L₁ u a y w dstar d hQ₁ hQ₂
    (cycleList_mono s.factor.subgraph hL₁).2.1 he₁ he₂ heL
    (hperm.nodup_iff.mpr hnd) hlen hud hdy hwa
  exact ⟨hcycle, two_cycle_replace s.factor (setup_main_cycle s)
    (setup_residual_cycle s hc) (main_residual_disjoint s hc) hcycle
    (fun x => hperm.mem_iff.trans List.mem_append)⟩

theorem endgame_case6A (s : Setup G) (D D₀ : Finset V)
    (hp : s.EndgamePairing D) (hm : s.EndgameMask D D₀)
    (hr : Setup.EndgameResidual G D D₀) (c : List V)
    (hc : c ∈ s.cover.cycles) (hcD : c.toFinset ⊆ D)
    (hi : s.EndgameInteriors D D₀ c) (hn : 2 ≤ (s.pairedIntervals D).card)
    (ho : ∀ y ∈ D \ (s.endgameU D₀ c ∪ c.toFinset),
      ∀ a ∈ s.endgameU D₀ c, G.Adj a y → ∃ v ∈ c, G.Adj y v)
    (hcase : ¬ s.allInteriorsInU D D₀ c) :
    ∃ Q₁ Q₂ L₁ : List (Option V),
      (Q₁ ++ Q₂).Perm (none :: s.Q₀.map some) ∧ L₁.Perm (c.map some) ∧
      EndgameReduction s (Q₁.reverse ++ L₁ ++ Q₂) 1 := by
  change ¬ (∀ t ∈ s.pairedIntervals D,
    (s.interval t).toFinset \ s.portals t ⊆ s.endgameU D₀ c) at hcase
  push Not at hcase
  obtain ⟨t, ht, hnsub⟩ := hcase
  obtain ⟨z, hz, hzU⟩ := Finset.not_subset.mp hnsub
  obtain ⟨x, u₀, l, heq, hl, hlD, hx, hu₀, hfirst, hlast⟩ := hi.intervals t ht
  have hxport : x ∈ s.portals t := by
    simp [Setup.portals, heq, List.getLast?_cons, List.getLast?_append]
  have huport : u₀ ∈ s.portals t := by
    simp [Setup.portals, heq, List.getLast?_cons, List.getLast?_append]
  have hzl : z ∈ l := by
    have hz' := List.mem_toFinset.mp (Finset.mem_sdiff.mp hz).1
    rw [heq] at hz'
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz'
    rcases hz' with rfl | hz' | rfl
    · exact ((Finset.mem_sdiff.mp hz).2 hxport).elim
    · exact hz'
    · exact ((Finset.mem_sdiff.mp hz).2 huport).elim
  obtain ⟨a, y, haU, hyU, hayl⟩ := first_crossing (s.endgameU D₀ c) hfirst ⟨z, hzl, hzU⟩
  have hli : l.IsInfix (s.interval t) := ⟨[x], [u₀], by simp [heq]⟩
  have hayt := hayl.trans hli
  have hayQ := hayt.trans (interval_infix s t)
  have hyQ : y ∈ s.Q₀ := hayQ.sublist.subset (by simp)
  have hyc : y ∉ c.toFinset := fun h => Finset.disjoint_left.mp (setup_cycle_disjoint s hc)
    (List.mem_toFinset.mpr hyQ) h
  have hyD : y ∈ D := hlD (List.mem_toFinset.mpr (hayl.sublist.subset (by simp)))
  have hayG : G.Adj a y := by
    have hh := s.cover.path_valid.2.2.infix hayQ
    simpa using hh
  obtain ⟨d, hd, hyd⟩ := ho y (Finset.mem_sdiff.mpr
    ⟨hyD, by simpa using And.intro hyU hyc⟩) a haU hayG
  obtain ⟨dstar, hds, hds₀, hdds⟩ := hr.cycle_neighbor c (s.cover.cycles_valid c hc) hcD d hd
  obtain ⟨r, hrmem, hrt⟩ : ∃ r ∈ s.pairedIntervals D, r ≠ t := by
    obtain ⟨r, hr, r', hr', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (s.pairedIntervals D).card)
    by_cases hrt : r = t
    · exact ⟨r', hr', by simpa [hrt] using hne.symm⟩
    · exact ⟨r, hr, hrt⟩
  obtain ⟨w, u, hwU, hu, hwur⟩ := interval_exit s hi hrmem
  have hwQ := hwur.trans (interval_infix s r)
  have hdis := intervals_disjoint s (Finset.mem_filter.mp ht).1
    (Finset.mem_filter.mp hrmem).1 hrt.symm
  have hne : ∀ v ∈ [a,y], ∀ z ∈ [w,u], v ≠ z := by
    intro v hv z hz he
    subst z
    exact Finset.disjoint_left.mp hdis
      (List.mem_toFinset.mpr (hayt.sublist.subset hv))
      (List.mem_toFinset.mpr (hwur.sublist.subset hz))
  have haw : a ≠ w := hne a (by simp) w (by simp)
  have hau : a ≠ u := hne a (by simp) u (by simp)
  have hyw : y ≠ w := hne y (by simp) w (by simp)
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, he₁, he₂, hpQ⟩ := two_edge_paths
    (cycleList_mono s.factor.subgraph (setup_main_cycle s))
    (List.infix_cons (by simpa using hayQ.map (some : V → Option V)))
    (List.infix_cons (by simpa using hwQ.map (some : V → Option V)))
    (by simpa using haw) (by simpa using hau) (by simpa using hyw)
  obtain ⟨L₁, hL₁, heL, hpL⟩ := deleted_edge_path s.factor (setup_residual_cycle s hc)
    (cycleEdge_map_some (endgame_cycleEdge_symm hdds))
  refine ⟨Q₁, Q₂, L₁, hpQ, hpL, ?_⟩
  apply two_paths_reduction s hc Q₁ Q₂ L₁ (some u) (some a) (some y) (some w)
    (some dstar) (some d) hQ₁ hQ₂ hL₁ he₁ he₂ heL hpQ hpL
  · change G.Adj u dstar
    exact (Finset.mem_filter.mp ((hm.common u hu).symm ▸ hds₀)).2
  · exact hyd.symm
  · exact hi.clique w hwU a haU haw.symm

theorem endgame_case6Bi (s : Setup G) (D D₀ : Finset V)
    (hm : s.EndgameMask D D₀) (hr : Setup.EndgameResidual G D D₀)
    (c j : List V) (hc : c ∈ s.cover.cycles) (hj : j ∈ s.cover.cycles)
    (hne : j ≠ c) (hcD : c.toFinset ⊆ D) (hjD : j.toFinset ⊆ D)
    (hi : s.EndgameInteriors D D₀ c) (hp : s.EndgamePairing D)
    (hn : 2 ≤ (s.pairedIntervals D).card)
    (ho : ∀ y ∈ D \ (s.endgameU D₀ c ∪ c.toFinset),
      ∀ a ∈ s.endgameU D₀ c, G.Adj a y → ∃ v ∈ c, G.Adj y v)
    (hout : ∃ y ∈ j, y ∉ s.endgameU D₀ c)
    (hin : (j.toFinset ∩ s.endgameU D₀ c).Nonempty) :
    ∃ Lz L₁ Lj : List (Option V),
      Lz.Perm (none :: s.Q₀.map some) ∧ L₁.Perm (c.map some) ∧ Lj.Perm (j.map some) ∧
      EndgameReduction s (Lz ++ L₁ ++ Lj) 2 := by
  obtain ⟨a, ha, y, hy, haU, hyU, hay⟩ := cycle_crossing
    (s.cover.cycles_valid j hj) (s.endgameU D₀ c)
    (by obtain ⟨a, ha⟩ := hin; exact ⟨a, List.mem_toFinset.mp (Finset.mem_inter.mp ha).1,
      (Finset.mem_inter.mp ha).2⟩) hout
  have hdjc := residual_cycles_disjoint s hj hc hne
  have hyc : y ∉ c.toFinset := fun h => Finset.disjoint_left.mp hdjc
    (List.mem_toFinset.mpr hy) h
  have hayG : G.Adj a y := by
    have hf := (factor_cycle_edges s.factor (setup_residual_cycle s hj)
      (by simp [ha]) (some y)).mpr (cycleEdge_map_some hay)
    exact s.factor.subgraph hf
  obtain ⟨d, hd, hyd⟩ := ho y (Finset.mem_sdiff.mpr
    ⟨hjD (List.mem_toFinset.mpr hy), by simpa using And.intro hyU hyc⟩) a haU hayG
  obtain ⟨dstar, hds, hds₀, hdds⟩ := hr.cycle_neighbor c (s.cover.cycles_valid c hc) hcD d hd
  obtain ⟨x, v, hx, hv, hvQ, hvx⟩ := portal_interior_edge s hi (by omega)
  obtain ⟨Lz, hLz, hez, hpz⟩ := deleted_edge_path s.factor (setup_main_cycle s) hvx
  obtain ⟨L₁, hL₁, he₁, hp₁⟩ := deleted_edge_path s.factor (setup_residual_cycle s hc)
    (cycleEdge_map_some (endgame_cycleEdge_symm hdds))
  obtain ⟨Lj, hLj, hej, hpj⟩ := deleted_edge_path s.factor (setup_residual_cycle s hj)
    (cycleEdge_map_some (endgame_cycleEdge_symm hay))
  refine ⟨Lz, L₁, Lj, hpz, hp₁, hpj, ?_⟩
  apply three_path_reduction s Lz L₁ Lj (some v) (some x) (some dstar)
    (some d) (some y) (some a) hLz hL₁ hLj hez he₁ hej
  · exact perm_disjoint hpz hp₁ (main_residual_disjoint s hc)
  · exact perm_disjoint hpz hpj (main_residual_disjoint s hj)
  · exact perm_disjoint hp₁ hpj (map_some_disjoint hdjc.symm)
  · change G.Adj x dstar
    exact (Finset.mem_filter.mp ((hm.common x hx).symm ▸ hds₀)).2
  · exact hyd.symm
  · change G.Adj a v
    apply hi.clique a haU v hv
    intro hav
    exact Finset.disjoint_left.mp (setup_cycle_disjoint s hj)
      (List.mem_toFinset.mpr hvQ) (List.mem_toFinset.mpr (hav ▸ ha))

theorem endgame_case6Bii (s : Setup G) (D D₀ : Finset V)
    (hm : s.EndgameMask D D₀) (hr : Setup.EndgameResidual G D D₀)
    (c j : List V) (hc : c ∈ s.cover.cycles) (hj : j ∈ s.cover.cycles)
    (hne : j ≠ c) (hcD : c.toFinset ⊆ D) (hjD : j.toFinset ⊆ D)
    (hi : s.EndgameInteriors D D₀ c) (hp : s.EndgamePairing D)
    (hn : 2 ≤ (s.pairedIntervals D).card)
    (ho : ∀ y ∈ D \ (s.endgameU D₀ c ∪ c.toFinset),
      ∀ a ∈ s.endgameU D₀ c, G.Adj a y → ∃ v ∈ c, G.Adj y v)
    (htouch : ∃ y ∈ j, ∃ a ∈ s.endgameU D₀ c, G.Adj a y)
    (hmiss : ¬ (j.toFinset ∩ s.endgameU D₀ c).Nonempty) :
    (∃ L₁ Lj : List (Option V), L₁.Perm (c.map some) ∧ Lj.Perm (j.map some) ∧
      EndgameReduction s (L₁ ++ Lj) 1) ∨
    (∃ Lz L₁ Lj : List (Option V),
      Lz.Perm (none :: s.Q₀.map some) ∧ L₁.Perm (c.map some) ∧ Lj.Perm (j.map some) ∧
      EndgameReduction s (Lz ++ L₁ ++ Lj) 2) := by
  obtain ⟨y, hy, a, haU, hay⟩ := htouch
  have hdjc := residual_cycles_disjoint s hj hc hne
  have hyU : y ∉ s.endgameU D₀ c := fun h => hmiss
    ⟨y, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, h⟩⟩
  have hyc : y ∉ c.toFinset := fun h => Finset.disjoint_left.mp hdjc
    (List.mem_toFinset.mpr hy) h
  obtain ⟨d, hd, hyd⟩ := ho y (Finset.mem_sdiff.mpr
    ⟨hjD (List.mem_toFinset.mpr hy), by simpa using And.intro hyU hyc⟩) a haU hay
  obtain ⟨dstar, hds, hds₀, hdds⟩ := hr.cycle_neighbor c (s.cover.cycles_valid c hc) hcD d hd
  obtain ⟨y', hy', hy'₀, hyy'⟩ := hr.cycle_neighbor j (s.cover.cycles_valid j hj) hjD y hy
  by_cases hedge : G.Adj dstar y'
  · obtain ⟨L₁, hL₁, he₁, hp₁⟩ := deleted_edge_path s.factor (setup_residual_cycle s hc)
      (cycleEdge_map_some hdds)
    obtain ⟨Lj, hLj, hej, hpj⟩ := deleted_edge_path s.factor (setup_residual_cycle s hj)
      (cycleEdge_map_some (endgame_cycleEdge_symm hyy'))
    exact Or.inl ⟨L₁, Lj, hp₁, hpj, endgame_merge6Bii_edge s L₁ Lj
      (some d) (some dstar) (some y') (some y) hL₁ hLj he₁ hej
      (perm_disjoint hp₁ hpj (map_some_disjoint hdjc.symm)) hedge hyd⟩
  · obtain ⟨x, v, hx, hv, hvQ, hvx⟩ := portal_interior_edge s hi (by omega)
    have hv₀ : v ∈ D₀ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
    have hvds : v ≠ dstar := by
      intro he
      exact Finset.disjoint_left.mp (setup_cycle_disjoint s hc)
        (List.mem_toFinset.mpr hvQ) (List.mem_toFinset.mpr (he.symm ▸ hds))
    have hvy' : v ≠ y' := by
      intro he
      exact Finset.disjoint_left.mp (setup_cycle_disjoint s hj)
        (List.mem_toFinset.mpr hvQ) (List.mem_toFinset.mpr (he.symm ▸ hy'))
    have hdsy' : dstar ≠ y' := by
      intro he
      exact Finset.disjoint_left.mp hdjc (List.mem_toFinset.mpr hy')
        (List.mem_toFinset.mpr (he ▸ hds))
    have hvy : G.Adj v y' := endgame_forced_edge D₀ hr.geometry.independence
      v dstar y' hv₀ hds₀ hy'₀ hvds hvy' hdsy'
      ((Finset.mem_filter.mp hv).2 dstar hds) hedge
    obtain ⟨Lz, hLz, hez, hpz⟩ := deleted_edge_path s.factor (setup_main_cycle s) hvx
    obtain ⟨L₁, hL₁, he₁, hp₁⟩ := deleted_edge_path s.factor (setup_residual_cycle s hc)
      (cycleEdge_map_some (endgame_cycleEdge_symm hdds))
    obtain ⟨Lj, hLj, hej, hpj⟩ := deleted_edge_path s.factor (setup_residual_cycle s hj)
      (cycleEdge_map_some hyy')
    refine Or.inr ⟨Lz, L₁, Lj, hpz, hp₁, hpj, ?_⟩
    apply three_path_reduction s Lz L₁ Lj (some v) (some x) (some dstar)
      (some d) (some y) (some y') hLz hL₁ hLj hez he₁ hej
    · exact perm_disjoint hpz hp₁ (main_residual_disjoint s hc)
    · exact perm_disjoint hpz hpj (main_residual_disjoint s hj)
    · exact perm_disjoint hp₁ hpj (map_some_disjoint hdjc.symm)
    · change G.Adj x dstar
      exact (Finset.mem_filter.mp ((hm.common x hx).symm ▸ hds₀)).2
    · exact hyd.symm
    · exact hvy.symm


private theorem path_connected {q : List V} (hq : PathList G q) :
    ConnectedOn G q.toFinset := by
  obtain ⟨a, b, p, hp, _⟩ := pathList_to_walk hq
  have he : (↑q.toFinset : Set V) = {v | v ∈ p.support} := by ext v; simp [hp]
  rw [ConnectedOn, he]
  exact p.connected_induce_support

private theorem interior_ambient (s : Setup G) {t : ℕ × ℕ}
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

/-- A main-path vertex in D belongs to an interval whose portals are on its boundary. -/
private theorem path_vertex_paired (s : Setup G) {D : Finset V}
    (hD : s.ResidualComponent D) (hb : boundary G D = s.X₂ D)
    {y : V} (hyD : y ∈ D) (hyQ : y ∈ s.Q₀) :
    ∃ t ∈ s.pairedIntervals D, y ∈ (s.interval t).toFinset \ s.portals t := by
  have hcomp := (Finset.mem_filter.mp hD.1).2
  have avoid {v : V} (hv : v ∈ D) : v ∉ s.P ∪ s.Sall :=
    (Finset.mem_sdiff.mp (hcomp.1 hv)).2
  obtain ⟨t, ht, hyt⟩ := interval_cover s
    (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hyQ,
      fun h => avoid hyD (Finset.mem_union_left _ h)⟩)
  have hyn : y ∉ s.portals t := fun h => avoid hyD
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,ht,h⟩))
  obtain ⟨x, tail, he⟩ := List.exists_cons_of_ne_nil
    (show s.interval t ≠ [] by intro he; simp [he] at hyt)
  have htail : tail ≠ [] := by
    intro hh
    have hyx : y = x := by simpa [he, hh] using hyt
    apply hyn
    simp [Setup.portals, he, hh, hyx]
  obtain ⟨u, lr, hlr⟩ := List.exists_cons_of_ne_nil
    (show tail.reverse ≠ [] by simpa using htail)
  have htail' : tail = lr.reverse ++ [u] := by simpa using congrArg List.reverse hlr
  let l := lr.reverse
  have heq : s.interval t = x :: (l ++ [u]) := by rw [he, htail']
  have ports : s.portals t = {x,u} := by
    simp [Setup.portals, heq, List.getLast?_cons, List.getLast?_append]
  have hyl : y ∈ l := by
    have hne : y ≠ x ∧ y ≠ u := by simpa [ports] using hyn
    simpa [heq, hne.1, hne.2] using hyt
  have hnd := (interval_infix s t).sublist.nodup s.cover.path_valid.2.1
  rw [heq] at hnd
  have interior {v : V} (hv : v ∈ l) :
      v ∈ (s.interval t).toFinset \ s.portals t := by
    have hvx : v ≠ x := fun h => (List.nodup_cons.mp hnd).1 (by simp [← h, hv])
    have hvu : v ≠ u := fun h => (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2
      v hv u (by simp) h
    simp [heq, ports, hv, hvx, hvu]
  have chain := s.cover.path_valid.2.2.infix (interval_infix s t)
  rw [heq] at chain
  have hlpath : PathList G l := ⟨List.ne_nil_of_mem hyl,
    (List.nodup_append.mp (List.nodup_cons.mp hnd).2).1,
    (List.isChain_append.mp (List.isChain_cons.mp chain).2).1⟩
  have hlD : l.toFinset ⊆ D := component_subset_of_meets hD.1 (path_connected hlpath)
    (fun v hv => interior_ambient s ht (interior (List.mem_toFinset.mp hv)))
    ⟨y, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hyl,hyD⟩⟩
  have out {v : V} (hv : v ∈ s.portals t) : v ∉ D := fun hd =>
    avoid hd (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,ht,hv⟩))
  have hxout : x ∉ D := out (by simp [ports])
  have huout : u ∉ D := out (by simp [ports])
  obtain ⟨v, vs, hvs⟩ := List.exists_cons_of_ne_nil hlpath.1
  have hxv : G.Adj x v := by simpa [hvs] using (List.isChain_cons.mp chain).1
  have hw := List.getLast?_eq_some_getLast hlpath.1
  generalize hw' : l.getLast hlpath.1 = w at hw
  have hwu : G.Adj w u :=
    (List.isChain_append.mp (List.isChain_cons.mp chain).2).2.2 w hw u (by simp)
  have hxB : x ∈ boundary G D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hxout, v, hlD (by simp [hvs]), hxv⟩
  have huB : u ∈ boundary G D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    huout, w, hlD (List.mem_toFinset.mpr (List.mem_of_mem_getLast? hw)), hwu.symm⟩
  refine ⟨t, Finset.mem_filter.mpr ⟨ht, ⟨ht, ?_⟩, ?_⟩, interior hyl⟩
  · simp [heq]
  · intro v hv
    have hv' : v = x ∨ v = u := by simpa [ports] using hv
    rcases hv' with rfl | rfl
    · exact hb ▸ hxB
    · exact hb ▸ huB

theorem endgame_case6B_cycle (s : Setup G) (D D₀ : Finset V)
    (hD : s.ResidualComponent D) (hp : s.EndgamePairing D)
    (hb : boundary G D = s.X₂ D) (c : List V)
    (hc : c ∈ s.cover.cycles) (hcD : c.toFinset ⊆ D)
    (hi : s.EndgameInteriors D D₀ c) (hcase : s.allInteriorsInU D D₀ c) :
    ∃ j ∈ s.cover.cycles, j ≠ c ∧ j.toFinset ⊆ D ∧
      ∃ y ∈ j, y ∉ s.endgameU D₀ c ∧ ∃ a ∈ s.endgameU D₀ c, G.Adj a y := by
  have hcomp := (Finset.mem_filter.mp hD.1).2
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil c (s.cover.cycles_valid c hc).2.1.1
  have hdD := hcD (List.mem_toFinset.mpr hd)
  have hDproper : ∃ p, p ∉ D := by
    obtain ⟨p, ps, hps⟩ := List.exists_cons_of_ne_nil s.cover.path_valid.1
    have hpP : p ∈ s.P := closure_endpoint_mem (Closure.base : Closure G s.Q₀ s.Q₀)
      (Or.inl (by change s.cover.path.head? = some p; simp [hps]))
    exact ⟨p, fun h => (Finset.mem_sdiff.mp (hcomp.1 h)).2 (Finset.mem_union_left _ hpP)⟩
  obtain ⟨v, hvD, x, hxD, hvx⟩ := connected_crossing s.bad.1 ⟨d,hdD⟩ hDproper
  have hxX : x ∈ s.X₂ D := hb ▸ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hxD, v, hvD, hvx.symm⟩ : x ∈ boundary G D)
  rw [hp.cover] at hxX
  obtain ⟨t, ht, _⟩ := Finset.mem_biUnion.mp hxX
  obtain ⟨_, _, l, _, hl, hlD, _, _, hf, _⟩ := hi.intervals t ht
  obtain ⟨a, as, has⟩ := List.exists_cons_of_ne_nil hl
  have haU : a ∈ s.endgameU D₀ c := hf a (by simp [has])
  have haD : a ∈ D := hlD (by simp [has])
  have hproper : s.endgameU D₀ c ∩ D ≠ D := by
    intro he
    have hdU := (Finset.mem_inter.mp (he ▸ hdD)).1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hdU).1).2 (List.mem_toFinset.mpr hd)
  obtain ⟨a, ha, y, hyD, hyn, hay⟩ := crossing_edge hcomp.2.1
    ⟨a, Finset.mem_inter.mpr ⟨haU,haD⟩⟩ Finset.inter_subset_right hproper
  have haU := (Finset.mem_inter.mp ha).1
  have hyU : y ∉ s.endgameU D₀ c := fun h => hyn (Finset.mem_inter.mpr ⟨h,hyD⟩)
  have hyc : y ∉ c := fun h => (Finset.mem_filter.mp haU).2 y h hay
  have hyQ : y ∉ s.Q₀ := by
    intro h
    obtain ⟨t, ht, hyt⟩ := path_vertex_paired s hD hb hyD h
    exact hyU (hcase t ht hyt)
  obtain ⟨j, hj, hyj⟩ := List.mem_flatten.mp
    ((List.mem_append.mp (s.cover.spanning y)).resolve_left hyQ)
  have hjambient : j.toFinset ⊆ Finset.univ \ (s.P ∪ s.Sall) := by
    intro z hz
    have hzW : z ∉ s.W := fun hw => Finset.disjoint_left.mp
      (setup_cycle_disjoint s hj) hw hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hz'
    rcases Finset.mem_union.mp hz' with h | h
    · exact hzW (endSet_subset h)
    · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h
      exact hzW (List.mem_toFinset.mpr ((interval_infix s r).sublist.subset
        (portal_mem_interval s hr)))
  refine ⟨j, hj, (fun he => hyc (he ▸ hyj)), ?_, y, hyj, hyU, a, haU, hay⟩
  exact component_subset_of_meets hD.1 (path_connected (s.cover.cycles_valid j hj).2.1)
    hjambient ⟨y, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hyj,hyD⟩⟩

end
end K3.EndgameCases

-- Package axiom audit.
#print axioms K3.EndgameCases.deleted_edge_path
#print axioms K3.EndgameCases.component_count_three_merge
#print axioms K3.EndgameCases.three_cycle_replace
#print axioms K3.EndgameCases.portal_interior_edge
#print axioms K3.EndgameCases.three_path_reduction
#print axioms K3.EndgameCases.cycle_crossing
#print axioms K3.EndgameCases.two_pair_split
#print axioms K3.EndgameCases.cycle_swap
#print axioms K3.EndgameCases.two_edge_paths
#print axioms K3.EndgameCases.first_crossing
#print axioms K3.EndgameCases.interval_exit
#print axioms K3.EndgameCases.two_paths_reduction
#print axioms K3.EndgameCases.endgame_case6A
#print axioms K3.EndgameCases.endgame_case6Bi
#print axioms K3.EndgameCases.endgame_case6Bii

#print axioms K3.EndgameCases.endgame_case6B_cycle
