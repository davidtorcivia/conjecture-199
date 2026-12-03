/- k3hand/sec2_structure.tex: the case with no saturated singleton (a = 0). -/
import K3.ShortfallCore
namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The six rows, without choosing an orientation for the two portals. -/
inductive ZeroRow | S₀ | S₁ | alpha | deltaNC | deltaCL | beta
  deriving DecidableEq

def ZeroRow.counts : ZeroRow → ShortfallCounts → Prop
  | .S₀, n => n.e = 1 ∧ n.o = 0 ∧ n.c = 0 ∧ n.h₀ = 0 ∧ n.h₁ = 0 ∧ n.k₀ + n.k₁ = 1
  | .S₁, n => n.e = 1 ∧ n.o = 0 ∧ n.c = 0 ∧ n.h₀ = 0 ∧ n.h₁ = 0 ∧ n.k₀ = 0 ∧ n.k₁ = 0
  | .alpha, n => n.e = 0 ∧ n.o = 0 ∧ n.c = 2 ∧ n.h₀ = 0 ∧ n.h₁ = 0 ∧ n.k₀ = 0 ∧ n.k₁ = 0
  | .deltaNC, n => n.e = 0 ∧ n.o = 0 ∧ n.c = 1 ∧ n.h₀ + n.h₁ = 1 ∧ n.k₀ = 0 ∧ n.k₁ = 0
  | .deltaCL, n => n.e = 0 ∧ n.o = 0 ∧ n.c = 1 ∧ n.h₀ = 0 ∧ n.h₁ = 0 ∧
      ((n.k₀ = 2 ∧ n.k₁ = 0) ∨ (n.k₀ = 0 ∧ n.k₁ = 2))
  | .beta, n => n.e = 0 ∧ n.o = 0 ∧ n.c = 1 ∧ n.h₀ = 0 ∧ n.h₁ = 0 ∧ n.k₀ = 1 ∧ n.k₁ = 1

def zeroRow (s : Setup G) (t : ℕ × ℕ) (r : ZeroRow) : Prop :=
  t ∈ s.positiveIntervals ∧ ∃ w u, Ends (s.interval t) w u ∧ r.counts (shortfallCounts s w u)

noncomputable def zeroSurplus (s : Setup G) : ℤ :=
  (∑ H ∈ s.Hs \ s.equalityComponents, s.phi H) +
    ∑ H ∈ s.equalityComponents, (weight G H : ℤ) * s.sigma H

def zeroAbsent (s : Setup G) (r : ZeroRow) : Prop := ∀ t, ¬ zeroRow s t r

theorem zero_delta_nonneg (s : Setup G) : 0 ≤ s.Delta := by
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro t ht
    have h := (shortfall_low_singleton_weight s t ht).2
    change 0 ≤ 3 - (s.wt (s.intervalSupport t) : ℤ)
    omega
  · apply Finset.sum_nonneg
    intro t ht
    obtain ⟨ht, hn⟩ := Finset.mem_sdiff.mp ht
    have h : ¬ 0 < s.net t := fun hp => hn (Finset.mem_filter.mpr ⟨ht, hp⟩)
    omega

theorem zero_accounting (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅) :
    3 + zeroSurplus s + s.Delta = s.Nplus ∧ 0 ≤ zeroSurplus s ∧ 3 ≤ s.Nplus := by
  have hi := net_identity s
  rw [ha] at hi
  have he := net_surplus_nonneg s hb
  have hd := zero_delta_nonneg s
  change 0 ≤ zeroSurplus s at he
  simp only [Finset.card_empty, Nat.cast_zero, zero_add] at hi
  change 3 + _ + _ + _ = _ at hi
  dsimp [zeroSurplus] at *
  omega

theorem zero_positive_nonempty (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅) :
    s.positiveIntervals.Nonempty := by
  have hn := (zero_accounting s hb ha).2.2
  by_contra he
  rw [Finset.not_nonempty_iff_eq_empty] at he
  simp [Setup.Nplus, he] at hn

theorem zero_row_exhaustive (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (t : ℕ × ℕ)
    (ht : t ∈ s.positiveIntervals) : ∃ r, zeroRow s t r := by
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  obtain ⟨w, u, R, hR⟩ := shortfall_shortest s t ht2
  obtain ⟨ho, hr⟩ := shortfall_positive_types s hb t ht w u hR.1
  rcases hr with h | h | h | h | h | h
  · exact ⟨.S₀, ht, w, u, hR.1, h.1, ho, h.2⟩
  · exact ⟨.S₁, ht, w, u, hR.1, h.1, ho, h.2⟩
  · exact ⟨.alpha, ht, w, u, hR.1, h.1, ho, h.2⟩
  · exact ⟨.deltaNC, ht, w, u, hR.1, h.1, ho, h.2⟩
  · exact ⟨.deltaCL, ht, w, u, hR.1, h.1, ho, h.2⟩
  · exact ⟨.beta, ht, w, u, hR.1, h.1, ho, h.2⟩

/-- Numerical values of the rows, retaining the deficit needed for residual hits. -/
theorem zero_row_values (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ} {r : ZeroRow}
    (hr : zeroRow s t r) :
    s.net t = (if r = .S₀ then 2 else 1) ∧
    s.deficit t = (if r = .S₁ ∨ r = .alpha then 1 else 0) := by
  obtain ⟨ht, w, u, he, hc⟩ := hr
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hw := shortfall_count_weights s hb t ht2 w u he
  have hd : s.deficit t = 3 - (s.wt (s.intervalSupport t) : ℤ) := rfl
  have hn : s.net t = (s.wt (s.commonAt t ∩ s.equalityComponents) : ℤ) - s.deficit t := rfl
  cases r <;> simp only [ZeroRow.counts] at hc <;> simp <;> omega

/-- Convert the two endpoint supports to the orientation-free common support. -/
theorem zero_commonAt (s : Setup G) {t : ℕ × ℕ} {w u : V}
    (he : Ends (s.interval t) w u) : s.commonAt t = s.common w u := by
  have hp : s.portals t = {w, u} := by simp [Setup.portals, he.1, he.2]
  ext H
  simp only [Setup.commonAt, Setup.common, Finset.mem_filter, Finset.mem_inter,
    hp, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  constructor
  · tauto
  · intro h
    exact ⟨(Finset.mem_filter.mp h.1).1, h⟩

/-- The nonclique anchor in S₀ is an equality component of weight two. -/
theorem zero_S₀_anchor (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .S₀) :
    ∃ H ∈ s.commonAt t, ¬ Clique G H ∧ H ∈ s.equalityComponents ∧ weight G H = 2 := by
  obtain ⟨_, w, u, he, hc⟩ := ht
  have hec : 0 < (((s.common w u).filter fun H => ¬ Clique G H) ∩
      s.equalityComponents).card := by
    change 0 < (shortfallCounts s w u).e
    exact hc.1 ▸ Nat.zero_lt_one
  obtain ⟨H, hH⟩ := Finset.card_pos.mp hec
  obtain ⟨hH, heq⟩ := Finset.mem_inter.mp hH
  obtain ⟨hcommon, hnc⟩ := Finset.mem_filter.mp hH
  have hHs := (Finset.mem_filter.mp heq).1
  exact ⟨H, (zero_commonAt s he).symm ▸ hcommon, hnc, heq,
    shortfall_nonclique_weight s hb H hHs hnc⟩

/-- First S₀ exclusion: a high root with value two on the sole shared clique
cannot coexist with a root retaining value at least two off that clique.
Cohesion here uses their explicitly constructed root trees from Budget. -/
theorem zero_one_clique_high_root (s : Setup G) (x y : V) (K : Finset V)
    (hx : x ∉ s.P) (hy : y ∉ s.P) (hne : x ≠ y)
    (hxy : s.support x ∩ s.support y = {K})
    (hxF : attachment G K x + 2 ≤ s.F x)
    (hyF : s.F y = 4) (hyK : attachment G K y = 2) : False := by
  have hm : (s.support x ∩ s.support y).Nonempty := by rw [hxy]; simp
  have h := (support_overlap_roots s x y hx hy hne).2 (Or.inr hm)
  rw [hxy, Finset.sum_singleton, hyF, hyK] at h
  split_ifs at h <;> omega

/-- Every positive interval meeting a nonclique supplies at least its net
in portal incidences. The net-two row has both portals on that nonclique. -/
theorem zero_nonclique_incidence (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (t : ℕ × ℕ)
    (ht : t ∈ s.positiveIntervals) (H : Finset V) (hnc : ¬ Clique G H)
    (hH : H ∈ s.intervalSupport t) :
    s.net t ≤ (((s.portals t).filter fun x => H ∈ s.support x).card : ℤ) := by
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hi := interval_incidence_count s t ht2.1 H
  rw [if_pos hH] at hi
  obtain ⟨r, hr⟩ := zero_row_exhaustive s hb t ht
  have hv := (zero_row_values s hb hr).1
  by_cases hr0 : r = .S₀
  · subst r
    obtain ⟨_, w, u, he, hc⟩ := hr
    have hp := (shortfall_portal_data s t ht2 w u he).2.2.2.2
    have hn0 : H ∉ s.exclusive w u := by
      intro hm
      have hcpos : 0 < ((s.exclusive w u).filter fun K => ¬ Clique G K).card :=
        Finset.card_pos.mpr ⟨H, Finset.mem_filter.mpr ⟨hm, hnc⟩⟩
      change 0 < (shortfallCounts s w u).h₀ at hcpos
      simp only [ZeroRow.counts] at hc
      omega
    have hn1 : H ∉ s.exclusive u w := by
      intro hm
      have hcpos : 0 < ((s.exclusive u w).filter fun K => ¬ Clique G K).card :=
        Finset.card_pos.mpr ⟨H, Finset.mem_filter.mpr ⟨hm, hnc⟩⟩
      change 0 < (shortfallCounts s w u).h₁ at hcpos
      simp only [ZeroRow.counts] at hc
      omega
    have hcom : H ∈ s.commonAt t := by
      rw [zero_commonAt s he]
      rw [hp] at hH
      simp only [Setup.common, Setup.exclusive, Finset.mem_sdiff,
        Finset.mem_inter, Finset.mem_union] at *
      tauto
    rw [if_pos ⟨ht2, hcom⟩] at hi
    simp at hv
    omega
  · simp [hr0] at hv
    split_ifs at hi <;> omega

/-- A single equality component's weighted surplus is bounded by E. -/
theorem zero_surplus_component (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (H : Finset V)
    (hH : H ∈ s.equalityComponents) :
    (weight G H : ℤ) * s.sigma H ≤ zeroSurplus s := by
  have he : 0 ≤ ∑ K ∈ s.Hs \ s.equalityComponents, s.phi K :=
    Finset.sum_nonneg (fun K hK => strict_component_surplus s hb K hK)
  have hs : (weight G H : ℤ) * s.sigma H ≤
      ∑ K ∈ s.equalityComponents, (weight G K : ℤ) * s.sigma K := by
    apply Finset.single_le_sum _ hH
    intro K hK
    exact mul_nonneg (by positivity)
      (component_sigma_nonneg s K (Finset.mem_filter.mp hK).1)
  unfold zeroSurplus
  omega

/-- The corrected alpha branch in the mixed S₁ argument: a portal root
has a five-vertex induced tree. Its vertices off the root stay in its support. -/
theorem zero_alpha_root_tree (s : Setup G) {t : ℕ × ℕ}
    (ht : zeroRow s t .alpha) :
    ∃ x ∈ s.portals t, ∃ T : Finset V, TreeOn G T ∧ T.card = 5 ∧
      x ∈ T ∧ T ⊆ insert x s.P ∧
      ∀ y ∈ T, y ≠ x → ∃ H ∈ s.support x, y ∈ H := by
  obtain ⟨ht, w, u, he, hc⟩ := ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  obtain ⟨hp, hwP, huP, hne, hsup⟩ := shortfall_portal_data s t ht2 w u he
  have hb := portal_budgets s t ht2 w u he
  have hcc : ((s.common w u).filter (Clique G)).card = 2 := hc.2.2.1
  rw [hcc] at hb
  have hpos : (s.common w u).card ≤ s.wt (s.common w u) := by
    have hh : (∑ H ∈ s.common w u, 1) ≤ ∑ H ∈ s.common w u, weight G H := by
      apply Finset.sum_le_sum
      intro H hH
      exact shortfall_weight_pos s (Finset.mem_filter.mp (Finset.mem_inter.mp hH).1).1
    simpa [Setup.wt] using hh
  have hcard := Finset.card_le_card (Finset.filter_subset (Clique G) (s.common w u))
  rw [hcc] at hcard
  have hF : s.F w = 4 := by have := root_budget s w hwP; omega
  obtain ⟨T, hT, hcard, hw, hsub, hsupport⟩ := shortfall_root_tree_supported s w hwP
  refine ⟨w, by simp [hp], T, hT, ?_, hw, hsub, hsupport⟩
  omega

/-- Every non-alpha, non-S₁ row has a pair-attached tree of order at least
five, with the backbone and the retained component supports recorded. -/
theorem zero_full_row_tree (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ} {r : ZeroRow}
    (ht : zeroRow s t r) (h₁ : r ≠ .S₁) (hα : r ≠ .alpha) :
    ∃ B T, B ⊆ (s.interval t).toFinset ∧ TreeOn G T ∧ 5 ≤ T.card ∧
      B ⊆ T ∧ ∀ v ∈ T, v ∉ B → ∃ H ∈ s.intervalSupport t, v ∈ H := by
  have hd := (zero_row_values s hb ht).2
  simp only [h₁, hα, or_self, if_false] at hd
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
  obtain ⟨B, T, hBI, hBcard, hT, hBT, hcard, hsupp⟩ := shortfall_interval_tree s t ht2
  refine ⟨B, T, hBI, hT, ?_, hBT, hsupp⟩
  unfold Setup.deficit at hd
  omega

/-- Every row except S₁ has zero residual hits. -/
theorem zero_row_no_hits (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (D : Finset V)
    (hD : s.ResidualComponent D) {t : ℕ × ℕ} {r : ZeroRow}
    (ht : zeroRow s t r) (hr : r ≠ .S₁) :
    ∀ x ∈ s.portals t, ¬ (mask G D x).Nonempty := by
  intro x hx hm
  obtain ⟨ht, w, u, he, hc⟩ := ht
  have hh := shortfall_positive_hit_is_S₁ s hb D hD t ht w u he ⟨x, hx, hm⟩
  cases r <;> simp_all [ZeroRow.counts]

/-- Positive weights make a component of the entire weight the only component. -/
theorem zero_weight_singleton (s : Setup G) (A : Finset (Finset V))
    (hA : A ⊆ s.Hs) (H : Finset V) (hH : H ∈ A)
    (hw : s.wt A = weight G H) : A = {H} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨hH, ?_⟩
  intro K hK
  by_contra hn
  have hk : K ∈ A.erase H := Finset.mem_erase.mpr ⟨hn, hK⟩
  have hp := shortfall_weight_pos s (hA hK)
  have hle : weight G K ≤ ∑ M ∈ A.erase H, weight G M :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
  have hs := Finset.sum_erase_add A (weight G) hH
  change _ + _ = s.wt A at hs
  omega

/-- An S₁ interval has exactly one support, a weight-two equality nonclique. -/
theorem zero_S₁_support (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .S₁) :
    ∃ H, H ∈ s.equalityComponents ∧ ¬ Clique G H ∧ weight G H = 2 ∧
      s.intervalSupport t = {H} ∧ s.commonAt t = {H} := by
  obtain ⟨ht, w, u, he, hc⟩ := ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hpos : 0 < (((s.common w u).filter fun H => ¬ Clique G H) ∩
      s.equalityComponents).card := by
    change 0 < (shortfallCounts s w u).e
    exact hc.1 ▸ Nat.zero_lt_one
  obtain ⟨H, hH⟩ := Finset.card_pos.mp hpos
  obtain ⟨hH, heq⟩ := Finset.mem_inter.mp hH
  obtain ⟨hcom, hnc⟩ := Finset.mem_filter.mp hH
  have hHs := (Finset.mem_filter.mp heq).1
  have hw := shortfall_nonclique_weight s hb H hHs hnc
  have hcount := shortfall_count_weights s hb t ht2 w u he
  have hi : H ∈ s.intervalSupport t := by
    rw [(shortfall_portal_data s t ht2 w u he).2.2.2.2]
    exact Finset.mem_union_left _ (Finset.mem_inter.mp hcom).1
  have his : s.intervalSupport t = {H} := zero_weight_singleton s _
    (by intro K hK; obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hK
        exact (Finset.mem_filter.mp hx).1) H hi (by
      simp only [ZeroRow.counts] at hc
      omega)
  have hcs : s.common w u = {H} := zero_weight_singleton s _
    (Finset.inter_subset_left.trans (Finset.filter_subset _ _)) H hcom (by
      change s.wt (s.common w u) = weight G H
      simp only [ZeroRow.counts] at hc
      omega)
  exact ⟨H, heq, hnc, hw, his, (zero_commonAt s he).trans hcs⟩

/-- The mask boost supplies the four-vertex root tree used in the mixed S₁ case. -/
theorem zero_S₁_high_root (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .S₁) :
    ∃ H, H ∈ s.equalityComponents ∧ ¬ Clique G H ∧ weight G H = 2 ∧
      s.intervalSupport t = {H} ∧ s.commonAt t = {H} ∧
      ∃ x ∈ s.portals t, s.support x = {H} ∧ 3 ≤ s.F x := by
  obtain ⟨H, heq, hnc, hw, hi, hcom⟩ := zero_S₁_support s hb ht
  obtain ⟨ht, w, u, he, hc⟩ := ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  obtain ⟨hp, hwP, huP, hne, hsup⟩ := shortfall_portal_data s t ht2 w u he
  have hh : H ∈ s.common w u := by rw [← zero_commonAt s he, hcom]; simp
  obtain ⟨hHw, hHu⟩ := Finset.mem_inter.mp hh
  have hs (x : V) (hx : x ∈ s.portals t) (hHx : H ∈ s.support x) :
      s.support x = {H} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hHx, ?_⟩
    intro K hK
    have hm : K ∈ s.intervalSupport t := Finset.mem_biUnion.mpr ⟨x, hx, hK⟩
    simpa [hi] using hm
  have hboost := (shortfall_common_forest_boost s t ht2 w u he H hHw hHu).1
  rw [hw] at hboost
  have hfw : attachment G H w ≤ s.F w :=
    by
      unfold Setup.F
      exact Finset.single_le_sum (f := fun K => attachment G K w)
        (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mp heq).1
  have hfu : attachment G H u ≤ s.F u :=
    by
      unfold Setup.F
      exact Finset.single_le_sum (f := fun K => attachment G K u)
        (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mp heq).1
  refine ⟨H, heq, hnc, hw, hi, hcom, ?_⟩
  by_cases h : 3 ≤ s.F w
  · exact ⟨w, by simp [hp], hs w (by simp [hp]) hHw, h⟩
  · exact ⟨u, by simp [hp], hs u (by simp [hp]) hHu, by omega⟩

/-- A three-valued root cannot be adjacent to a disjointly supported
portal of value at least two. This is the direct-contact connector exclusion. -/
theorem zero_disjoint_root_no_edge (s : Setup G) (x y : V)
    (hx : x ∉ s.P) (hy : y ∉ s.P) (hne : x ≠ y)
    (hf : 3 ≤ s.F x) (hg : 2 ≤ s.F y)
    (hd : Disjoint (s.support x) (s.support y)) : ¬ G.Adj x y := by
  intro he
  have hh := (support_overlap_roots s x y hx hy hne).2 (Or.inl he)
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.sum_empty, if_pos he] at hh
  omega

/-- In particular a value-four root must meet the support of a value-three
root, by separation followed by cohesion. -/
theorem zero_high_roots_meet (s : Setup G) (x y : V)
    (hx : x ∉ s.P) (hy : y ∉ s.P) (hne : x ≠ y)
    (hf : 3 ≤ s.F x) (hg : 4 ≤ s.F y) :
    (s.support x ∩ s.support y).Nonempty := by
  have hh := support_overlap_roots s x y hx hy hne
  have hm := hh.1 (by omega)
  by_contra hn
  have he := hm.resolve_right hn
  exact zero_disjoint_root_no_edge s x y hx hy hne hf (by omega)
    (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)) he

/-- Every positive interval has a common support; proper common masks give
forest value at least two at both portals. -/
theorem zero_positive_portal_two (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : t ∈ s.positiveIntervals) : ∀ x ∈ s.portals t, 2 ≤ s.F x := by
  obtain ⟨r, _, w, u, he, hc⟩ := zero_row_exhaustive s hb t ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hcount := (shortfall_count_weights s hb t ht2 w u he).1
  have hwt : 0 < s.wt (s.common w u) := by
    cases r <;> simp only [ZeroRow.counts] at hc <;> omega
  have hn : (s.common w u).Nonempty := by
    by_contra hn
    have hh := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hh, Setup.wt] at hwt
  obtain ⟨K, hK⟩ := hn
  obtain ⟨hKw, hKu⟩ := Finset.mem_inter.mp hK
  have hf := shortfall_common_attachment_two s t ht2 w u he K hKw hKu
  have hHs := (Finset.mem_filter.mp hKw).1
  have lower (x : V) : attachment G K x ≤ s.F x := by
    exact Finset.single_le_sum (f := fun M => attachment G M x)
      (fun _ _ => Nat.zero_le _) hHs
  have hp := (shortfall_portal_data s t ht2 w u he).1
  intro x hx
  simp only [hp, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hf.1.trans (lower x)
  · exact hf.2.trans (lower x)

/-- Full rows admit the pair tree with precisely the two portals as backbone.
This avoids needing any assertion about cross edges to interval interiors. -/
theorem zero_full_portal_tree (s : Setup G) {t : ℕ × ℕ}
    (ht : s.full t) :
    ∃ T, TreeOn G T ∧ 5 ≤ T.card ∧ s.portals t ⊆ T ∧
      ∀ z ∈ T, z ∉ s.portals t → ∃ H ∈ s.intervalSupport t, z ∈ H := by
  obtain ⟨w, u, R, hR⟩ := shortfall_shortest s t ht.1
  obtain ⟨hp, hwP, huP, hne, hsup⟩ := shortfall_portal_data s t ht.1 w u hR.1
  have he := (full_interval s t ht w u hR.1).1
  have hd : Disjoint ({w, u} : Finset V) s.P := by simp [hwP, huP]
  have hint : Anticomplete G (({w, u} : Finset V) \ {w, u}) s.P := by
    simp [Anticomplete]
  let A := s.intervalSupport t
  let E := fun H => optimalForest G H (mask G H w ∪ mask G H u)
  have hA : A ⊆ s.Hs := by
    intro H hH
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hH
    exact (Finset.mem_filter.mp hx).1
  have hs H := optimalForest_spec (G := G) H (mask G H w ∪ mask G H u)
  have hweight : ∀ H ∈ A, weight G H ≤ (E H).card := by
    intro H hH
    rw [(hs H).2.2]
    apply component_attachment H _ (Finset.mem_filter.mp (hA hH)).2.2.1
    · change H ∈ s.intervalSupport t at hH
      rw [hsup] at hH
      rcases Finset.mem_union.mp hH with hH | hH
      · exact (Finset.mem_filter.mp hH).2.mono Finset.subset_union_left
      · exact (Finset.mem_filter.mp hH).2.mono Finset.subset_union_right
    · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hh := shortfall_indexed_attachment s.P {w, u} A E hA (edge_tree he) hd
    (fun H _ => (hs H).1) (fun H _ => (hs H).2.1.1)
    (fun H hH => shortfall_pair_edge_count s.P H (E H) {w, u} w u
      (Finset.mem_filter.mp (hA hH)).2.1 (hs H).1 (by simp) (by simp) hint
      ((interval_rigidity s).2.2.1 t ht.1 w u hR.1) (hs H).2.1)
  refine ⟨{w, u} ∪ A.biUnion E, hh.1, ?_, ?_, ?_⟩
  · have hwt : s.wt A = 3 := by
      change s.wt (s.intervalSupport t) = 3
      have := ht.2
      dsimp [Setup.deficit] at this
      omega
    have hsum := Finset.sum_le_sum hweight
    change s.wt A ≤ _ at hsum
    rw [hh.2]
    simp only [Finset.card_insert_of_notMem (by simpa using hne : w ∉ ({u} : Finset V)),
      Finset.card_singleton]
    omega
  · rw [hp]; exact Finset.subset_union_left
  · intro z hz hn
    rw [hp] at hn
    obtain ⟨H, hH, hz⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hz).resolve_left hn)
    exact ⟨H, hH, (hs H).1 hz⟩

/-- Both the alpha root tree and the full-row pair tree have at least five
vertices, with all nonportal vertices in the recorded supports. -/
theorem zero_nonS₁_portal_tree (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ} {r : ZeroRow}
    (ht : zeroRow s t r) (hr : r ≠ .S₁) :
    ∃ T, TreeOn G T ∧ 5 ≤ T.card ∧
      ∀ z ∈ T, z ∉ s.portals t → ∃ H ∈ s.intervalSupport t, z ∈ H := by
  by_cases hα : r = .alpha
  · subst r
    obtain ⟨x, hx, T, hT, hc, _, _, hs⟩ := zero_alpha_root_tree s ht
    refine ⟨T, hT, by omega, ?_⟩
    intro z hz hn
    obtain ⟨H, hH, hzH⟩ := hs z hz (fun he => hn (he ▸ hx))
    exact ⟨H, Finset.mem_biUnion.mpr ⟨x, hx, hH⟩, hzH⟩
  · have hd := (zero_row_values s hb ht).2
    simp only [hr, hα, or_self, if_false] at hd
    obtain ⟨T, hT, hc, _, hs⟩ := zero_full_portal_tree s
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2, hd⟩
    exact ⟨T, hT, hc, hs⟩

/-- Separation of a four-tree and a five-tree contradicts the global bound. -/
theorem zero_separated_four_five (s : Setup G) {S T : Finset V}
    (hS : TreeOn G S) (hT : TreeOn G T) (hcS : 4 ≤ S.card) (hcT : 5 ≤ T.card)
    (ha : Anticomplete G S T) : False := by
  obtain ⟨x⟩ := hS.connected.nonempty
  obtain ⟨y⟩ := hT.connected.nonempty
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (S.product T)
    (fun p => G.dist p.1 p.2)
    ⟨(x.val, y.val), Finset.mem_product.mpr ⟨x.property, y.property⟩⟩
  obtain ⟨hpS, hpT⟩ := Finset.mem_product.mp hp
  have hne : p.1 ≠ p.2 := fun he => Finset.disjoint_left.mp ha.1 (he ▸ hpS) hpT
  have hd0 := dist_ne_zero_iff_ne_and_reachable.mpr ⟨hne, s.bad.1 p.1 p.2⟩
  have hd1 : G.dist p.1 p.2 ≠ 1 :=
    fun he => ha.2 p.1 hpS p.2 hpT (dist_eq_one_iff_adj.mp he)
  have hh := tree_separation s.bad.1 S T hS hT ha (G.dist p.1 p.2)
    ⟨p.1, hpS, p.2, hpT, rfl⟩
    (fun a ha b hb => hmin (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩))
  have hb := s.bad.2.2.1
  omega

/-- A root supported on H, with forest value at least three, forces every
non-S₁ positive interval disjoint from its root to meet H. -/
theorem zero_high_root_meets_nonS₁ (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (x : V) (H : Finset V)
    (hx : x ∉ s.P) (hH : H ∈ s.Hs) (hsx : s.support x = {H}) (hf : 3 ≤ s.F x)
    {t : ℕ × ℕ} {r : ZeroRow} (ht : zeroRow s t r) (hr : r ≠ .S₁)
    (hxp : x ∉ s.portals t) : H ∈ s.intervalSupport t := by
  by_contra hm
  have htI := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2.1
  have hHP := (Finset.mem_filter.mp hH).2.1
  have hsup (K : Finset V) (hK : K ∈ s.intervalSupport t) : K ∈ s.Hs := by
    obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hK
    exact (Finset.mem_filter.mp hy).1
  have hmiss (y : V) (hy : y ∈ s.portals t) : H ∉ s.support y := by
    intro hh
    exact hm (Finset.mem_biUnion.mpr ⟨y, hy, hh⟩)
  have hroot (y : V) (hy : y ∈ s.portals t) : ¬ G.Adj x y := by
    apply zero_disjoint_root_no_edge s x y hx (shortfall_portal_outside s htI hy)
      (fun he => hxp (he ▸ hy)) hf (zero_positive_portal_two s hb ht.1 y hy)
    rw [hsx]
    exact Finset.disjoint_singleton_left.mpr (hmiss y hy)
  have hforest (K : Finset V) (hK : K ∈ s.intervalSupport t) :
      ∀ z ∈ K, ¬ G.Adj x z := by
    intro z hz he
    have hmem : K ∈ s.support x := Finset.mem_filter.mpr
      ⟨hsup K hK, z, Finset.mem_filter.mpr ⟨hz, he⟩⟩
    have heq : K = H := by simpa [hsx] using hmem
    exact hm (heq ▸ hK)
  have hportal (y : V) (hy : y ∈ s.portals t) : ∀ z ∈ H, ¬ G.Adj z y := by
    intro z hz he
    exact hmiss y hy (Finset.mem_filter.mpr
      ⟨hH, z, Finset.mem_filter.mpr ⟨hz, he.symm⟩⟩)
  obtain ⟨S, hS, hcS, hxS, hSP, hs⟩ := shortfall_root_tree_supported s x hx
  have hSH : S ⊆ insert x H := by
    intro z hz
    by_cases he : z = x
    · simp [he]
    obtain ⟨K, hK, hzK⟩ := hs z hz he
    have heq : K = H := by simpa [hsx] using hK
    exact Finset.mem_insert_of_mem (heq ▸ hzK)
  obtain ⟨T, hT, hcT, hsT⟩ := zero_nonS₁_portal_tree s hb ht hr
  apply zero_separated_four_five s hS hT (by omega) hcT
  constructor
  · apply Finset.disjoint_left.mpr
    intro z hzS hzT
    rcases Finset.mem_insert.mp (hSH hzS) with hzx | hzH
    · subst z
      obtain ⟨K, hK, hxK⟩ := hsT x hzT hxp
      exact hx ((Finset.mem_filter.mp (hsup K hK)).2.1 hxK)
    · by_cases hzp : z ∈ s.portals t
      · exact shortfall_portal_outside s htI hzp (hHP hzH)
      obtain ⟨K, hK, hzK⟩ := hsT z hzT hzp
      exact Finset.disjoint_left.mp
        (components_anticomplete hH (hsup K hK) (fun he => hm (he.symm ▸ hK))).1 hzH hzK
  · intro a ha b hbT
    rcases Finset.mem_insert.mp (hSH ha) with hax | haH
    · subst a
      by_cases hbp : b ∈ s.portals t
      · exact hroot b hbp
      obtain ⟨K, hK, hbK⟩ := hsT b hbT hbp
      exact hforest K hK b hbK
    · by_cases hbp : b ∈ s.portals t
      · exact hportal b hbp a haH
      obtain ⟨K, hK, hbK⟩ := hsT b hbT hbp
      exact (components_anticomplete hH (hsup K hK)
        (fun he => hm (he.symm ▸ hK))).2 a haH b hbK

/-- The geometric comparison in the mixed S₁ case. -/
theorem zero_S₁_meets_nonS₁ (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t v : ℕ × ℕ}
    (ht : zeroRow s t .S₁) (hv : v ∈ s.positiveIntervals)
    (hv₁ : ¬ zeroRow s v .S₁) :
    ∀ H ∈ s.intervalSupport t, H ∈ s.intervalSupport v := by
  obtain ⟨H, heq, _, _, hi, _, x, hx, hsx, hf⟩ := zero_S₁_high_root s hb ht
  have hne : t ≠ v := fun he => hv₁ (he ▸ ht)
  have htI := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2.1
  have hvI := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1
  obtain ⟨r, hr⟩ := zero_row_exhaustive s hb v hv
  have hrv : r ≠ .S₁ := fun he => hv₁ (he ▸ hr)
  have hxp : x ∉ s.portals v := fun hh =>
    Finset.disjoint_left.mp (shortfall_portals_disjoint s t htI v hvI hne) hx hh
  have hh := zero_high_root_meets_nonS₁ s hb x H
    (shortfall_portal_outside s htI hx) (Finset.mem_filter.mp heq).1 hsx hf hr hrv hxp
  intro K hK
  have he : K = H := by simpa [hi] using hK
  exact he.symm ▸ hh

/-- Weight at most three allows at most one nonclique in a positive interval. -/
theorem zero_positive_nonclique_unique (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : t ∈ s.positiveIntervals) {H K : Finset V}
    (hH : H ∈ s.intervalSupport t) (hK : K ∈ s.intervalSupport t)
    (hnH : ¬ Clique G H) (hnK : ¬ Clique G K) : H = K := by
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hwt := (interval_budget s t ht2).1
  have hcount := shortfall_weight_count s hb (s.intervalSupport t)
    (by intro M hM; obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hM
        exact (Finset.mem_filter.mp hx).1)
  have hc : ((s.intervalSupport t).filter fun M => ¬ Clique G M).card ≤ 1 := by omega
  exact Finset.card_le_one.mp hc H (Finset.mem_filter.mpr ⟨hH, hnH⟩)
    K (Finset.mem_filter.mpr ⟨hK, hnK⟩)

/-- One distinguished common S₁ pair supplies an extra incidence beyond Nplus. -/
theorem zero_S₁_incidence_comparison (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .S₁) (H : Finset V)
    (heq : H ∈ s.equalityComponents) (hnc : ¬ Clique G H) (hw : weight G H = 2)
    (hcommon : H ∈ s.commonAt t)
    (hmeet : ∀ v ∈ s.positiveIntervals, H ∈ s.intervalSupport v) :
    2 * s.Nplus + 2 ≤ zeroSurplus s + 6 := by
  let f := fun v => (((s.portals v).filter fun x => H ∈ s.support x).card : ℤ)
  have hle : ∀ v ∈ s.positiveIntervals, s.net v ≤ f v :=
    fun v hv => zero_nonclique_incidence s hb v hv H hnc (hmeet v hv)
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
  have hinc := interval_incidence_count s t ht2.1 H
  rw [if_pos (hmeet t ht.1), if_pos ⟨ht2, hcommon⟩] at hinc
  have hval := (zero_row_values s hb ht).1
  simp only [reduceCtorEq, if_false] at hval
  have hbonus : s.net t + 1 ≤ f t := by dsimp [f]; rw [hinc]; norm_num; omega
  have hsum := Finset.sum_le_sum (s := s.positiveIntervals.erase t)
    (fun v hv => hle v (Finset.mem_erase.mp hv).2)
  have hsN := Finset.sum_erase_add s.positiveIntervals s.net ht.1
  have hsf := Finset.sum_erase_add s.positiveIntervals f ht.1
  have htotal : s.Nplus + 1 ≤ ∑ v ∈ s.positiveIntervals, f v := by
    change _ = s.Nplus at hsN
    omega
  have hsub : s.positiveIntervals ⊆ s.intervals :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsumI : (∑ v ∈ s.positiveIntervals, f v) ≤ ∑ v ∈ s.intervals, f v :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [f]; positivity)
  have hportal : (∑ v ∈ s.intervals, f v) = (s.portalIncidence H : ℤ) := by
    rw [portal_incidence_sum s H (Finset.mem_filter.mp heq).1]
    simp [f]
  have he := zero_surplus_component s hb H heq
  rw [hw] at he
  unfold Setup.sigma at he
  norm_num at he
  omega

/-- The S₁ subcase of the S₀ comparison follows from the mixed geometry,
without the zero-saturated accounting hypotheses. -/
theorem zero_S₀_meets_S₁ (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t v : ℕ × ℕ}
    (ht : zeroRow s t .S₀) (hv : zeroRow s v .S₁)
    (H : Finset V) (hH : H ∈ s.commonAt t) (hnc : ¬ Clique G H) :
    H ∈ s.intervalSupport v := by
  have ht₁ : ¬ zeroRow s t .S₁ := by
    intro ht₁
    have h0 := (zero_row_values s hb ht).1
    have h1 := (zero_row_values s hb ht₁).1
    simp at h0 h1
    omega
  obtain ⟨K, _, hKn, _, hKi, _⟩ := zero_S₁_support s hb hv
  have hKv : K ∈ s.intervalSupport v := by simp [hKi]
  have hKt := zero_S₁_meets_nonS₁ s hb hv ht.1 ht₁ K hKv
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
  obtain ⟨w, u, R, hR⟩ := shortfall_shortest s t ht2
  have hp := (shortfall_portal_data s t ht2 w u hR.1).1
  have hHt : H ∈ s.intervalSupport t := Finset.mem_biUnion.mpr
    ⟨w, by simp [hp], (Finset.mem_filter.mp hH).2 w (by simp [hp])⟩
  have he := zero_positive_nonclique_unique s hb ht.1 hHt hKt hnc hKn
  exact he.symm ▸ hKv

/-- Every positive row has a portal of forest value at least three. -/
theorem zero_positive_high_root (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : t ∈ s.positiveIntervals) : ∃ x ∈ s.portals t, 3 ≤ s.F x := by
  obtain ⟨r, hr⟩ := zero_row_exhaustive s hb t ht
  obtain ⟨_, w, u, he, hc⟩ := hr
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hp := (shortfall_portal_data s t ht2 w u he).1
  have hcounts := shortfall_count_weights s hb t ht2 w u he
  have hbud := portal_budgets s t ht2 w u he
  have hsum : 5 ≤ s.F w + s.F u := by
    by_cases hS : r = .S₀ ∨ r = .S₁
    · have hnc : 0 < (((s.common w u).filter fun H => ¬ Clique G H) ∩
          s.equalityComponents).card := by
        change 0 < (shortfallCounts s w u).e
        rcases hS with rfl | rfl <;> exact hc.1 ▸ Nat.zero_lt_one
      obtain ⟨H, hH⟩ := Finset.card_pos.mp hnc
      obtain ⟨hH, heq⟩ := Finset.mem_inter.mp hH
      obtain ⟨hcom, hn⟩ := Finset.mem_filter.mp hH
      have hHs := (Finset.mem_filter.mp heq).1
      have hw := shortfall_nonclique_weight s hb H hHs hn
      obtain ⟨hHw, hHu⟩ := Finset.mem_inter.mp hcom
      have hh := (shortfall_common_forest_boost s t ht2 w u he H hHw hHu).1
      have hwle : attachment G H w ≤ s.F w :=
        Finset.single_le_sum (f := fun M => attachment G M w) (fun _ _ => Nat.zero_le _) hHs
      have hule : attachment G H u ≤ s.F u :=
        Finset.single_le_sum (f := fun M => attachment G M u) (fun _ _ => Nat.zero_le _) hHs
      omega
    · change _ + _ + (shortfallCounts s w u).c ≤ _ ∧ _ ∧
        _ + _ + (shortfallCounts s w u).c ≤ _ ∧ _ at hbud
      cases r <;> simp only [ZeroRow.counts] at hc <;> simp_all <;> omega
  by_cases hw : 3 ≤ s.F w
  · exact ⟨w, by simp [hp], hw⟩
  · exact ⟨u, by simp [hp], by omega⟩

/-- Restrict the root forest sum to its nonempty masks. -/
theorem zero_root_sum (s : Setup G) (x : V) :
    s.F x = ∑ H ∈ s.support x, attachment G H x := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro H hH hn
  have he : mask G H x = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    exact fun hh => hn (Finset.mem_filter.mpr ⟨hH, hh⟩)
  simp only [attachment, he, forest_empty_mask]

/-- A root retaining three vertices in H must meet every positive interval
through H. If it has another support, that support is a clique with full mask
and value one; root cohesion excludes the high portal of a missing interval. -/
theorem zero_three_attachment_meets (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (x : V) (H : Finset V)
    (hx : x ∉ s.P) (hH : H ∈ s.support x) (hf : 3 ≤ attachment G H x)
    {t : ℕ × ℕ} {r : ZeroRow} (ht : zeroRow s t r) (hr : r ≠ .S₁)
    (hxp : x ∉ s.portals t) : H ∈ s.intervalSupport t := by
  have hHs := (Finset.mem_filter.mp hH).1
  have hF := zero_root_sum s x
  have hbound := root_budget s x hx
  have hsingle : attachment G H x ≤ s.F x :=
    Finset.single_le_sum (f := fun M => attachment G M x) (fun _ _ => Nat.zero_le _) hHs
  by_cases hs : s.support x = {H}
  · exact zero_high_root_meets_nonS₁ s hb x H hx hHs hs (by omega) ht hr hxp
  have hex : ((s.support x).erase H).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    exact hs (Finset.eq_singleton_iff_unique_mem.mpr ⟨hH, by
      intro K hK
      by_contra hne
      have := Finset.mem_erase.mpr ⟨hne, hK⟩
      simpa [he] using this⟩)
  obtain ⟨K, hK⟩ := hex
  have hKH := (Finset.mem_erase.mp hK).1
  have hKs := (Finset.mem_erase.mp hK).2
  have hpos : ∀ M ∈ s.support x, 1 ≤ attachment G M x := by
    intro M hM
    exact forest_pos (Finset.mem_filter.mp hM).2 (Finset.filter_subset _ _)
  have herase := Finset.sum_erase_add (s.support x) (fun M => attachment G M x) hH
  have hKle : attachment G K x ≤ ∑ M ∈ (s.support x).erase H, attachment G M x :=
    Finset.single_le_sum (f := fun M => attachment G M x) (fun _ _ => Nat.zero_le _) hK
  have hKpos := hpos K hKs
  have hKval : attachment G K x = 1 := by omega
  have hFval : s.F x = 4 := by omega
  have heq : (s.support x).erase H = {K} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hK, ?_⟩
    intro M hM
    by_contra hne
    have hsum := Finset.sum_erase_add ((s.support x).erase H)
      (fun L => attachment G L x) hK
    have hMle : attachment G M x ≤
        ∑ L ∈ ((s.support x).erase H).erase K, attachment G L x :=
      Finset.single_le_sum (f := fun M => attachment G M x) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hne, hM⟩)
    have hMpos := hpos M (Finset.mem_erase.mp hM).2
    omega
  have hcl := ((forest_value_one_iff K (mask G K x)
    (Finset.mem_filter.mp (Finset.mem_filter.mp hKs).1).2.2.1
    (Finset.mem_filter.mp hKs).2 (Finset.filter_subset _ _)).mp hKval).1
  by_contra hm
  obtain ⟨y, hy, hfy⟩ := zero_positive_high_root s hb ht.1
  have htI := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2.1
  have hyP := shortfall_portal_outside s htI hy
  have hne : x ≠ y := fun he => hxp (he ▸ hy)
  have hHy : H ∉ s.support y := fun hh => hm (Finset.mem_biUnion.mpr ⟨y, hy, hh⟩)
  have hmeet := zero_high_roots_meet s y x hyP hx hne.symm hfy (by omega)
  have hinter : s.support x ∩ s.support y = {K} := by
    have hsub : s.support x ∩ s.support y ⊆ {K} := by
      intro M hM
      have hMH : M ≠ H := fun he => hHy (he ▸ (Finset.mem_inter.mp hM).2)
      have hh := Finset.mem_erase.mpr ⟨hMH, (Finset.mem_inter.mp hM).1⟩
      simpa [heq] using hh
    apply Finset.Subset.antisymm hsub
    obtain ⟨M, hM⟩ := hmeet
    have hM' := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hM).2, (Finset.mem_inter.mp hM).1⟩
    have he : M = K := Finset.mem_singleton.mp (hsub hM')
    exact Finset.singleton_subset_iff.mpr (he ▸ hM')
  have hKy : K ∈ s.support y := (Finset.mem_inter.mp
    (show K ∈ s.support x ∩ s.support y by rw [hinter]; simp)).2
  have hKybound : attachment G K y ≤ 2 := by
    by_cases he : mask G K y = K
    · have hh := (forest_value_one_iff K (mask G K y)
        (Finset.mem_filter.mp (Finset.mem_filter.mp hKy).1).2.2.1
        (Finset.mem_filter.mp hKy).2 (Finset.filter_subset _ _)).mpr ⟨hcl, he⟩
      change forestNumber G K (mask G K y) ≤ 2
      omega
    · exact (clique_proper_mask K (mask G K y) hcl
        (Finset.mem_filter.mp hKy).2 (Finset.filter_subset _ _) he).le
  have hh := (support_overlap_roots s x y hx hyP hne).2
    (Or.inr (by rw [hinter]; simp))
  rw [hinter, Finset.sum_singleton, hKval, hFval] at hh
  split_ifs at hh <;> omega

/-- S₀ comparison (paper 366–400). The common-mask boost and root cohesion
exclude a missing interval; the single-support branch uses pair-tree separation. -/
theorem zero_S₀_missing_tree (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (t v : ℕ × ℕ)
    (ht : zeroRow s t .S₀) (hv : v ∈ s.positiveIntervals)
    (H : Finset V) (hH : H ∈ s.commonAt t) (hnc : ¬ Clique G H)
    (hmiss : H ∉ s.intervalSupport v) :
    ∃ T : Finset V, TreeOn G T ∧ 6 ≤ T.card := by
  by_cases hv₁ : zeroRow s v .S₁
  · exact (hmiss (zero_S₀_meets_S₁ s hb ht hv₁ H hH hnc)).elim
  · have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
    obtain ⟨_, w, u, he, _⟩ := ht
    obtain ⟨hp, hwP, huP, _, _⟩ := shortfall_portal_data s t ht2 w u he
    have hcommon : H ∈ s.common w u := (zero_commonAt s he) ▸ hH
    obtain ⟨hHw, hHu⟩ := Finset.mem_inter.mp hcommon
    have hweight := shortfall_nonclique_weight s hb H
      (Finset.mem_filter.mp hHw).1 hnc
    have hboost := (shortfall_common_forest_boost s t ht2 w u he H hHw hHu).1
    obtain ⟨r, hr⟩ := zero_row_exhaustive s hb v hv
    have hr₁ : r ≠ .S₁ := fun he => hv₁ (he ▸ hr)
    have htv : t ≠ v := by
      intro he
      exact hmiss (Finset.mem_biUnion.mpr ⟨w, he ▸ (by simp [hp]), hHw⟩)
    have hd := shortfall_portals_disjoint s t ht2.1 v
      (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1 htv
    have hwv : w ∉ s.portals v := fun hh => Finset.disjoint_left.mp hd (by simp [hp]) hh
    have huv : u ∉ s.portals v := fun hh => Finset.disjoint_left.mp hd (by simp [hp]) hh
    by_cases hw : 3 ≤ attachment G H w
    · exact (hmiss (zero_three_attachment_meets s hb w H hwP hHw hw hr hr₁ hwv)).elim
    · exact (hmiss (zero_three_attachment_meets s hb u H huP hHu (by omega) hr hr₁ huv)).elim

theorem zero_S₀_meets (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (t v : ℕ × ℕ)
    (ht : zeroRow s t .S₀) (hv : v ∈ s.positiveIntervals)
    (H : Finset V) (hH : H ∈ s.commonAt t) (hnc : ¬ Clique G H) :
    H ∈ s.intervalSupport v := by
  by_contra hm
  obtain ⟨T, hT, hc⟩ := zero_S₀_missing_tree s hb t v ht hv H hH hnc hm
  have hh := (card_le_largestInducedTreeSize hT).trans s.bad.2.2.1
  omega

/-- Sum the H-incidences: S₀ contributes four, S₁ four, deltaNC two. -/
theorem zero_S₀_comparison (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅)
    (t : ℕ × ℕ) (ht : zeroRow s t .S₀)
    (hmeet : ∀ H ∈ s.commonAt t, ¬ Clique G H →
      ∀ v ∈ s.positiveIntervals, H ∈ s.intervalSupport v) :
    2 * s.Nplus ≤ zeroSurplus s + 6 := by
  obtain ⟨H, hHt, hnc, hHeq, hwt⟩ := zero_S₀_anchor s hb ht
  have hHs := (Finset.mem_filter.mp hHeq).1
  have hp := portal_incidence_sum s H hHs
  have hsum : s.Nplus ≤ ∑ v ∈ s.positiveIntervals,
      (((s.portals v).filter fun x => H ∈ s.support x).card : ℤ) := by
    apply Finset.sum_le_sum
    intro v hv
    exact zero_nonclique_incidence s hb v hv H hnc (hmeet H hHt hnc v hv)
  have hsub : s.positiveIntervals ⊆ s.intervals :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hle : (∑ v ∈ s.positiveIntervals,
      ((s.portals v).filter fun x => H ∈ s.support x).card) ≤
      ∑ v ∈ s.intervals, ((s.portals v).filter fun x => H ∈ s.support x).card :=
    Finset.sum_le_sum_of_subset hsub
  have hcast : (∑ v ∈ s.positiveIntervals,
      (((s.portals v).filter fun x => H ∈ s.support x).card : ℤ)) ≤
      (s.portalIncidence H : ℤ) := by
    rw [hp]
    exact_mod_cast hle
  have he := zero_surplus_component s hb H hHeq
  rw [hwt] at he
  unfold Setup.sigma at he
  norm_num at he
  omega

/-- In the S₀ equality case the positive intervals exhaust all three
portal incidences of H, and every interval attains its incidence lower bound. -/
theorem zero_S₀_equality_incidence (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .S₀) (hN : s.Nplus = 3) (hE : zeroSurplus s = 0)
    (H : Finset V) (hH : H ∈ s.commonAt t) (hnc : ¬ Clique G H)
    (heq : H ∈ s.equalityComponents) :
    s.portalIncidence H = 3 ∧
    (∀ v ∈ s.positiveIntervals,
      (((s.portals v).filter fun x => H ∈ s.support x).card : ℤ) = s.net v) ∧
    (∀ v ∈ s.intervals, v ∉ s.positiveIntervals →
      ∀ x ∈ s.portals v, H ∉ s.support x) := by
  let f := fun v => (((s.portals v).filter fun x => H ∈ s.support x).card : ℤ)
  have hHs := (Finset.mem_filter.mp heq).1
  have hw := shortfall_nonclique_weight s hb H hHs hnc
  have hEbound := zero_surplus_component s hb H heq
  have hsig := component_sigma_nonneg s H hHs
  rw [hE, hw] at hEbound
  have hcard : s.portalIncidence H = 3 := by unfold Setup.sigma at *; norm_num at hEbound; omega
  have hsub : s.positiveIntervals ⊆ s.intervals :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hle : ∀ v ∈ s.positiveIntervals, s.net v ≤ f v := by
    intro v hv
    exact zero_nonclique_incidence s hb v hv H hnc (zero_S₀_meets s hb t v ht hv H hH hnc)
  have hsumI : (∑ v ∈ s.intervals, f v) = 3 := by
    have hh := portal_incidence_sum s H hHs
    dsimp [f]
    exact_mod_cast hh.symm.trans hcard
  have hsumP : (∑ v ∈ s.positiveIntervals, f v) = 3 := by
    have hlo := Finset.sum_le_sum hle
    change s.Nplus ≤ _ at hlo
    have hup := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun v _ _ => (show 0 ≤ f v by dsimp [f]; positivity))
    omega
  refine ⟨hcard, ?_, ?_⟩
  · intro v hv
    have hrest := Finset.sum_le_sum (s := s.positiveIntervals.erase v)
      (fun u hu => hle u (Finset.mem_erase.mp hu).2)
    have hsN := Finset.sum_erase_add s.positiveIntervals s.net hv
    have hsf := Finset.sum_erase_add s.positiveIntervals f hv
    change _ = s.Nplus at hsN
    have hvle := hle v hv
    change f v = s.net v
    omega
  · intro v hv hnv x hx hHx
    have hsub' : insert v s.positiveIntervals ⊆ s.intervals := Finset.insert_subset hv hsub
    have hup := Finset.sum_le_sum_of_subset_of_nonneg hsub'
      (fun v _ _ => (show 0 ≤ f v by dsimp [f]; positivity))
    rw [Finset.sum_insert hnv, hsumP, hsumI] at hup
    have hpos : 0 < f v := by
      have hh : 0 < ((s.portals v).filter fun x => H ∈ s.support x).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hHx⟩⟩
      dsimp [f]
      exact_mod_cast hh
    omega

/-- No S₁ interval can occur in the S₀ equality case: its two common
incidences exceed its unit net. -/
theorem zero_S₀_equality_no_S₁ (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .S₀) (hN : s.Nplus = 3) (hE : zeroSurplus s = 0) :
    zeroAbsent s .S₁ := by
  obtain ⟨H, hH, hn, heq, _⟩ := zero_S₀_anchor s hb ht
  have hi := zero_S₀_equality_incidence s hb ht hN hE H hH hn heq
  intro v hv
  obtain ⟨K, _, hKn, _, hKi, hKc⟩ := zero_S₁_support s hb hv
  have hHv := zero_S₀_meets s hb t v ht hv.1 H hH hn
  have hHK : H = K := by simpa [hKi] using hHv
  have hvc : H ∈ s.commonAt v := by simp [hHK, hKc]
  have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv.1).1).2
  have hinc := interval_incidence_count s v hv2.1 H
  rw [if_pos hHv, if_pos ⟨hv2, hvc⟩] at hinc
  have hval := (zero_row_values s hb hv).1
  have hiex := hi.2.1 v hv.1
  simp only [reduceCtorEq, if_false] at hval
  norm_num at hinc
  omega

/-- Exhausting the H boundary forces every residual hitting portal to miss H. -/
theorem zero_S₀_equality_residual_misses (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .S₀) (hN : s.Nplus = 3) (hE : zeroSurplus s = 0)
    (H : Finset V) (hH : H ∈ s.commonAt t) (hn : ¬ Clique G H)
    (heq : H ∈ s.equalityComponents) (D : Finset V) (hD : s.ResidualComponent D) :
    ∀ x ∈ s.Sall, (mask G D x).Nonempty → H ∉ s.support x := by
  have hi := zero_S₀_equality_incidence s hb ht hN hE H hH hn heq
  have hno := zero_S₀_equality_no_S₁ s hb ht hN hE
  intro x hx hm
  obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
  by_cases hvp : v ∈ s.positiveIntervals
  · obtain ⟨r, hr⟩ := zero_row_exhaustive s hb v hvp
    have hr₁ : r ≠ .S₁ := fun he => hno v (he ▸ hr)
    exact (zero_row_no_hits s hb D hD hr hr₁ x hxv hm).elim
  · exact hi.2.2 v hv hvp x hxv

/-- The three rows that can meet a nonclique. -/
theorem zero_nonclique_row_types (s : Setup G) {t : ℕ × ℕ} {r : ZeroRow}
    (ht : zeroRow s t r) (H : Finset V) (hH : H ∈ s.intervalSupport t)
    (hn : ¬ Clique G H) : r = .S₀ ∨ r = .S₁ ∨ r = .deltaNC := by
  obtain ⟨ht, w, u, he, hc⟩ := ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  rw [(shortfall_portal_data s t ht2 w u he).2.2.2.2] at hH
  have hpos : 0 < (shortfallCounts s w u).e + (shortfallCounts s w u).o +
      (shortfallCounts s w u).h₀ + (shortfallCounts s w u).h₁ := by
    have hsplit := Finset.card_inter_add_card_sdiff
      ((s.common w u).filter fun M => ¬ Clique G M) s.equalityComponents
    change (shortfallCounts s w u).e + (shortfallCounts s w u).o = _ at hsplit
    by_cases hw : H ∈ s.support w
    · by_cases hu : H ∈ s.support u
      · have hh : 0 < ((s.common w u).filter fun M => ¬ Clique G M).card :=
          Finset.card_pos.mpr
            ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hw, hu⟩, hn⟩⟩
        omega
      · have hh : 0 < (shortfallCounts s w u).h₀ :=
          Finset.card_pos.mpr ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw, hu⟩, hn⟩⟩
        omega
    · have hu := (Finset.mem_union.mp hH).resolve_left hw
      have hh : 0 < (shortfallCounts s w u).h₁ :=
        Finset.card_pos.mpr ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, hw⟩, hn⟩⟩
      omega
  cases r <;> simp only [ZeroRow.counts] at hc <;> simp_all <;> omega

/-- Equality leaves exactly the anchor and a single deltaNC interval. -/
theorem zero_S₀_equality_rows (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .S₀) (hN : s.Nplus = 3) (hE : zeroSurplus s = 0) :
    ∃ v, v ≠ t ∧ zeroRow s v .deltaNC ∧ s.positiveIntervals = {t, v} := by
  obtain ⟨H, hH, hn, _, _⟩ := zero_S₀_anchor s hb ht
  have hno := zero_S₀_equality_no_S₁ s hb ht hN hE
  have hnet : s.net t = 2 := by simpa using (zero_row_values s hb ht).1
  have hsum := Finset.sum_erase_add s.positiveIntervals s.net ht.1
  change _ = s.Nplus at hsum
  have hsumone : (∑ v ∈ s.positiveIntervals.erase t, s.net v) = 1 := by omega
  have hnonempty : (s.positiveIntervals.erase t).Nonempty := by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty] at hh
    simp [hh] at hsumone
  obtain ⟨v, hv⟩ := hnonempty
  obtain ⟨hne, hvp⟩ := Finset.mem_erase.mp hv
  have hpos (u) (hu : u ∈ s.positiveIntervals) : 1 ≤ s.net u := by
    have hh := (Finset.mem_filter.mp hu).2
    omega
  have hval : s.net v = 1 := by
    have hh := Finset.single_le_sum (f := s.net)
      (fun u hu => le_trans (by omega : (0 : ℤ) ≤ 1) (hpos u (Finset.mem_erase.mp hu).2)) hv
    have hh' := hpos v hvp
    omega
  obtain ⟨r, hr⟩ := zero_row_exhaustive s hb v hvp
  have htypes := zero_nonclique_row_types s hr H (zero_S₀_meets s hb t v ht hvp H hH hn) hn
  have hrow : zeroRow s v .deltaNC := by
    rcases htypes with rfl | rfl | rfl
    · have hh := (zero_row_values s hb hr).1
      simp at hh
      omega
    · exact (hno v hr).elim
    · exact hr
  have heq : s.positiveIntervals.erase t = {v} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hv, ?_⟩
    intro u hu
    by_contra hne'
    have hs := Finset.sum_erase_add (s.positiveIntervals.erase t) s.net hv
    have hule := Finset.single_le_sum (f := s.net)
      (fun z hz => le_trans (by omega : (0 : ℤ) ≤ 1)
        (hpos z (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2))
      (Finset.mem_erase.mpr ⟨hne', hu⟩)
    have hup := hpos u (Finset.mem_erase.mp hu).2
    omega
  refine ⟨v, hne, hrow, ?_⟩
  rw [← Finset.insert_erase ht.1, heq]

/-- The deltaNC row has one common clique and one exclusive nonclique.
The portal meeting the latter has forest value four. -/
theorem zero_deltaNC_support (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .deltaNC) (H : Finset V)
    (hH : H ∈ s.intervalSupport t) (hn : ¬ Clique G H) :
    ∃ K, K ∈ s.equalityComponents ∧ Clique G K ∧ K ≠ H ∧
      s.commonAt t = {K} ∧ s.intervalSupport t = {H, K} ∧
      ∃ y ∈ s.portals t, s.support y = {H, K} ∧ s.F y = 4 := by
  obtain ⟨ht, w, u, he, hc⟩ := ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  obtain ⟨hp, hwP, huP, hwu, hsup⟩ := shortfall_portal_data s t ht2 w u he
  have hcounts := shortfall_count_weights s hb t ht2 w u he
  have hcw : s.wt (s.common w u) = 1 := by
    simp only [ZeroRow.counts] at hc
    omega
  have hiw : s.wt (s.intervalSupport t) = 3 := by
    simp only [ZeroRow.counts] at hc
    omega
  have hCnon : (s.common w u).Nonempty := by
    by_contra hh
    simp [Finset.not_nonempty_iff_eq_empty.mp hh, Setup.wt] at hcw
  obtain ⟨K, hKset, hKw⟩ := shortfall_support_weight_one s _
    (Finset.inter_subset_left.trans (Finset.filter_subset _ _)) hCnon hcw.le
  change s.common w u = {K} at hKset
  have hKcom : K ∈ s.common w u := by rw [hKset]; simp
  obtain ⟨hKwS, hKuS⟩ := Finset.mem_inter.mp hKcom
  have hKs := (Finset.mem_filter.mp hKwS).1
  have hcl := (shortfall_weight_one_iff_clique s K hKs).mp hKw
  have hKH : K ≠ H := fun he => hn (he ▸ hcl)
  have hKi : K ∈ s.intervalSupport t := by rw [hsup]; exact Finset.mem_union_left _ hKwS
  have hHs : H ∈ s.Hs := by
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hH
    exact (Finset.mem_filter.mp hx).1
  have hHw := shortfall_nonclique_weight s hb H hHs hn
  have hsum := Finset.sum_erase_add (s.intervalSupport t) (weight G) hH
  change s.wt ((s.intervalSupport t).erase H) + weight G H = _ at hsum
  have herase := zero_weight_singleton s ((s.intervalSupport t).erase H)
    (by intro M hM; obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp (Finset.mem_erase.mp hM).2
        exact (Finset.mem_filter.mp hx).1)
    K (Finset.mem_erase.mpr ⟨hKH, hKi⟩) (by change _ = s.wt (s.intervalSupport t) at hsum; omega)
  have his : s.intervalSupport t = {H, K} := by rw [← Finset.insert_erase hH, herase]
  have hcommon : s.commonAt t = {K} := (zero_commonAt s he).trans hKset
  have htwo := shortfall_common_attachment_two s t ht2 w u he K hKwS hKuS
  have high (y : V) (hy : y ∈ s.portals t) (hHy : H ∈ s.support y)
      (hKy : K ∈ s.support y) (hKy2 : 2 ≤ attachment G K y) :
      s.support y = {H, K} ∧ s.F y = 4 := by
    have hs : s.support y = {H, K} := by
      apply Finset.Subset.antisymm
      · intro M hM
        rw [← his]
        exact Finset.mem_biUnion.mpr ⟨y, hy, hM⟩
      · exact Finset.insert_subset hHy (Finset.singleton_subset_iff.mpr hKy)
    have hHy2 : 2 ≤ attachment G H y := by
      have hh := component_attachment H (mask G H y)
        (Finset.mem_filter.mp hHs).2.2.1 (Finset.mem_filter.mp hHy).2
        (Finset.filter_subset _ _)
      change weight G H ≤ attachment G H y at hh
      omega
    have hf := zero_root_sum s y
    rw [hs, Finset.sum_insert (by simpa using hKH.symm), Finset.sum_singleton] at hf
    have hbound := root_budget s y (shortfall_portal_outside s ht2.1 hy)
    exact ⟨hs, by omega⟩
  refine ⟨K, Finset.mem_filter.mpr ⟨hKs,
    (clique_one_block s K hKs hcl).trans hKw.symm⟩, hcl, hKH, hcommon, his, ?_⟩
  rw [hsup] at hH
  rcases Finset.mem_union.mp hH with hH | hH
  · exact ⟨w, by simp [hp], high w (by simp [hp]) hH hKwS htwo.1⟩
  · exact ⟨u, by simp [hp], high u (by simp [hp]) hH hKuS htwo.2⟩

theorem zero_separated_three_five (s : Setup G) {S T : Finset V}
    (hS : TreeOn G S) (hT : TreeOn G T) (hcS : 3 ≤ S.card) (hcT : 5 ≤ T.card)
    (ha : Anticomplete G S T) : False := by
  obtain ⟨x⟩ := hS.connected.nonempty
  obtain ⟨y⟩ := hT.connected.nonempty
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (S.product T)
    (fun p => G.dist p.1 p.2)
    ⟨(x.val, y.val), Finset.mem_product.mpr ⟨x.property, y.property⟩⟩
  obtain ⟨hpS, hpT⟩ := Finset.mem_product.mp hp
  have hne : p.1 ≠ p.2 := fun he => Finset.disjoint_left.mp ha.1 (he ▸ hpS) hpT
  have hd0 := dist_ne_zero_iff_ne_and_reachable.mpr ⟨hne, s.bad.1 p.1 p.2⟩
  have hd1 : G.dist p.1 p.2 ≠ 1 :=
    fun he => ha.2 p.1 hpS p.2 hpT (dist_eq_one_iff_adj.mp he)
  have hh := tree_separation s.bad.1 S T hS hT ha (G.dist p.1 p.2)
    ⟨p.1, hpS, p.2, hpT, rfl⟩
    (fun a ha b hb => hmin (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩))
  have hb := s.bad.2.2.1
  omega

/-- A value-four root meets the support of every residual hitting portal.
The residual leaf raises even a value-one hitting root to a three-tree. -/
theorem zero_four_root_meets_residual (s : Setup G) (D : Finset V)
    (hD : s.ResidualComponent D) (y : V) (hy : y ∈ s.Sall)
    (hyP : y ∉ s.P) (hyF : s.F y = 4)
    (x : V) (hx : x ∈ s.Sall) (hit : (mask G D x).Nonempty) :
    (s.support y ∩ s.support x).Nonempty := by
  obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
  have hxP := shortfall_portal_outside s hv hxv
  have hxF : 1 ≤ s.F x := by
    obtain ⟨M, hM⟩ := shortfall_support_nonempty s v hv x hxv
    have hlo := forest_pos (G := G) (Finset.mem_filter.mp hM).2 (Finset.filter_subset _ _)
    have hle : attachment G M x ≤ s.F x := Finset.single_le_sum
      (f := fun K => attachment G K x) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mp hM).1
    change 1 ≤ attachment G M x at hlo
    omega
  obtain ⟨d, hd⟩ := hit
  obtain ⟨hdD, hxd⟩ := Finset.mem_filter.mp hd
  have hfree := shortfall_residual_free s D hD d hdD
  have hdP : d ∉ s.P := fun hh => hfree.1 (Finset.mem_union_left _ hh)
  have hdy : d ≠ y := fun he => hfree.1 (Finset.mem_union_right _ (he ▸ hy))
  have hyd : ¬ G.Adj y d := saturated_root_no_free_neighbor s y hyP hyF d hdy hdP hfree.2
  have hyx : y ≠ x := fun he => hyd (he.symm ▸ hxd)
  by_contra hm
  have hdis := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hm)
  have hxy : ¬ G.Adj y x := by
    intro he
    have hh := (support_overlap_roots s y x hyP hxP hyx).2 (Or.inl he)
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdis, Finset.sum_empty, if_pos he, hyF] at hh
    omega
  have root_miss (a b : V) (hd : Disjoint (s.support a) (s.support b))
      (M : Finset V) (hM : M ∈ s.support b) (z : V) (hz : z ∈ M) : ¬ G.Adj a z := by
    intro he
    exact Finset.disjoint_left.mp hd
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hM).1, z,
        Finset.mem_filter.mpr ⟨hz, he⟩⟩) hM
  have d_miss (z : V) (hz : z ∈ s.P) : ¬ G.Adj d z := by
    intro he
    have hh : z ∈ mask G s.P d := Finset.mem_filter.mpr ⟨hz, he⟩
    simpa [hfree.2] using hh
  obtain ⟨S, hS, hcS, hyS, hSP, hsS⟩ := shortfall_root_tree_supported s y hyP
  obtain ⟨T, hT, hcT, hdT, hxT, hsT⟩ := shortfall_residual_root_tree s D hD x d hx hxP hdD hxd
  have hcomp (M N : Finset V) (hM : M ∈ s.support y) (hN : N ∈ s.support x) :
      Anticomplete G M N := components_anticomplete
    (Finset.mem_filter.mp hM).1 (Finset.mem_filter.mp hN).1
    (fun he => Finset.disjoint_left.mp hdis hM (he.symm ▸ hN))
  have hant : Anticomplete G S T := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro z hzS hzT
      by_cases hzd : z = d
      · rcases Finset.mem_insert.mp (hSP hzS) with he | hp
        · exact hdy (hzd.symm.trans he)
        · exact hdP (hzd ▸ hp)
      by_cases hzx : z = x
      · rcases Finset.mem_insert.mp (hSP hzS) with he | hp
        · exact hyx (he.symm.trans hzx)
        · exact hxP (hzx ▸ hp)
      obtain ⟨N, hN, hzN⟩ := hsT z hzT hzd hzx
      by_cases hzy : z = y
      · exact hyP (hzy ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hN).1).2.1 hzN)
      obtain ⟨M, hM, hzM⟩ := hsS z hzS hzy
      exact Finset.disjoint_left.mp (hcomp M N hM hN).1 hzM hzN
    · intro a ha b hb
      by_cases hay : a = y
      · subst a
        by_cases hbd : b = d
        · simpa [hbd] using hyd
        by_cases hbx : b = x
        · simpa [hbx] using hxy
        obtain ⟨N, hN, hbN⟩ := hsT b hb hbd hbx
        exact root_miss y x hdis N hN b hbN
      obtain ⟨M, hM, haM⟩ := hsS a ha hay
      have haP := (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).2.1 haM
      by_cases hbd : b = d
      · subst b
        exact fun he => d_miss a haP he.symm
      by_cases hbx : b = x
      · subst b
        exact fun he => root_miss x y hdis.symm M hM a haM he.symm
      obtain ⟨N, hN, hbN⟩ := hsT b hb hbd hbx
      exact (hcomp M N hM hN).2 a haM b hbN
  exact zero_separated_three_five s hT hS (by omega) (by omega)
    ⟨hant.1.symm, fun a ha b hb he => hant.2 b hb a ha he.symm⟩

/-- Equality leaves one S₀ and one deltaNC. Their exhausted H-boundary
forces all residual hits onto the common clique of deltaNC (paper 404–420). -/
theorem zero_S₀_equality_hits (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅)
    (t : ℕ × ℕ) (ht : zeroRow s t .S₀)
    (hN : s.Nplus = 3) (hE : zeroSurplus s = 0) (hD : s.Delta = 0) : False := by
  obtain ⟨v, hvt, hv, hrows⟩ := zero_S₀_equality_rows s hb ht hN hE
  obtain ⟨H, hH, hnc, heq, hweight⟩ := zero_S₀_anchor s hb ht
  have hmiss := zero_S₀_equality_residual_misses s hb ht hN hE H hH hnc heq
  obtain ⟨K, hKeq, hKcl, hKH, hKcom, hvs, y, hyv, hys, hyF⟩ :=
    zero_deltaNC_support s hb hv H (zero_S₀_meets s hb t v ht hv.1 H hH hnc) hnc
  have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv.1).1).2
  have hyS : y ∈ s.Sall := Finset.mem_biUnion.mpr ⟨v, hv2.1, hyv⟩
  obtain ⟨D, hDres⟩ := shortfall_residual_exists s
  have hDb := shortfall_residual_boundary s D hDres
  have hKs := (Finset.mem_filter.mp hKeq).1
  have hKw := (shortfall_weight_one_iff_clique s K hKs).mpr hKcl
  have hsur := zero_surplus_component s hb K hKeq
  have hbound : s.portalIncidence K ≤ 3 := by
    rw [hE, hKw] at hsur
    unfold Setup.sigma at hsur
    norm_num at hsur
    omega
  have hits (x : V) (hx : x ∈ boundary G D) : x ∈ s.Sall ∧ K ∈ s.support x := by
    rw [hDb.1] at hx
    obtain ⟨hx, hm⟩ := Finset.mem_filter.mp hx
    have hHx := hmiss D hDres x hx hm
    obtain ⟨M, hM⟩ := zero_four_root_meets_residual s D hDres y hyS
      (shortfall_portal_outside s hv2.1 hyv) hyF x hx hm
    obtain ⟨hMy, hMx⟩ := Finset.mem_inter.mp hM
    rw [hys] at hMy
    rcases Finset.mem_insert.mp hMy with rfl | hMK
    · exact (hHx hMx).elim
    · exact ⟨hx, (Finset.mem_singleton.mp hMK) ▸ hMx⟩
  have hdis : Disjoint (boundary G D) (s.portals v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxv
    rw [hDb.1] at hx
    exact zero_row_no_hits s hb D hDres hv (by decide) x hxv (Finset.mem_filter.mp hx).2
  have hsub : boundary G D ∪ s.portals v ⊆ boundary G K ∩ s.Sall := by
    intro x hx
    have hxK : x ∈ s.Sall ∧ K ∈ s.support x := by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hits x hx
      · refine ⟨Finset.mem_biUnion.mpr ⟨v, hv2.1, hx⟩, ?_⟩
        have hh : K ∈ s.commonAt v := by rw [hKcom]; simp
        exact (Finset.mem_filter.mp hh).2 x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxK.1
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hxK.2).2
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
      z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩, hxK.1⟩
    intro hxK'
    exact shortfall_portal_outside s hi hxi ((Finset.mem_filter.mp hKs).2.1 hxK')
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hcard
  obtain ⟨_, w, u, he, _⟩ := hv
  obtain ⟨hp, _, _, hwu, _⟩ := shortfall_portal_data s v hv2 w u he
  have hp2 : (s.portals v).card = 2 := by simp [hp, hwu]
  change _ ≤ s.portalIncidence K at hcard
  omega

/-- Corrected mixed S₁ comparison. The alpha branch needs its five-vertex
root tree, not its four-vertex pair tree; other rows use pair trees. -/
theorem zero_mixed_S₁_comparison (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅)
    (h₀ : zeroAbsent s .S₀) (t v : ℕ × ℕ)
    (ht : zeroRow s t .S₁) (hv : v ∈ s.positiveIntervals) (hv₁ : ¬ zeroRow s v .S₁) :
    2 * s.Nplus + 2 ≤ zeroSurplus s + 6 := by
  obtain ⟨H, heq, hnc, hw, hi, hcom⟩ := zero_S₁_support s hb ht
  have hHt : H ∈ s.intervalSupport t := by simp [hi]
  have hHv := zero_S₁_meets_nonS₁ s hb ht hv hv₁ H hHt
  apply zero_S₁_incidence_comparison s hb ht H heq hnc hw (by simp [hcom])
  intro u hu
  by_cases hu₁ : zeroRow s u .S₁
  · obtain ⟨K, _, hKn, _, hKi, _⟩ := zero_S₁_support s hb hu₁
    have hKu : K ∈ s.intervalSupport u := by simp [hKi]
    have hKv := zero_S₁_meets_nonS₁ s hb hu₁ hv hv₁ K hKu
    have he := zero_positive_nonclique_unique s hb hv hHv hKv hnc hKn
    exact he.symm ▸ hKu
  · exact zero_S₁_meets_nonS₁ s hb ht hu hu₁ H hHt

/-- A singleton interval support contains the path vertices immediately
before and after the interval. These are the ends of its flanking blocks. -/
theorem zero_single_support_bracket (s : Setup G) {t : ℕ × ℕ}
    (ht : t ∈ s.intervals) (H : Finset V) (hs : s.intervalSupport t = {H}) :
    ∃ hi : 0 < t.1, ∃ hj : t.2 < s.Q₀.length,
      s.Q₀[t.1 - 1]'(by have := (Finset.mem_filter.mp ht).2.1; omega) ∈ H ∧
      s.Q₀[t.2] ∈ H := by
  have hr : Setup.IsRun s.Q₀ (s.W \ s.P) t.1 t.2 := (Finset.mem_filter.mp ht).2
  have hij := hr.1
  have hjle := hr.2.1
  have hi : t.1 < s.Q₀.length := by omega
  have hlen := (shortfall_interval_length s t ht).1
  have hhead : (s.interval t).head? = some s.Q₀[t.1] := by
    simp [Setup.interval, List.head?_take, List.head?_drop,
      List.getElem?_eq_getElem hi, show t.2 - t.1 ≠ 0 by omega]
  have hlast : (s.interval t).getLast? = some s.Q₀[t.2 - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [hlen]; omega)]
    simp only [hlen]
    simp only [Setup.interval, List.getElem_take, List.getElem_drop]
    congr 2
    omega
  have hfirstP : s.Q₀[0] ∈ s.P := by
    apply closure_endpoint_mem (Closure.base (G := G) (q₀ := s.Q₀))
    exact Or.inl (by simp [List.head?_eq_getElem?, List.getElem?_eq_getElem (show 0 < s.Q₀.length by omega)])
  have hlastP : s.Q₀[s.Q₀.length - 1] ∈ s.P := by
    apply closure_endpoint_mem (Closure.base (G := G) (q₀ := s.Q₀))
    exact Or.inr (by simp [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show s.Q₀.length - 1 < s.Q₀.length by omega)])
  have hi0 : 0 < t.1 := by
    by_contra hn
    exact (Finset.mem_sdiff.mp (hr.2.2.1 0 (by omega) (by omega) (by omega))).2 hfirstP
  have hjl : t.2 < s.Q₀.length := by
    by_contra hn
    exact (Finset.mem_sdiff.mp (hr.2.2.1 (s.Q₀.length - 1) (by omega)
      (by omega) (by omega))).2 hlastP
  have hprev : s.Q₀[t.1 - 1] ∈ s.P := by
    by_contra hn
    exact hr.2.2.2.1 (t.1 - 1) (by omega) (by omega)
      (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem (by omega)), hn⟩)
  have hnext : s.Q₀[t.2] ∈ s.P := by
    by_contra hn
    exact hr.2.2.2.2 hjl
      (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hjl), hn⟩)
  have hc := List.isChain_iff_getElem.mp s.cover.path_valid.2.2
  change ∀ i (h : i + 1 < s.Q₀.length), G.Adj s.Q₀[i] s.Q₀[i + 1] at hc
  have in_H (x z : V) (hx : x ∈ s.portals t) (hz : z ∈ s.P) (he : G.Adj x z) : z ∈ H := by
    obtain ⟨M, hM, hzM⟩ := component_cover s.P z hz
    have hm : M ∈ s.intervalSupport t := Finset.mem_biUnion.mpr ⟨x, hx,
      Finset.mem_filter.mpr ⟨hM, z, Finset.mem_filter.mpr ⟨hzM, he⟩⟩⟩
    have heq : M = H := by simpa [hs] using hm
    exact heq ▸ hzM
  refine ⟨hi0, hjl, ?_, ?_⟩
  · apply in_H s.Q₀[t.1] s.Q₀[t.1 - 1] (by simp [Setup.portals, hhead]) hprev
    have hh := (hc (t.1 - 1) (by omega)).symm
    simpa only [show t.1 - 1 + 1 = t.1 by omega] using hh
  · apply in_H s.Q₀[t.2 - 1] s.Q₀[t.2] (by simp [Setup.portals, hlast]) hnext
    have hh := hc (t.2 - 1) (by omega)
    simpa only [show t.2 - 1 + 1 = t.2 by omega] using hh

/-- A component supporting an S₁ interval and containing neither path
endpoint has four distinct boundary portals: its common pair and two flanks. -/
theorem zero_S₁_four_portals (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .S₁) (H : Finset V) (hs : s.intervalSupport t = {H})
    (hfirst : ∀ x, s.Q₀.head? = some x → x ∉ H)
    (hlast : ∀ x, s.Q₀.getLast? = some x → x ∉ H) :
    4 ≤ s.portalIncidence H := by
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
  have hr : Setup.IsRun s.Q₀ (s.W \ s.P) t.1 t.2 := (Finset.mem_filter.mp ht2.1).2
  have hij := hr.1
  have hjle := hr.2.1
  obtain ⟨hi0, hjl, hprev, hnext⟩ := zero_single_support_bracket s ht2.1 H hs
  obtain ⟨a, b, hab, hai, hib⟩ := exists_run_index (by omega) hprev
  obtain ⟨c, d, hcd, hcj, hjd⟩ := exists_run_index hjl hnext
  have hab' := hab.1
  have hb' := hab.2.1
  have hcd' := hcd.1
  have hd' := hcd.2.1
  have ha0 : 0 < a := by
    by_contra hh
    have hzero : a = 0 := by omega
    exact hfirst s.Q₀[0] (by simp [List.head?_eq_getElem?, List.getElem?_eq_getElem (show 0 < s.Q₀.length by omega)])
      (hab.2.2.1 0 (by omega) (by omega) (by omega))
  have hdl : d < s.Q₀.length := by
    by_contra hh
    exact hlast s.Q₀[s.Q₀.length - 1]
      (by simp [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show s.Q₀.length - 1 < s.Q₀.length by omega)])
      (hcd.2.2.1 (s.Q₀.length - 1) (by omega) (by omega) (by omega))
  obtain ⟨M, hMeq, hMn, hMw, hMs, hMc⟩ := zero_S₁_support s hb ht
  have hMH : M = H := by simpa [hs] using (show M ∈ s.intervalSupport t by rw [hMs]; simp)
  subst M
  have hHs := (Finset.mem_filter.mp hMeq).1
  have hHP := (Finset.mem_filter.mp hHs).2.1
  have hc := List.isChain_iff_getElem.mp s.cover.path_valid.2.2
  change ∀ i (h : i + 1 < s.Q₀.length), G.Adj s.Q₀[i] s.Q₀[i + 1] at hc
  have boundary_mem (x z : V) (hx : x ∉ H) (hz : z ∈ H) (he : G.Adj x z) :
      x ∈ boundary G H ∩ s.Sall := by
    have hxP : x ∉ s.P := fun hh => hx ((Finset.mem_filter.mp hHs).2.2.2 z hz x hh he.symm)
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, z, hz, he⟩, ?_⟩
    exact boundary_mem_portals s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxP, z, hHP hz, he⟩)
  have hleft : s.Q₀[a - 1] ∈ boundary G H ∩ s.Sall := by
    apply boundary_mem s.Q₀[a - 1] s.Q₀[a]
      (hab.2.2.2.1 _ (by omega) (by omega)) (hab.2.2.1 _ (by omega) le_rfl hab.1)
    simpa only [show a - 1 + 1 = a by omega] using hc (a - 1) (by omega)
  have hright : s.Q₀[d] ∈ boundary G H ∩ s.Sall := by
    apply boundary_mem s.Q₀[d] s.Q₀[d - 1] (hcd.2.2.2.2 hdl)
      (hcd.2.2.1 _ (by omega) (by omega) (by omega))
    simpa only [show d - 1 + 1 = d by omega] using (hc (d - 1) (by omega)).symm
  obtain ⟨_, w, u, he, _⟩ := ht
  have hpdata := shortfall_portal_data s t ht2 w u he
  have pair_mem (x : V) (hx : x ∈ s.portals t) : x ∈ boundary G H ∩ s.Sall := by
    have hHx := (Finset.mem_filter.mp (show H ∈ s.commonAt t by rw [hMc]; simp)).2 x hx
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hHx).2
    exact boundary_mem x z (fun hh => shortfall_portal_outside s ht2.1 hx (hHP hh))
      (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
  have hpw : w ∈ s.portals t := by simp [hpdata.1]
  have hpu : u ∈ s.portals t := by simp [hpdata.1]
  have outside_ne (k : ℕ) (hk : k < s.Q₀.length) (hout : k < t.1 ∨ t.2 ≤ k)
      (x : V) (hx : x ∈ s.portals t) : s.Q₀[k] ≠ x := by
    obtain ⟨i, hi, hti, hit, he⟩ := shortfall_interval_index s t x (shortfall_portal_mem s t hx)
    intro h
    have hh := (List.Nodup.getElem_inj_iff s.cover.path_valid.2.1).mp (h.trans he.symm)
    omega
  have hlw := outside_ne (a - 1) (by omega) (Or.inl (by omega)) w hpw
  have hlu := outside_ne (a - 1) (by omega) (Or.inl (by omega)) u hpu
  have hrw := outside_ne d hdl (Or.inr (by omega)) w hpw
  have hru := outside_ne d hdl (Or.inr (by omega)) u hpu
  have hlr : s.Q₀[a - 1] ≠ s.Q₀[d] := by
    intro he
    have hh := (List.Nodup.getElem_inj_iff s.cover.path_valid.2.1).mp he
    omega
  have hsub : {s.Q₀[a - 1], s.Q₀[d], w, u} ⊆ boundary G H ∩ s.Sall := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hleft
    · exact hright
    · exact pair_mem _ hpw
    · exact pair_mem _ hpu
  have hh := Finset.card_le_card hsub
  simpa [Setup.portalIncidence, hlr, hlw, hlu, hrw, hru, hpdata.2.2.2.1] using hh

/-- Sum the flanking-incidence bound over the S₁ components. A component
used once contributes at least two surplus units unless it contains a path
endpoint; there are at most two such exceptions. Components used at least
twice contribute a nonpositive term to Nplus minus the surplus. -/
theorem zero_all_S₁_flanking (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅)
    (hall : ∀ t ∈ s.positiveIntervals, zeroRow s t .S₁) :
    ∃ h : ℤ, 0 ≤ h ∧ 3 + s.Delta ≤ h - 2 * max 0 (h - 2) := by
  let f : (ℕ × ℕ) → Finset V := fun t =>
    if h : t ∈ s.positiveIntervals then Classical.choose (zero_S₁_support s hb (hall t h)) else ∅
  have hf (t : ℕ × ℕ) (ht : t ∈ s.positiveIntervals) :
      f t ∈ s.equalityComponents ∧ ¬ Clique G (f t) ∧ weight G (f t) = 2 ∧
      s.intervalSupport t = {f t} ∧ s.commonAt t = {f t} := by
    simp only [f, dif_pos ht]
    exact Classical.choose_spec (zero_S₁_support s hb (hall t ht))
  let A := s.positiveIntervals.image f
  let k := fun H => (s.positiveIntervals.filter fun t => f t = H).card
  have hAs : A ⊆ s.equalityComponents := by
    intro H hH
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hH
    exact (hf t ht).1
  have hdata (H : Finset V) (hH : H ∈ A) :
      1 ≤ k H ∧ weight G H = 2 ∧
      ∃ t ∈ s.positiveIntervals, s.intervalSupport t = {H} := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hH
    exact ⟨Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩,
      (hf t ht).2.2.1, t, ht, (hf t ht).2.2.2.1⟩
  have hN : s.Nplus = ∑ H ∈ A, (k H : ℤ) := by
    have hn : s.Nplus = (s.positiveIntervals.card : ℤ) := by
      unfold Setup.Nplus
      calc
        _ = ∑ t ∈ s.positiveIntervals, (1 : ℤ) := Finset.sum_congr rfl (fun t ht => by
          simpa using (zero_row_values s hb (hall t ht)).1)
        _ = _ := by simp
    rw [hn]
    exact_mod_cast Finset.card_eq_sum_card_image f s.positiveIntervals
  have hbase (H : Finset V) (hH : H ∈ A) : 2 * k H ≤ s.portalIncidence H := by
    have hle : k H ≤ s.commonCount H := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, ?_⟩
      rw [(hf t ht).2.2.2.2, he]
      simp
    have hh := common_count_bound s H (Finset.mem_filter.mp (hAs hH)).1
    omega
  have hE : (∑ H ∈ A, 2 * s.sigma H) ≤ zeroSurplus s := by
    have hlo : (∑ H ∈ A, 2 * s.sigma H) =
        ∑ H ∈ A, (weight G H : ℤ) * s.sigma H := by
      apply Finset.sum_congr rfl
      intro H hH
      rw [(hdata H hH).2.1]
      norm_num
    rw [hlo]
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hAs
      (fun H hH _ => mul_nonneg (show (0 : ℤ) ≤ weight G H by positivity)
        (component_sigma_nonneg s H (Finset.mem_filter.mp hH).1))
    have hnon : 0 ≤ ∑ H ∈ s.Hs \ s.equalityComponents, s.phi H :=
      Finset.sum_nonneg (fun H hH => strict_component_surplus s hb H hH)
    unfold zeroSurplus
    omega
  have hlen : 0 < s.Q₀.length := by have := s.path_long; change 2 ≤ s.Q₀.length at this; omega
  let x := s.Q₀[0]'hlen
  let y := s.Q₀[s.Q₀.length - 1]'(by omega)
  have hxend : s.Q₀.head? = some x := by simp [x, List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]
  have hyend : s.Q₀.getLast? = some y := by
    simp [y, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show s.Q₀.length - 1 < s.Q₀.length by omega)]
  have hxP : x ∈ s.P := closure_endpoint_mem (Closure.base (G := G) (q₀ := s.Q₀)) (Or.inl hxend)
  have hyP : y ∈ s.P := closure_endpoint_mem (Closure.base (G := G) (q₀ := s.Q₀)) (Or.inr hyend)
  obtain ⟨X, hX, hxX⟩ := component_cover (G := G) s.P x hxP
  obtain ⟨Y, hY, hyY⟩ := component_cover (G := G) s.P y hyP
  let B := A.filter fun H => k H = 1
  let C := B.filter fun H => x ∉ H ∧ y ∉ H
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hCB : C ⊆ B := Finset.filter_subset _ _
  have hCA : C ⊆ A := hCB.trans hBA
  have hflank (H : Finset V) (hH : H ∈ C) : 1 ≤ s.sigma H := by
    obtain ⟨hHB, hxH, hyH⟩ := Finset.mem_filter.mp hH
    obtain ⟨_, _, t, ht, hs⟩ := hdata H (hBA hHB)
    have hh := zero_S₁_four_portals s hb (hall t ht) H hs
      (fun z hz => (Option.some.inj (hxend.symm.trans hz)) ▸ hxH)
      (fun z hz => (Option.some.inj (hyend.symm.trans hz)) ▸ hyH)
    unfold Setup.sigma
    omega
  have hex : (B \ C).card ≤ 2 := by
    have hsub : B \ C ⊆ {X, Y} := by
      intro H hH
      obtain ⟨hHB, hHC⟩ := Finset.mem_sdiff.mp hH
      have hHs := (Finset.mem_filter.mp (hAs (hBA hHB))).1
      have he (z : V) (Z : Finset V) (hZ : Z ∈ s.Hs) (hzZ : z ∈ Z) (hzH : z ∈ H) : H = Z := by
        by_contra hn
        exact Finset.disjoint_left.mp (components_anticomplete hHs hZ hn).1 hzH hzZ
      by_cases hxH : x ∈ H
      · simp [he x X hX hxX hxH]
      · have hyH : y ∈ H := by
          by_contra hh
          exact hHC (Finset.mem_filter.mpr ⟨hHB, hxH, hh⟩)
        simp [he y Y hY hyY hyH]
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by simp))
  have hpoint (H : Finset V) (hH : H ∈ A) :
      (k H : ℤ) - 2 * s.sigma H ≤
        (if H ∈ B then 1 else 0) - 2 * (if H ∈ C then 1 else 0) := by
    have hsig := component_sigma_nonneg s H (Finset.mem_filter.mp (hAs hH)).1
    by_cases hHC : H ∈ C
    · have hk : k H = 1 := (Finset.mem_filter.mp (hCB hHC)).2
      have hh := hflank H hHC
      simp only [if_pos hHC, if_pos (hCB hHC), hk, Nat.cast_one]
      omega
    · simp only [if_neg hHC, mul_zero, sub_zero]
      by_cases hHB : H ∈ B
      · have hk := (Finset.mem_filter.mp hHB).2
        simp only [if_pos hHB, hk, Nat.cast_one]
        omega
      · have hk : k H ≠ 1 := fun hh => hHB (Finset.mem_filter.mpr ⟨hH, hh⟩)
        have hkpos := (hdata H hH).1
        have hh := hbase H hH
        simp only [if_neg hHB]
        unfold Setup.sigma
        omega
  have hsum := Finset.sum_le_sum hpoint
  have hcount (Z : Finset (Finset V)) (hZ : Z ⊆ A) :
      (∑ H ∈ A, if H ∈ Z then (1 : ℤ) else 0) = Z.card := by
    rw [← Finset.sum_filter]
    have he : A.filter (fun H => H ∈ Z) = Z := by
      ext H
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hh => ⟨hZ hh, hh⟩⟩
    rw [he]
    simp
  rw [Finset.sum_sub_distrib, ← hN, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hcount B hBA, hcount C hCA] at hsum
  rw [← Finset.mul_sum] at hE
  have hpart := Finset.card_sdiff_add_card_eq_card hCB
  have hi := (zero_accounting s hb ha).1
  refine ⟨(B.card : ℤ), Int.natCast_nonneg _, ?_⟩
  have hCnon : (0 : ℤ) ≤ C.card := Int.natCast_nonneg _
  have hBC : (B.card : ℤ) - 2 ≤ C.card := by omega
  have hmax : max 0 ((B.card : ℤ) - 2) ≤ C.card := max_le hCnon hBC
  omega

end K3

-- Axiom audit of the shared zero-case declarations.
#print axioms K3.zero_delta_nonneg
#print axioms K3.zero_accounting
#print axioms K3.zero_positive_nonempty
#print axioms K3.zero_row_exhaustive
#print axioms K3.zero_row_values
#print axioms K3.zero_commonAt
#print axioms K3.zero_S₀_anchor
#print axioms K3.zero_one_clique_high_root
#print axioms K3.zero_nonclique_incidence
#print axioms K3.zero_surplus_component
#print axioms K3.zero_alpha_root_tree
#print axioms K3.zero_full_row_tree
#print axioms K3.zero_row_no_hits
#print axioms K3.zero_S₀_missing_tree
#print axioms K3.zero_S₀_meets
#print axioms K3.zero_S₀_comparison
#print axioms K3.zero_S₀_equality_hits
#print axioms K3.zero_mixed_S₁_comparison
#print axioms K3.zero_all_S₁_flanking

-- sfzeroA helper audit.
#print axioms K3.zero_weight_singleton
#print axioms K3.zero_S₁_support
#print axioms K3.zero_S₁_high_root
#print axioms K3.zero_disjoint_root_no_edge
#print axioms K3.zero_high_roots_meet
#print axioms K3.zero_positive_portal_two
#print axioms K3.zero_full_portal_tree
#print axioms K3.zero_nonS₁_portal_tree
#print axioms K3.zero_separated_four_five
#print axioms K3.zero_high_root_meets_nonS₁
#print axioms K3.zero_S₁_meets_nonS₁
#print axioms K3.zero_positive_nonclique_unique
#print axioms K3.zero_S₁_incidence_comparison
#print axioms K3.zero_S₀_meets_S₁

#print axioms K3.zero_positive_high_root
#print axioms K3.zero_root_sum
#print axioms K3.zero_three_attachment_meets

#print axioms K3.zero_S₀_equality_incidence
#print axioms K3.zero_S₀_equality_no_S₁
#print axioms K3.zero_S₀_equality_residual_misses

#print axioms K3.zero_nonclique_row_types
#print axioms K3.zero_S₀_equality_rows

#print axioms K3.zero_deltaNC_support

#print axioms K3.zero_separated_three_five
#print axioms K3.zero_four_root_meets_residual

#print axioms K3.zero_single_support_bracket
#print axioms K3.zero_S₁_four_portals

