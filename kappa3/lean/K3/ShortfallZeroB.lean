/- Local support and incidence tools for the a = 0 clique-anchor cases.
   Paper: sec2_structure.tex:484–637. -/
import K3.ShortfallZeroBase

namespace K3.ZeroB
open SimpleGraph
open scoped Classical
set_option maxHeartbeats 800000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Incidences into a fixed component family, counting both portals separately. -/
noncomputable def incidences (s : Setup G) (A : Finset (Finset V)) (t : ℕ × ℕ) : ℤ :=
  ∑ H ∈ A, (((s.portals t).filter fun x => H ∈ s.support x).card : ℤ)

/-- In the absence of S₀ every positive interval has net one. -/
theorem positive_net_one (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (h₀ : zeroAbsent s .S₀)
    {t : ℕ × ℕ} (ht : t ∈ s.positiveIntervals) : s.net t = 1 := by
  obtain ⟨r, hr⟩ := zero_row_exhaustive s hb t ht
  have hn : r ≠ .S₀ := by intro he; subst r; exact h₀ t hr
  simpa [hn] using (zero_row_values s hb hr).1

theorem positive_net_card (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (h₀ : zeroAbsent s .S₀) :
    s.Nplus = (s.positiveIntervals.card : ℤ) := by
  unfold Setup.Nplus
  calc
    _ = ∑ _t ∈ s.positiveIntervals, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact positive_net_one s hb h₀ ht
    _ = _ := by simp

/-- A family of cliques contributes the sum of its excess incidences to E.
No no-join result is needed: hb and positive block count imply b = 1. -/
theorem clique_surplus (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H)
    (A : Finset (Finset V)) (hA : A ⊆ s.Hs)
    (hcl : ∀ H ∈ A, Clique G H) :
    (∑ H ∈ A, s.sigma H) ≤ zeroSurplus s := by
  have hw : ∀ H ∈ A, weight G H = 1 := fun H hH =>
    (shortfall_weight_one_iff_clique s H (hA hH)).mpr (hcl H hH)
  have heq : A ⊆ s.equalityComponents := by
    intro H hH
    have hp := component_block_pos s (hA hH)
    have hle := hb H (hA hH)
    exact Finset.mem_filter.mpr ⟨hA hH, by rw [hw H hH] at *; omega⟩
  have hs : (∑ H ∈ A, s.sigma H) =
      ∑ H ∈ A, (weight G H : ℤ) * s.sigma H := by
    apply Finset.sum_congr rfl
    intro H hH
    simp [hw H hH]
  rw [hs]
  have hle : (∑ H ∈ A, (weight G H : ℤ) * s.sigma H) ≤
      ∑ H ∈ s.equalityComponents, (weight G H : ℤ) * s.sigma H := by
    apply Finset.sum_le_sum_of_subset_of_nonneg heq
    intro H hH _
    exact mul_nonneg (by positivity)
      (component_sigma_nonneg s H (Finset.mem_filter.mp hH).1)
  have hn := Finset.sum_nonneg (fun H hH => strict_component_surplus s hb H hH)
  unfold zeroSurplus
  omega

/-- Counting incidences over any subfamily of intervals loses only nonnegative terms. -/
theorem incidence_sum_cap (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H)
    (A : Finset (Finset V)) (hA : A ⊆ s.Hs)
    (hcl : ∀ H ∈ A, Clique G H)
    (B : Finset (ℕ × ℕ)) (hB : B ⊆ s.intervals) :
    (∑ t ∈ B, incidences s A t) ≤ 3 * (A.card : ℤ) + zeroSurplus s := by
  have hi : (∑ t ∈ B, incidences s A t) ≤
      ∑ H ∈ A, (s.portalIncidence H : ℤ) := by
    unfold incidences
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro H hH
    have hn := Finset.sum_le_sum_of_subset (f := fun t =>
      ((s.portals t).filter fun x => H ∈ s.support x).card) hB
    rw [← portal_incidence_sum s H (hA hH)] at hn
    exact_mod_cast hn
  have hs := clique_surplus s hb A hA hcl
  have hid : (∑ H ∈ A, (s.portalIncidence H : ℤ)) =
      (∑ H ∈ A, s.sigma H) + 3 * (A.card : ℤ) := by
    simp [Setup.sigma, Finset.sum_sub_distrib, mul_comm]
  omega

/-- The common counting step for all four anchor comparisons. The anchor
supplies a incidences and every other positive interval supplies at least two. -/
theorem anchor_comparison (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (h₀ : zeroAbsent s .S₀)
    (A : Finset (Finset V)) (hA : A ⊆ s.Hs)
    (hcl : ∀ H ∈ A, Clique G H)
    (t : ℕ × ℕ) (ht : t ∈ s.positiveIntervals) (a : ℤ)
    (hanchor : a ≤ incidences s A t)
    (hother : ∀ v ∈ s.positiveIntervals, v ≠ t → 2 ≤ incidences s A v) :
    2 * s.Nplus ≤ zeroSurplus s + 3 * (A.card : ℤ) + 2 - a := by
  have hcap := incidence_sum_cap s hb A hA hcl s.positiveIntervals
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hsum : (∑ v ∈ s.positiveIntervals.erase t, (2 : ℤ)) ≤
      ∑ v ∈ s.positiveIntervals.erase t, incidences s A v := by
    apply Finset.sum_le_sum
    intro v hv
    exact hother v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1
  have he := Finset.sum_erase_add s.positiveIntervals (incidences s A) ht
  have hc := Finset.card_erase_add_one ht
  have hn := positive_net_card s hb h₀
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcast : ((s.positiveIntervals.erase t).card : ℤ) + 1 =
      (s.positiveIntervals.card : ℤ) := by exact_mod_cast hc
  omega

/-- Cohesion is unconditional for root forest values at least four and three:
the separation alternative already exceeds the allowed tree order. -/
theorem high_root_overlap (s : Setup G) (x y : V)
    (hx : x ∉ s.P) (hy : y ∉ s.P) (hne : x ≠ y)
    (hfx : s.F x = 4) (hfy : 3 ≤ s.F y) :
    (s.F x : ℤ) + s.F y - 3 ≤
      ∑ H ∈ s.support x ∩ s.support y,
        (attachment G H x + attachment G H y : ℕ) := by
  have hbudget := root_budget s y hy
  have hco := support_overlap_roots s x y hx hy hne
  have hmeet := hco.1 (by omega)
  have hov := hco.2 hmeet
  split_ifs at hov <;> omega

/-- Two value-four roots cannot share just one component whose values
at both roots are at most two. This is the paper's overlap-five step. -/
theorem high_roots_two_shared (s : Setup G) (x y : V)
    (hx : x ∉ s.P) (hy : y ∉ s.P) (hne : x ≠ y)
    (hfx : s.F x = 4) (hfy : s.F y = 4)
    (hval : ∀ H ∈ s.support x ∩ s.support y,
      attachment G H x ≤ 2 ∧ attachment G H y ≤ 2) :
    2 ≤ (s.support x ∩ s.support y).card := by
  have hov := high_root_overlap s x y hx hy hne hfx (by omega)
  have hsum : (∑ H ∈ s.support x ∩ s.support y,
      (attachment G H x + attachment G H y : ℕ)) ≤
      4 * (s.support x ∩ s.support y).card := by
    calc
      _ ≤ ∑ _H ∈ s.support x ∩ s.support y, 4 := by
        apply Finset.sum_le_sum
        intro H hH
        obtain ⟨h₁, h₂⟩ := hval H hH
        omega
      _ = _ := by simp [mul_comm]
  rw [hfx, hfy] at hov
  have hsumZ : (∑ H ∈ s.support x ∩ s.support y,
      (attachment G H x + attachment G H y : ℤ)) ≤
      4 * ((s.support x ∩ s.support y).card : ℤ) := by exact_mod_cast hsum
  norm_num at hov
  omega

/-- The support of an interval consists of endpoint components. -/
theorem interval_support_subset (s : Setup G) (t : ℕ × ℕ) :
    s.intervalSupport t ⊆ s.Hs := by
  intro H hH
  obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hH
  exact (Finset.mem_filter.mp hx).1

/-- Common components occur in the interval support. -/
theorem common_subset (s : Setup G) {t : ℕ × ℕ} {w u : V}
    (he : Ends (s.interval t) w u) : s.commonAt t ⊆ s.intervalSupport t := by
  rw [zero_commonAt s he]
  intro H hH
  apply Finset.mem_biUnion.mpr
  refine ⟨w, ?_, (Finset.mem_inter.mp hH).1⟩
  simp [Setup.portals, he.1, he.2]

/-- In a clique family total weight is its cardinality. -/
theorem clique_weight_card (s : Setup G) (A : Finset (Finset V))
    (hA : A ⊆ s.Hs) (hcl : ∀ H ∈ A, Clique G H) : s.wt A = A.card := by
  unfold Setup.wt
  calc
    _ = ∑ _H ∈ A, 1 := by
      apply Finset.sum_congr rfl
      intro H hH
      exact (shortfall_weight_one_iff_clique s H (hA hH)).mpr (hcl H hH)
    _ = _ := by simp

/-- Internal anchor count: each component contributes once and each common
component contributes once more. -/
theorem self_incidences (s : Setup G) {t : ℕ × ℕ} (ht : s.type2 t) :
    incidences s (s.intervalSupport t) t =
      (s.intervalSupport t).card + (s.commonAt t).card := by
  obtain ⟨w, u, R, hR⟩ := shortfall_shortest s t ht
  have hsub := common_subset s hR.1
  have hi : ∀ H ∈ s.intervalSupport t,
      (((s.portals t).filter fun x => H ∈ s.support x).card : ℤ) =
        1 + if H ∈ s.commonAt t then 1 else 0 := by
    intro H hH
    have hh := interval_incidence_count s t ht.1 H
    rw [if_pos hH] at hh
    by_cases hc : H ∈ s.commonAt t
    · rw [if_pos ⟨ht, hc⟩] at hh
      simp [hc, hh]
    · rw [if_neg (by tauto)] at hh
      simp [hc, hh]
  unfold incidences
  simp_rw [Finset.sum_congr rfl hi, Finset.sum_add_distrib]
  simp [Finset.inter_eq_right.mpr hsub]

/-- For alpha, deltaCL and beta all supported components are cliques. -/
theorem clique_row_support (s : Setup G) {t : ℕ × ℕ} {r : ZeroRow}
    (ht : zeroRow s t r) (hr : r = .alpha ∨ r = .deltaCL ∨ r = .beta) :
    ∀ H ∈ s.intervalSupport t, Clique G H := by
  obtain ⟨ht, w, u, he, hc⟩ := ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hsup := (shortfall_portal_data s t ht2 w u he).2.2.2.2
  have hzero : (shortfallCounts s w u).e = 0 ∧ (shortfallCounts s w u).o = 0 ∧
      (shortfallCounts s w u).h₀ = 0 ∧ (shortfallCounts s w u).h₁ = 0 := by
    rcases hr with rfl | rfl | rfl <;> simp only [ZeroRow.counts] at hc <;> tauto
  intro H hH
  by_contra hnc
  have hcommon : H ∉ s.common w u := by
    intro hm
    have hmem : H ∈ (s.common w u).filter (fun H => ¬ Clique G H) :=
      Finset.mem_filter.mpr ⟨hm, hnc⟩
    by_cases heq : H ∈ s.equalityComponents
    · have hp := Finset.card_pos.mpr ⟨H, Finset.mem_inter.mpr ⟨hmem, heq⟩⟩
      change 0 < (shortfallCounts s w u).e at hp
      omega
    · have hp := Finset.card_pos.mpr ⟨H, Finset.mem_sdiff.mpr ⟨hmem, heq⟩⟩
      change 0 < (shortfallCounts s w u).o at hp
      omega
  have hw : H ∉ s.exclusive w u := by
    intro hm
    have hp : 0 < ((s.exclusive w u).filter fun H => ¬ Clique G H).card :=
      Finset.card_pos.mpr ⟨H, Finset.mem_filter.mpr ⟨hm, hnc⟩⟩
    change 0 < (shortfallCounts s w u).h₀ at hp
    omega
  have hu : H ∉ s.exclusive u w := by
    intro hm
    have hp : 0 < ((s.exclusive u w).filter fun H => ¬ Clique G H).card :=
      Finset.card_pos.mpr ⟨H, Finset.mem_filter.mpr ⟨hm, hnc⟩⟩
    change 0 < (shortfallCounts s w u).h₁ at hp
    omega
  rw [hsup] at hH
  simp only [Setup.common, Setup.exclusive, Finset.mem_inter, Finset.mem_sdiff,
    Finset.mem_union] at *
  tauto

/-- The clique anchors have four self-incidences; alpha has two support
components and deltaCL/beta have three. The common cardinality is also retained. -/
theorem clique_row_counts (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ} {r : ZeroRow}
    (ht : zeroRow s t r) (hr : r = .alpha ∨ r = .deltaCL ∨ r = .beta) :
    (s.intervalSupport t).card = (if r = .alpha then 2 else 3) ∧
    (s.commonAt t).card = (if r = .alpha then 2 else 1) ∧
    incidences s (s.intervalSupport t) t = 4 := by
  have hcl := clique_row_support s ht hr
  obtain ⟨ht, w, u, he, hc⟩ := ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hcw := clique_weight_card s (s.intervalSupport t) (interval_support_subset s t) hcl
  have hsub := common_subset s he
  have hcc := clique_weight_card s (s.commonAt t)
    (hsub.trans (interval_support_subset s t)) (fun H hH => hcl H (hsub hH))
  have hw := shortfall_count_weights s hb t ht2 w u he
  rw [← zero_commonAt s he] at hw
  have hi := self_incidences s ht2
  rcases hr with rfl | rfl | rfl <;> simp only [ZeroRow.counts] at hc <;>
    simp <;> omega

/-- The alpha comparison reduces precisely to two incidences from each
other positive interval into the two anchor cliques. -/
theorem alpha_comparison_of_local (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (h₀ : zeroAbsent s .S₀)
    (t : ℕ × ℕ) (ht : zeroRow s t .alpha)
    (hlocal : ∀ v ∈ s.positiveIntervals, v ≠ t →
      2 ≤ incidences s (s.intervalSupport t) v) :
    2 * s.Nplus ≤ zeroSurplus s + 4 := by
  have hh := clique_row_counts s hb ht (Or.inl rfl)
  have h := anchor_comparison s hb h₀ (s.intervalSupport t) (interval_support_subset s t)
    (clique_row_support s ht (Or.inl rfl)) t ht.1 4 (by omega) hlocal
  simp only [↓reduceIte] at hh
  rw [hh.1] at h
  norm_num at h
  omega

/-- The identical counting step for a three-clique anchor. -/
theorem three_clique_comparison_of_local (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (h₀ : zeroAbsent s .S₀)
    {r : ZeroRow} (hr : r = .deltaCL ∨ r = .beta)
    (t : ℕ × ℕ) (ht : zeroRow s t r)
    (hlocal : ∀ v ∈ s.positiveIntervals, v ≠ t →
      2 ≤ incidences s (s.intervalSupport t) v) :
    2 * s.Nplus ≤ zeroSurplus s + 7 := by
  have hh := clique_row_counts s hb ht (Or.inr hr)
  have h := anchor_comparison s hb h₀ (s.intervalSupport t) (interval_support_subset s t)
    (clique_row_support s ht (Or.inr hr)) t ht.1 4 (by omega) hlocal
  have hne : r ≠ .alpha := by rcases hr with rfl | rfl <;> decide
  simp only [hne, ↓reduceIte] at hh
  rw [hh.1] at h
  norm_num at h
  omega

/-- Clique forest values never exceed two, including empty and full masks. -/
theorem clique_attachment_le_two {K : Finset V} (hK : Clique G K) (x : V) :
    attachment G K x ≤ 2 := by
  apply Finset.sup_le
  intro E hE
  obtain ⟨he, hf⟩ := Finset.mem_filter.mp hE
  have hs := Finset.mem_powerset.mp he
  exact clique_acyclic_card_le_two (fun a ha b hb => hK a (hs ha) b (hs hb)) hf.1

/-- Double counting incidences by portals instead of components. -/
theorem incidences_by_portals (s : Setup G) (A : Finset (Finset V)) (t : ℕ × ℕ) :
    incidences s A t = ∑ x ∈ s.portals t, ((A ∩ s.support x).card : ℤ) := by
  classical
  simp only [incidences, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
    Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp

/-- A single portal gives a lower bound on an interval's incidence count. -/
theorem portal_incidence_le (s : Setup G) (A : Finset (Finset V)) (t : ℕ × ℕ)
    (x : V) (hx : x ∈ s.portals t) :
    ((A ∩ s.support x).card : ℤ) ≤ incidences s A t := by
  rw [incidences_by_portals]
  exact Finset.single_le_sum (f := fun y => ((A ∩ s.support y).card : ℤ))
    (fun _ _ => by positivity) hx

/-- Each remaining positive row has a value-four portal or both portal
values at least three. This retains the beta alternative without choosing
an orientation for its exclusive components. -/
theorem clique_common_root_values (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H)
    (h₀ : zeroAbsent s .S₀) (h₁ : zeroAbsent s .S₁)
    {t : ℕ × ℕ} (ht : t ∈ s.positiveIntervals) :
    (∃ x ∈ s.portals t, s.F x = 4) ∨ (∀ x ∈ s.portals t, 3 ≤ s.F x) := by
  obtain ⟨r, hr⟩ := zero_row_exhaustive s hb t ht
  have hn₀ : r ≠ .S₀ := by intro h; subst r; exact h₀ t hr
  have hn₁ : r ≠ .S₁ := by intro h; subst r; exact h₁ t hr
  obtain ⟨_, w, u, he, hc⟩ := hr
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hp := (shortfall_portal_data s t ht2 w u he).1
  have hw := shortfall_count_weights s hb t ht2 w u he
  have hf := portal_budgets s t ht2 w u he
  have hcdef : ((s.common w u).filter (Clique G)).card = (shortfallCounts s w u).c := rfl
  rw [hcdef] at hf
  by_cases hFw : s.F w = 4
  · exact Or.inl ⟨w, by simp [hp], hFw⟩
  by_cases hFu : s.F u = 4
  · exact Or.inl ⟨u, by simp [hp], hFu⟩
  right
  dsimp only at hw
  have hboth : 3 ≤ s.F w ∧ 3 ≤ s.F u := by
    cases r
    · exact (hn₀ rfl).elim
    · exact (hn₁ rfl).elim
    all_goals simp only [ZeroRow.counts] at hc
    all_goals omega
  intro x hx
  simp only [hp, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hboth.1
  · exact hboth.2

/-- A value-four portal of a clique anchor forces at least two incidences
from any other clique-common positive interval. -/
theorem high_clique_anchor_local (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H)
    (h₀ : zeroAbsent s .S₀) (h₁ : zeroAbsent s .S₁)
    {t : ℕ × ℕ} (ht : t ∈ s.positiveIntervals)
    (hcl : ∀ H ∈ s.intervalSupport t, Clique G H)
    (x : V) (hx : x ∈ s.portals t) (hFx : s.F x = 4)
    {v : ℕ × ℕ} (hv : v ∈ s.positiveIntervals) (hne : v ≠ t) :
    2 ≤ incidences s (s.intervalSupport t) v := by
  have htI := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hvI := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
  have hxP := shortfall_portal_outside s htI hx
  have hxs : s.support x ⊆ s.intervalSupport t := fun H hH =>
    Finset.mem_biUnion.mpr ⟨x, hx, hH⟩
  have hd := shortfall_portals_disjoint s t htI v hvI (Ne.symm hne)
  have hxy : ∀ y ∈ s.portals v, x ≠ y := by
    intro y hy he
    exact Finset.disjoint_left.mp hd hx (he ▸ hy)
  have rootmeet (y : V) (hy : y ∈ s.portals v) (hFy : 3 ≤ s.F y) :
      (s.intervalSupport t ∩ s.support y).Nonempty := by
    have hov := high_root_overlap s x y hxP (shortfall_portal_outside s hvI hy)
      (hxy y hy) hFx hFy
    by_contra hn
    have hem : s.support x ∩ s.support y = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro H hH
      exact hn ⟨H, Finset.mem_inter.mpr ⟨hxs (Finset.mem_inter.mp hH).1,
        (Finset.mem_inter.mp hH).2⟩⟩
    rw [hem, Finset.sum_empty, hFx] at hov
    omega
  rcases clique_common_root_values s hb h₀ h₁ hv with ⟨y, hy, hFy⟩ | hFy
  · have htwo := high_roots_two_shared s x y hxP (shortfall_portal_outside s hvI hy)
      (hxy y hy) hFx hFy (fun H hH =>
        ⟨clique_attachment_le_two (hcl H (hxs (Finset.mem_inter.mp hH).1)) x,
         clique_attachment_le_two (hcl H (hxs (Finset.mem_inter.mp hH).1)) y⟩)
    have hcard := Finset.card_le_card (show s.support x ∩ s.support y ⊆
        s.intervalSupport t ∩ s.support y from fun H hH =>
          Finset.mem_inter.mpr ⟨hxs (Finset.mem_inter.mp hH).1, (Finset.mem_inter.mp hH).2⟩)
    have hle := portal_incidence_le s (s.intervalSupport t) v y hy
    omega
  · rw [incidences_by_portals]
    have hsum : (∑ _y ∈ s.portals v, (1 : ℤ)) ≤
        ∑ y ∈ s.portals v, ((s.intervalSupport t ∩ s.support y).card : ℤ) := by
      apply Finset.sum_le_sum
      intro y hy
      exact_mod_cast Finset.card_pos.mpr (rootmeet y hy (hFy y hy))
    have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    obtain ⟨w, u, R, hR⟩ := shortfall_shortest s v hv2
    obtain ⟨hp, _, _, hwu, _⟩ := shortfall_portal_data s v hv2 w u hR.1
    simpa [hp, hwu] using hsum

/-- The alpha anchor has a high portal, as seen directly from its two
common cliques and the root budget. -/
theorem alpha_high (s : Setup G) {t : ℕ × ℕ} (ht : zeroRow s t .alpha) :
    ∃ x ∈ s.portals t, s.F x = 4 := by
  obtain ⟨ht, w, u, he, hc⟩ := ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hf := portal_budgets s t ht2 w u he
  have hcc : ((s.common w u).filter (Clique G)).card = 2 := hc.2.2.1
  have hsum : (s.common w u).card ≤ s.wt (s.common w u) := by
    calc
      _ = ∑ _H ∈ s.common w u, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun H hH => shortfall_weight_pos s
        (Finset.mem_filter.mp (Finset.mem_inter.mp hH).1).1)
  have hcard := Finset.card_le_card (Finset.filter_subset (Clique G) (s.common w u))
  rw [hcc] at hf hcard
  exact ⟨w, by simp [Setup.portals, he.1, he.2], by omega⟩

/-- Paper's two-clique alpha comparison. -/
theorem zero_alpha_comparison (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅)
    (h₀ : zeroAbsent s .S₀) (h₁ : zeroAbsent s .S₁)
    (t : ℕ × ℕ) (ht : zeroRow s t .alpha) :
    2 * s.Nplus ≤ zeroSurplus s + 4 := by
  obtain ⟨x, hx, hFx⟩ := alpha_high s ht
  apply alpha_comparison_of_local s hb h₀ t ht
  intro v hv hne
  exact high_clique_anchor_local s hb h₀ h₁ ht.1
    (clique_row_support s ht (Or.inl rfl)) x hx hFx hv hne

/-- The deltaCL root on the two exclusive cliques has forest value four. -/
theorem deltaCL_high (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .deltaCL) : ∃ x ∈ s.portals t, s.F x = 4 := by
  obtain ⟨ht, w, u, he, hc⟩ := ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hf := portal_budgets s t ht2 w u he
  have hw := shortfall_count_weights s hb t ht2 w u he
  dsimp only at hw
  have hcc : ((s.common w u).filter (Clique G)).card = (shortfallCounts s w u).c := rfl
  rw [hcc] at hf
  have hp : s.portals t = {w, u} := by simp [Setup.portals, he.1, he.2]
  simp only [ZeroRow.counts] at hc
  by_cases hFw : s.F w = 4
  · exact ⟨w, by simp [hp], hFw⟩
  exact ⟨u, by simp [hp], by omega⟩

/-- Paper's three-clique deltaCL incidence comparison. -/
theorem zero_deltaCL_comparison (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅)
    (h₀ : zeroAbsent s .S₀) (h₁ : zeroAbsent s .S₁)
    (hnc : zeroAbsent s .deltaNC) (hα : zeroAbsent s .alpha)
    (t : ℕ × ℕ) (ht : zeroRow s t .deltaCL) :
    2 * s.Nplus ≤ zeroSurplus s + 7 := by
  obtain ⟨x, hx, hFx⟩ := deltaCL_high s hb ht
  apply three_clique_comparison_of_local s hb h₀ (Or.inl rfl) t ht
  intro v hv hne
  exact high_clique_anchor_local s hb h₀ h₁ ht.1
    (clique_row_support s ht (Or.inr (Or.inl rfl))) x hx hFx hv hne

/-- In every clique-common row the common family contains a clique. -/
theorem row_common_clique (s : Setup G) {t : ℕ × ℕ} {r : ZeroRow}
    (ht : zeroRow s t r) (h₀ : r ≠ .S₀) (h₁ : r ≠ .S₁) :
    ∃ K ∈ s.commonAt t, Clique G K := by
  obtain ⟨_, w, u, he, hc⟩ := ht
  have hpos : 0 < ((s.common w u).filter (Clique G)).card := by
    change 0 < (shortfallCounts s w u).c
    cases r
    · exact (h₀ rfl).elim
    · exact (h₁ rfl).elim
    all_goals simp only [ZeroRow.counts] at hc
    all_goals omega
  obtain ⟨K, hK⟩ := Finset.card_pos.mp hpos
  obtain ⟨hK, hcl⟩ := Finset.mem_filter.mp hK
  exact ⟨K, (zero_commonAt s he).symm ▸ hK, hcl⟩

/-- The two-unit common clique leaves at most two units for any nonclique
at a portal. Together with the clique bound this bounds every attachment. -/
theorem row_attachment_le_two (s : Setup G) {t : ℕ × ℕ} {r : ZeroRow}
    (ht : zeroRow s t r) (h₀ : r ≠ .S₀) (h₁ : r ≠ .S₁)
    {x : V} (hx : x ∈ s.portals t) {H : Finset V} (hH : H ∈ s.support x) :
    attachment G H x ≤ 2 := by
  by_cases hcl : Clique G H
  · exact clique_attachment_le_two hcl x
  obtain ⟨K, hK, hKcl⟩ := row_common_clique s ht h₀ h₁
  obtain ⟨ht, w, u, he, _⟩ := ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hp := (shortfall_portal_data s t ht2 w u he).1
  rw [zero_commonAt s he] at hK
  have hKx : K ∈ s.support x := by
    simp only [hp, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (Finset.mem_inter.mp hK).1
    · exact (Finset.mem_inter.mp hK).2
  have hKtwo : 2 ≤ attachment G K x := by
    have hh := shortfall_common_attachment_two s t ht2 w u he K
      (Finset.mem_inter.mp hK).1 (Finset.mem_inter.mp hK).2
    simp only [hp, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hh.1
    · exact hh.2
  have hne : H ≠ K := fun he => hcl (he ▸ hKcl)
  have hsum := Finset.sum_le_sum_of_subset (f := fun L => attachment G L x)
    (show {H, K} ⊆ s.Hs from Finset.insert_subset (Finset.mem_filter.mp hH).1
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hKx).1))
  rw [Finset.sum_pair hne] at hsum
  have hf := root_budget s x (shortfall_portal_outside s ht2.1 hx)
  change attachment G H x + attachment G K x ≤ s.F x at hsum
  omega

/-- DeltaNC has exactly one supported clique, its common clique. Its common
family is a singleton. These assertions do not select an orientation. -/
theorem deltaNC_common (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .deltaNC) :
    ∃ K, s.commonAt t = {K} ∧ Clique G K ∧
      ∀ L ∈ s.intervalSupport t, Clique G L → L = K := by
  obtain ⟨K, hK, hKcl⟩ := row_common_clique s ht (by decide) (by decide)
  obtain ⟨ht, w, u, he, hc⟩ := ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hw := shortfall_count_weights s hb t ht2 w u he
  dsimp only at hw
  simp only [ZeroRow.counts] at hc
  have hwt : s.wt (s.commonAt t) = 1 := by rw [zero_commonAt s he]; omega
  obtain ⟨L, hL, _⟩ := shortfall_support_weight_one s (s.commonAt t)
    (by rw [zero_commonAt s he]; exact Finset.inter_subset_left.trans (Finset.filter_subset _ _))
    ⟨K, hK⟩ (by omega)
  have hKL : K = L := by simpa [hL] using hK
  subst L
  refine ⟨K, hL, hKcl, ?_⟩
  intro L hLs hLc
  have hwex : L ∉ s.exclusive w u := by
    intro hm
    have hp : 0 < ((s.exclusive w u).filter (Clique G)).card :=
      Finset.card_pos.mpr ⟨L, Finset.mem_filter.mpr ⟨hm, hLc⟩⟩
    change 0 < (shortfallCounts s w u).k₀ at hp
    omega
  have huex : L ∉ s.exclusive u w := by
    intro hm
    have hp : 0 < ((s.exclusive u w).filter (Clique G)).card :=
      Finset.card_pos.mpr ⟨L, Finset.mem_filter.mpr ⟨hm, hLc⟩⟩
    change 0 < (shortfallCounts s w u).k₁ at hp
    omega
  have hm : L ∈ s.commonAt t := by
    rw [zero_commonAt s he]
    rw [(shortfall_portal_data s t ht2 w u he).2.2.2.2] at hLs
    simp only [Setup.common, Setup.exclusive, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_union] at *
    tauto
  simpa [hL] using hm

/-- A deltaNC interval has one clique and one nonclique in its support. -/
theorem deltaNC_support (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .deltaNC) :
    ∃ K H, s.commonAt t = {K} ∧ Clique G K ∧ ¬ Clique G H ∧
      K ≠ H ∧ s.intervalSupport t = {K, H} := by
  obtain ⟨K, hK, hcl, huniq⟩ := deltaNC_common s hb ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
  have hwt : s.wt (s.intervalSupport t) = 3 := by
    have hv := (zero_row_values s hb ht).2
    simp only [reduceCtorEq, or_self, ↓reduceIte] at hv
    unfold Setup.deficit at hv
    omega
  have hKm : K ∈ s.intervalSupport t := by
    obtain ⟨_, w, u, he, _⟩ := ht
    exact common_subset s he (by simp [hK])
  have hKw : weight G K = 1 :=
    (shortfall_weight_one_iff_clique s K (interval_support_subset s t hKm)).mpr hcl
  have hs := Finset.sum_erase_add (s.intervalSupport t) (weight G) hKm
  change s.wt ((s.intervalSupport t).erase K) + weight G K = s.wt (s.intervalSupport t) at hs
  have hrest : s.wt ((s.intervalSupport t).erase K) = 2 := by omega
  have hne : ((s.intervalSupport t).erase K).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    simp [Setup.wt, hn] at hrest
  obtain ⟨H, hH⟩ := hne
  have hHK := (Finset.mem_erase.mp hH).1
  have hHI := (Finset.mem_erase.mp hH).2
  have hnc : ¬ Clique G H := fun hh => hHK (huniq H hHI hh)
  have hHw := shortfall_nonclique_weight s hb H (interval_support_subset s t hHI) hnc
  have herase : (s.intervalSupport t).erase K = {H} := by
    apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hH)
    intro L hL
    by_contra hn
    have hLH : L ≠ H := by simpa using hn
    have hp := shortfall_weight_pos s (interval_support_subset s t (Finset.mem_erase.mp hL).2)
    have hsum := Finset.sum_le_sum_of_subset (f := weight G)
      (show {L, H} ⊆ (s.intervalSupport t).erase K from
        Finset.insert_subset hL (Finset.singleton_subset_iff.mpr hH))
    rw [Finset.sum_pair hLH] at hsum
    change weight G L + weight G H ≤ s.wt ((s.intervalSupport t).erase K) at hsum
    omega
  refine ⟨K, H, hK, hcl, hnc, Ne.symm hHK, ?_⟩
  rw [← Finset.insert_erase hKm, herase]

/-- DeltaNC also has a value-four portal. -/
theorem deltaNC_high (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .deltaNC) : ∃ x ∈ s.portals t, s.F x = 4 := by
  obtain ⟨ht, w, u, he, hc⟩ := ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hf := portal_budgets s t ht2 w u he
  have hw := shortfall_count_weights s hb t ht2 w u he
  dsimp only at hw
  have hcc : ((s.common w u).filter (Clique G)).card = (shortfallCounts s w u).c := rfl
  rw [hcc] at hf
  have hp : s.portals t = {w, u} := by simp [Setup.portals, he.1, he.2]
  simp only [ZeroRow.counts] at hc
  by_cases hFw : s.F w = 4
  · exact ⟨w, by simp [hp], hFw⟩
  exact ⟨u, by simp [hp], by omega⟩

/-- Against a deltaNC high root, another high portal must share both of
the anchor's components. -/
theorem deltaNC_high_overlap (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H)
    {t v : ℕ × ℕ} (ht : zeroRow s t .deltaNC) {r : ZeroRow}
    (hv : zeroRow s v r) (hr₀ : r ≠ .S₀) (hr₁ : r ≠ .S₁) (hne : v ≠ t)
    {K H : Finset V} (hKH : K ≠ H) (hsup : s.intervalSupport t = {K, H})
    {y : V} (hy : y ∈ s.portals v) (hFy : s.F y = 4) :
    K ∈ s.support y ∧ H ∈ s.support y := by
  obtain ⟨x, hx, hFx⟩ := deltaNC_high s hb ht
  have htI := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).1
  have hvI := (Finset.mem_filter.mp (Finset.mem_filter.mp hv.1).1).1
  have hxy : x ≠ y := by
    intro he
    exact Finset.disjoint_left.mp (shortfall_portals_disjoint s t htI v hvI hne.symm)
      hx (he ▸ hy)
  have htwo := high_roots_two_shared s x y (shortfall_portal_outside s htI hx)
    (shortfall_portal_outside s hvI hy) hxy hFx hFy (fun L hL =>
      ⟨row_attachment_le_two s ht (by decide) (by decide) hx (Finset.mem_inter.mp hL).1,
       row_attachment_le_two s hv hr₀ hr₁ hy (Finset.mem_inter.mp hL).2⟩)
  have hsub : s.support x ∩ s.support y ⊆ {K, H} := by
    intro L hL
    rw [← hsup]
    exact Finset.mem_biUnion.mpr ⟨x, hx, (Finset.mem_inter.mp hL).1⟩
  have heq : s.support x ∩ s.support y = {K, H} :=
    Finset.eq_of_subset_of_card_le hsub (by simpa [hKH] using htwo)
  constructor
  · exact (Finset.mem_inter.mp (show K ∈ s.support x ∩ s.support y by simp [heq])).2
  · exact (Finset.mem_inter.mp (show H ∈ s.support x ∩ s.support y by simp [heq])).2

/-- The local deltaNC conclusion: every positive interval has the anchor's
clique in its common support. -/
theorem deltaNC_all_common (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H)
    (h₀ : zeroAbsent s .S₀) (h₁ : zeroAbsent s .S₁)
    {t : ℕ × ℕ} (ht : zeroRow s t .deltaNC) :
    ∃ K, Clique G K ∧ K ∈ s.Hs ∧ ∀ v ∈ s.positiveIntervals, K ∈ s.commonAt v := by
  obtain ⟨K, H, hcommon, hcl, hnc, hKH, hsup⟩ := deltaNC_support s hb ht
  obtain ⟨x, hx, hFx⟩ := deltaNC_high s hb ht
  have htI := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).1
  have hKI : K ∈ s.intervalSupport t := by simp [hsup]
  refine ⟨K, hcl, interval_support_subset s t hKI, ?_⟩
  intro v hv
  by_cases hvt : v = t
  · subst v; simp [hcommon]
  obtain ⟨r, hr⟩ := zero_row_exhaustive s hb v hv
  have hr₀ : r ≠ .S₀ := by intro he; subst r; exact h₀ v hr
  have hr₁ : r ≠ .S₁ := by intro he; subst r; exact h₁ v hr
  have hvI := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
  have high (y : V) (hy : y ∈ s.portals v) (hFy : s.F y = 4) :=
    deltaNC_high_overlap s hb ht hr hr₀ hr₁ hvt hKH hsup hy hFy
  cases r with
  | S₀ => exact (hr₀ rfl).elim
  | S₁ => exact (hr₁ rfl).elim
  | alpha =>
      obtain ⟨y, hy, hFy⟩ := alpha_high s hr
      have hH := (high y hy hFy).2
      exact (hnc (clique_row_support s hr (Or.inl rfl) H
        (Finset.mem_biUnion.mpr ⟨y, hy, hH⟩))).elim
  | deltaCL =>
      obtain ⟨y, hy, hFy⟩ := deltaCL_high s hb hr
      have hH := (high y hy hFy).2
      exact (hnc (clique_row_support s hr (Or.inr (Or.inl rfl)) H
        (Finset.mem_biUnion.mpr ⟨y, hy, hH⟩))).elim
  | deltaNC =>
      obtain ⟨y, hy, hFy⟩ := deltaNC_high s hb hr
      have hK := (high y hy hFy).1
      obtain ⟨L, hL, _, huniq⟩ := deltaNC_common s hb hr
      have hKL := huniq K (Finset.mem_biUnion.mpr ⟨y, hy, hK⟩) hcl
      simp [hL, hKL]
  | beta =>
      have hvcl := clique_row_support s hr (Or.inr (Or.inr rfl))
      have hFy : ∀ y ∈ s.portals v, 3 ≤ s.F y := by
        obtain ⟨hv, w, u, he, hc⟩ := hr
        have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        have hw := shortfall_count_weights s hb v hv2 w u he
        dsimp only at hw
        have hf := portal_budgets s v hv2 w u he
        have hcc : ((s.common w u).filter (Clique G)).card = (shortfallCounts s w u).c := rfl
        rw [hcc] at hf
        simp only [ZeroRow.counts] at hc
        have hp := (shortfall_portal_data s v hv2 w u he).1
        intro y hy
        simp only [hp, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> omega
      apply Finset.mem_filter.mpr
      refine ⟨interval_support_subset s t hKI, ?_⟩
      intro y hy
      have hxy : x ≠ y := by
        intro he
        exact Finset.disjoint_left.mp (shortfall_portals_disjoint s t htI v hvI (Ne.symm hvt))
          hx (he ▸ hy)
      have hov := high_root_overlap s x y (shortfall_portal_outside s htI hx)
        (shortfall_portal_outside s hvI hy) hxy hFx (hFy y hy)
      by_contra hn
      have hem : s.support x ∩ s.support y = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro L hL
        have hLI : L ∈ s.intervalSupport t :=
          Finset.mem_biUnion.mpr ⟨x, hx, (Finset.mem_inter.mp hL).1⟩
        simp only [hsup, Finset.mem_insert, Finset.mem_singleton] at hLI
        rcases hLI with rfl | rfl
        · exact hn (Finset.mem_inter.mp hL).2
        · exact hnc (hvcl _ (Finset.mem_biUnion.mpr ⟨y, hy, (Finset.mem_inter.mp hL).2⟩))
      rw [hem, Finset.sum_empty, hFx] at hov
      have hh := hFy y hy
      omega

/-- Paper's delta-nonclique comparison, counting two incidences per interval
into its forced common clique. -/
theorem zero_deltaNC_comparison (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅)
    (h₀ : zeroAbsent s .S₀) (h₁ : zeroAbsent s .S₁)
    (t : ℕ × ℕ) (ht : zeroRow s t .deltaNC) :
    2 * s.Nplus ≤ zeroSurplus s + 3 := by
  obtain ⟨K, hcl, hK, hall⟩ := deltaNC_all_common s hb h₀ h₁ ht
  have htwo (v : ℕ × ℕ) (hv : v ∈ s.positiveIntervals) : incidences s {K} v = 2 := by
    have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    obtain ⟨w, u, R, hR⟩ := shortfall_shortest s v hv2
    have hi := interval_incidence_count s v hv2.1 K
    rw [if_pos (common_subset s hR.1 (hall v hv)), if_pos ⟨hv2, hall v hv⟩] at hi
    simp [incidences, hi]
  have hh := anchor_comparison s hb h₀ {K} (Finset.singleton_subset_iff.mpr hK)
    (by simpa using hcl) t ht.1 2 (by rw [htwo t ht.1])
    (fun v hv _ => (htwo v hv).ge)
  simp only [Finset.card_singleton, Nat.cast_one] at hh
  omega

/-- Repetition of a common clique costs two incidences per interval. -/
theorem common_occurrences_cap (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H)
    (K : Finset V) (hK : K ∈ s.Hs) (hcl : Clique G K)
    (B : Finset (ℕ × ℕ)) (hB : B ⊆ s.positiveIntervals)
    (hcommon : ∀ t ∈ B, K ∈ s.commonAt t) :
    2 * (B.card : ℤ) ≤ 3 + zeroSurplus s := by
  have hi := incidence_sum_cap s hb {K} (Finset.singleton_subset_iff.mpr hK)
    (by simpa using hcl) B
    (hB.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
  have he : (∑ t ∈ B, incidences s {K} t) = 2 * (B.card : ℤ) := by
    calc
      _ = ∑ _t ∈ B, (2 : ℤ) := by
        apply Finset.sum_congr rfl
        intro t ht
        have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hB ht)).1).2
        obtain ⟨w, u, R, hR⟩ := shortfall_shortest s t ht2
        have hc := interval_incidence_count s t ht2.1 K
        rw [if_pos (common_subset s hR.1 (hcommon t ht)), if_pos ⟨ht2, hcommon t ht⟩] at hc
        simp [incidences, hc]
      _ = _ := by simp [mul_comm]
  rw [he] at hi
  simp only [Finset.card_singleton, Nat.cast_one] at hi
  omega

/-- Oriented beta supports consist of a common clique and one distinct
exclusive clique on each side. All masks, including partial ones, are retained. -/
theorem beta_supports (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .beta) :
    ∃ a b K A B, Ends (s.interval t) a b ∧ a ≠ b ∧
      s.portals t = {a, b} ∧ s.commonAt t = {K} ∧
      s.support a = {K, A} ∧ s.support b = {K, B} ∧
      K ≠ A ∧ K ≠ B ∧ A ≠ B ∧
      3 ≤ s.F a ∧ 3 ≤ s.F b := by
  have hcl := clique_row_support s ht (Or.inr (Or.inr rfl))
  obtain ⟨ht, a, b, he, hc⟩ := ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  obtain ⟨hp, haP, hbP, hab, hsup⟩ := shortfall_portal_data s t ht2 a b he
  have hw := shortfall_count_weights s hb t ht2 a b he
  have hf := portal_budgets s t ht2 a b he
  have hcc : ((s.common a b).filter (Clique G)).card = (shortfallCounts s a b).c := rfl
  rw [hcc] at hf
  dsimp only at hw
  simp only [ZeroRow.counts] at hc
  have cardone (D : Finset (Finset V)) (hD : D ⊆ s.intervalSupport t)
      (hwD : s.wt D = 1) : D.card = 1 := by
    rw [← clique_weight_card s D (hD.trans (interval_support_subset s t))
      (fun H hH => hcl H (hD hH))]
    exact hwD
  have hC : s.common a b ⊆ s.intervalSupport t := by
    rw [hsup]; exact Finset.inter_subset_left.trans Finset.subset_union_left
  have hA : s.exclusive a b ⊆ s.intervalSupport t := by
    rw [hsup]; exact Finset.sdiff_subset.trans Finset.subset_union_left
  have hB : s.exclusive b a ⊆ s.intervalSupport t := by
    rw [hsup]; exact Finset.sdiff_subset.trans Finset.subset_union_right
  obtain ⟨K, hK⟩ := Finset.card_eq_one.mp (cardone _ hC (by omega))
  obtain ⟨A, hA⟩ := Finset.card_eq_one.mp (cardone _ hA (by omega))
  obtain ⟨B, hB⟩ := Finset.card_eq_one.mp (cardone _ hB (by omega))
  have hKm : K ∈ s.support a ∧ K ∈ s.support b := by
    simpa only [Setup.common, Finset.mem_inter] using
      (show K ∈ s.common a b by simp [hK])
  have hAm : A ∈ s.support a ∧ A ∉ s.support b := by
    simpa only [Setup.exclusive, Finset.mem_sdiff] using
      (show A ∈ s.exclusive a b by simp [hA])
  have hBm : B ∈ s.support b ∧ B ∉ s.support a := by
    simpa only [Setup.exclusive, Finset.mem_sdiff] using
      (show B ∈ s.exclusive b a by simp [hB])
  have hsa : s.support a = {K, A} := by
    have hh := Finset.sdiff_union_inter (s.support a) (s.support b)
    rw [Finset.union_comm] at hh
    change s.common a b ∪ s.exclusive a b = s.support a at hh
    rw [hK, hA] at hh
    simpa using hh.symm
  have hsb : s.support b = {K, B} := by
    have hh := Finset.sdiff_union_inter (s.support b) (s.support a)
    rw [Finset.union_comm] at hh
    rw [Finset.inter_comm] at hh
    change s.common a b ∪ s.exclusive b a = s.support b at hh
    rw [hK, hB] at hh
    simpa using hh.symm
  refine ⟨a, b, K, A, B, he, hab, hp, ?_, hsa, hsb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [zero_commonAt s he, hK]
  · intro hh; exact hAm.2 (hh ▸ hKm.2)
  · intro hh; exact hBm.2 (hh ▸ hKm.1)
  · intro hh; exact hBm.2 (hh ▸ hAm.1)
  · omega
  · omega

/-- Adjacent beta roots have a shared support component. -/
theorem beta_adjacent_roots_meet (s : Setup G)
    {x y : V} (hx : x ∉ s.P) (hy : y ∉ s.P)
    (hFx : 3 ≤ s.F x) (hFy : 3 ≤ s.F y) (he : G.Adj x y) :
    (s.support x ∩ s.support y).Nonempty := by
  have hh := (support_overlap_roots s x y hx hy he.ne).2 (Or.inl he)
  rw [if_pos he] at hh
  by_contra hn
  rw [Finset.not_nonempty_iff_eq_empty] at hn
  rw [hn, Finset.sum_empty] at hh
  omega

/-- With all four cross edges, the common clique of either beta interval
occurs in the other interval's support (paper's four-edge argument). -/
theorem beta_four_edges_common (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t v : ℕ × ℕ}
    (ht : zeroRow s t .beta) (hv : zeroRow s v .beta)
    (hedge : ∀ x ∈ s.portals t, ∀ y ∈ s.portals v, G.Adj x y) :
    s.commonAt t ⊆ s.intervalSupport v := by
  obtain ⟨a, b, K, A, B, he, hab, hp, hK, ha, hb', hKA, hKB, hAB, hFa, hFb⟩ :=
    beta_supports s hb ht
  obtain ⟨c, d, L, C, D, he', hcd, hp', hL, hc, hd, hLC, hLD, hCD, hFc, hFd⟩ :=
    beta_supports s hb hv
  have htI := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).1
  have hvI := (Finset.mem_filter.mp (Finset.mem_filter.mp hv.1).1).1
  have meet (x : V) (hx : x ∈ s.portals t) (hFx : 3 ≤ s.F x)
      (y : V) (hy : y ∈ s.portals v) (hFy : 3 ≤ s.F y) :=
    beta_adjacent_roots_meet s (shortfall_portal_outside s htI hx)
      (shortfall_portal_outside s hvI hy) hFx hFy (hedge x hx y hy)
  rw [hK, Finset.singleton_subset_iff]
  by_contra hmiss
  have hnot (y : V) (hy : y ∈ s.portals v) : K ∉ s.support y :=
    fun hh => hmiss (Finset.mem_biUnion.mpr ⟨y, hy, hh⟩)
  have hAc : A ∈ s.support c := by
    obtain ⟨H, hH⟩ := meet a (by simp [hp]) hFa c (by simp [hp']) hFc
    have hh := (Finset.mem_inter.mp hH).1
    simp only [ha, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact (hnot c (by simp [hp']) (Finset.mem_inter.mp hH).2).elim
    · exact (Finset.mem_inter.mp hH).2
  have hAd : A ∈ s.support d := by
    obtain ⟨H, hH⟩ := meet a (by simp [hp]) hFa d (by simp [hp']) hFd
    have hh := (Finset.mem_inter.mp hH).1
    simp only [ha, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact (hnot d (by simp [hp']) (Finset.mem_inter.mp hH).2).elim
    · exact (Finset.mem_inter.mp hH).2
  have hBc : B ∈ s.support c := by
    obtain ⟨H, hH⟩ := meet b (by simp [hp]) hFb c (by simp [hp']) hFc
    have hh := (Finset.mem_inter.mp hH).1
    simp only [hb', Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact (hnot c (by simp [hp']) (Finset.mem_inter.mp hH).2).elim
    · exact (Finset.mem_inter.mp hH).2
  have hBd : B ∈ s.support d := by
    obtain ⟨H, hH⟩ := meet b (by simp [hp]) hFb d (by simp [hp']) hFd
    have hh := (Finset.mem_inter.mp hH).1
    simp only [hb', Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact (hnot d (by simp [hp']) (Finset.mem_inter.mp hH).2).elim
    · exact (Finset.mem_inter.mp hH).2
  have hcommon : s.support c ∩ s.support d = {L} := by
    change s.common c d = {L}
    rw [← zero_commonAt s he']; exact hL
  have hAL : A = L := by
    simpa [hcommon] using Finset.mem_inter.mpr ⟨hAc, hAd⟩
  have hBL : B = L := by
    simpa [hcommon] using Finset.mem_inter.mpr ⟨hBc, hBd⟩
  exact hAB (hAL.trans hBL.symm)

/-- Incidence count for a Type-2 interval against an arbitrary component family. -/
theorem incidences_intersections (s : Setup G) (A : Finset (Finset V))
    {t : ℕ × ℕ} (ht : s.type2 t) :
    incidences s A t = ((A ∩ s.intervalSupport t).card : ℤ) +
      (A ∩ s.commonAt t).card := by
  unfold incidences
  simp_rw [interval_incidence_count s t ht.1, ht, true_and, Nat.cast_add,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_add_distrib]
  simp

/-- Mutual inclusion of the common cliques is sufficient for the weak
local beta comparison, independently of how that inclusion was obtained. -/
theorem beta_mutual_common_comparison (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t v : ℕ × ℕ}
    (ht : zeroRow s t .beta) (hv : zeroRow s v .beta)
    (htv : s.commonAt t ⊆ s.intervalSupport v)
    (hvt : s.commonAt v ⊆ s.intervalSupport t) :
    2 ≤ incidences s (s.intervalSupport t) v ∧
      (incidences s (s.intervalSupport t) v ≤ 2 → s.commonAt v = s.commonAt t) := by
  have hct := (clique_row_counts s hb ht (Or.inr (Or.inr rfl))).2.1
  have hcv := (clique_row_counts s hb hv (Or.inr (Or.inr rfl))).2.1
  simp only [reduceCtorEq, ↓reduceIte] at hct hcv
  obtain ⟨K, hK⟩ := Finset.card_eq_one.mp hct
  obtain ⟨L, hL⟩ := Finset.card_eq_one.mp hcv
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
  have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv.1).1).2
  obtain ⟨a, b, R, hR⟩ := shortfall_shortest s t ht2
  obtain ⟨c, d, R', hR'⟩ := shortfall_shortest s v hv2
  have hKt : K ∈ s.intervalSupport t := common_subset s hR.1 (by simp [hK])
  have hKv : K ∈ s.intervalSupport v := htv (by simp [hK])
  have hLt : L ∈ s.intervalSupport t := hvt (by simp [hL])
  have hLv : L ∈ s.intervalSupport v := common_subset s hR'.1 (by simp [hL])
  have hformula := incidences_intersections s (s.intervalSupport t) hv2
  rw [Finset.inter_eq_right.mpr hvt, hcv] at hformula
  have hpos := Finset.card_pos.mpr ⟨K, Finset.mem_inter.mpr ⟨hKt, hKv⟩⟩
  refine ⟨by omega, ?_⟩
  intro hlow
  have hcard : (s.intervalSupport t ∩ s.intervalSupport v).card ≤ 1 := by omega
  have heq := Finset.card_le_one.mp hcard K (Finset.mem_inter.mpr ⟨hKt, hKv⟩)
    L (Finset.mem_inter.mpr ⟨hLt, hLv⟩)
  simp [hK, hL, heq]

/-- The complete four-cross-edge branch of the beta comparison. -/
theorem beta_four_edges_comparison (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t v : ℕ × ℕ}
    (ht : zeroRow s t .beta) (hv : zeroRow s v .beta)
    (hedge : ∀ x ∈ s.portals t, ∀ y ∈ s.portals v, G.Adj x y) :
    2 ≤ incidences s (s.intervalSupport t) v ∧
      (incidences s (s.intervalSupport t) v ≤ 2 → s.commonAt v = s.commonAt t) := by
  exact beta_mutual_common_comparison s hb ht hv
    (beta_four_edges_common s hb ht hv hedge)
    (beta_four_edges_common s hb hv ht (fun y hy x hx => (hedge x hx y hy).symm))

/-- Attach one vertex from each of a family of endpoint components.
The unique contact condition checks every possible extra backbone edge. -/
theorem unique_leaf_budget (s : Setup G) (B : Finset V)
    (A : Finset (Finset V)) (hB : TreeOn G B) (hBP : Disjoint B s.P)
    (hA : A ⊆ s.Hs)
    (hleaf : ∀ H ∈ A, ∃ z ∈ H, ∃ r ∈ B, G.Adj z r ∧
      ∀ y ∈ B, G.Adj z y → y = r) : B.card + A.card ≤ 5 := by
  classical
  choose z hz r hr he hu using hleaf
  let E : Finset V → Finset V := fun H => if h : H ∈ A then {z H h} else ∅
  have hE (H : Finset V) (hH : H ∈ A) : E H = {z H hH} := by simp [E, hH]
  have hh := shortfall_indexed_attachment s.P B A E hA hB hBP
    (by intro H hH; rw [hE H hH]; exact Finset.singleton_subset_iff.mpr (hz H hH))
    (by intro H hH; rw [hE H hH]; exact (singleton_tree (G := G) _).isAcyclic)
    (by
      intro H hH K hK
      have hKH : K = {z H hH} := by
        rw [hE H hH] at hK
        exact component_eq_of_connected (singleton_tree (G := G) _).connected hK
      have hprod : ((K.product B).filter fun xy => G.Adj xy.1 xy.2) =
          {(z H hH, r H hH)} := by
        ext ⟨p, q⟩
        simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, hKH,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hp, hpB⟩, hedge⟩
          exact ⟨hp, hu H hH q hpB (hp ▸ hedge)⟩
        · rintro ⟨hp, hp'⟩
          exact ⟨⟨hp, hp' ▸ hr H hH⟩, hp ▸ hp' ▸ he H hH⟩
      rw [hprod, Finset.card_singleton])
  have hsum : (∑ H ∈ A, (E H).card) = A.card := by
    calc
      _ = ∑ _H ∈ A, 1 := Finset.sum_congr rfl (fun H hH => by simp [hE H hH])
      _ = _ := by simp
  have hbound := (card_le_largestInducedTreeSize hh.1).trans s.bad.2.2.1
  rw [hh.2, hsum] at hbound
  exact hbound

/-- The paper's three-portal backbone forces both components of its lone
portal into the two-portal side. One vertex per component difference already
suffices: if the intersection has size at most one there are at least three
such components, making a six-vertex tree. -/
theorem beta_backbone_subset (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t v : ℕ × ℕ}
    (ht : zeroRow s t .beta) (hv : zeroRow s v .beta)
    {a b x : V} (he : Ends (s.interval t) a b) (hx : x ∈ s.portals v)
    (hback : TreeOn G {a, b, x}) (hcard : ({a, b, x} : Finset V).card = 3) :
    s.support x ⊆ s.intervalSupport t := by
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
  have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv.1).1).2
  obtain ⟨hp, haP, hbP, hab, hsup⟩ := shortfall_portal_data s t ht2 a b he
  have hxP := shortfall_portal_outside s hv2.1 hx
  have hm := (interval_rigidity s).2.2.1 t ht2 a b he
  obtain ⟨c, d, K, C, D, he', hcd, hp', hK, hc, hd, hKC, hKD, hCD, hFc, hFd⟩ :=
    beta_supports s hb hv
  have hxc : (s.support x).card = 2 := by
    simp only [hp', Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [hc, hKC]
    · simp [hd, hKD]
  have htc := (clique_row_counts s hb ht (Or.inr (Or.inr rfl))).1
  simp only [reduceCtorEq, ↓reduceIte] at htc
  let A := s.intervalSupport t
  let X := s.support x
  let D := (A \ X) ∪ (X \ A)
  have hAs : A ⊆ s.Hs := interval_support_subset s t
  have hXs : X ⊆ s.Hs := Finset.filter_subset _ _
  have hDs : D ⊆ s.Hs := Finset.union_subset
    (Finset.sdiff_subset.trans hAs) (Finset.sdiff_subset.trans hXs)
  have hBP : Disjoint ({a, b, x} : Finset V) s.P := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨haP, hbP, hxP⟩
  have hbudget := unique_leaf_budget s {a, b, x} D hback hBP hDs (by
    intro H hH
    have hHP := (Finset.mem_filter.mp (hDs hH)).2.1
    have miss (y : V) (hn : H ∉ s.support y) (z : V) (hz : z ∈ H) : ¬ G.Adj z y := by
      intro hh
      exact hn (Finset.mem_filter.mpr ⟨hDs hH, z, Finset.mem_filter.mpr ⟨hz, hh.symm⟩⟩)
    rcases Finset.mem_union.mp hH with hH | hH
    · obtain ⟨hHA, hHX⟩ := Finset.mem_sdiff.mp hH
      change H ∈ s.intervalSupport t at hHA
      rw [hsup] at hHA
      rcases Finset.mem_union.mp hHA with hHa | hHb
      · obtain ⟨z, hzm⟩ := (Finset.mem_filter.mp hHa).2
        obtain ⟨hz, haz⟩ := Finset.mem_filter.mp hzm
        refine ⟨z, hz, a, by simp, haz.symm, ?_⟩
        intro y hy hzy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy | hy | hy <;> subst y
        · rfl
        · exact (Finset.disjoint_left.mp hm
            (Finset.mem_filter.mpr ⟨hHP hz, haz⟩)
            (Finset.mem_filter.mpr ⟨hHP hz, hzy.symm⟩)).elim
        · exact (miss x hHX z hz hzy).elim
      · obtain ⟨z, hzm⟩ := (Finset.mem_filter.mp hHb).2
        obtain ⟨hz, hbz⟩ := Finset.mem_filter.mp hzm
        refine ⟨z, hz, b, by simp, hbz.symm, ?_⟩
        intro y hy hzy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy | hy | hy <;> subst y
        · exact (Finset.disjoint_left.mp hm
            (Finset.mem_filter.mpr ⟨hHP hz, hzy.symm⟩)
            (Finset.mem_filter.mpr ⟨hHP hz, hbz⟩)).elim
        · rfl
        · exact (miss x hHX z hz hzy).elim
    · obtain ⟨hHX, hHA⟩ := Finset.mem_sdiff.mp hH
      obtain ⟨z, hzm⟩ := (Finset.mem_filter.mp hHX).2
      obtain ⟨hz, hxz⟩ := Finset.mem_filter.mp hzm
      refine ⟨z, hz, x, by simp, hxz.symm, ?_⟩
      intro y hy hzy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy | hy | hy <;> subst y
      · apply (miss a _ z hz hzy).elim
        intro hh; exact hHA (Finset.mem_biUnion.mpr ⟨a, by simp [hp], hh⟩)
      · apply (miss b _ z hz hzy).elim
        intro hh; exact hHA (Finset.mem_biUnion.mpr ⟨b, by simp [hp], hh⟩)
      · rfl)
  have hdisj : Disjoint (A \ X) (X \ A) := by
    apply Finset.disjoint_left.mpr
    intro H hH hH'
    exact (Finset.mem_sdiff.mp hH).2 (Finset.mem_sdiff.mp hH').1
  have hDcard : D.card = (A \ X).card + (X \ A).card := Finset.card_union_of_disjoint hdisj
  have h₁ := Finset.card_inter_add_card_sdiff A X
  have h₂ := Finset.card_inter_add_card_sdiff X A
  rw [Finset.inter_comm X A] at h₂
  have hge : X.card ≤ (A ∩ X).card := by
    change A.card = 3 at htc
    change X.card = 2 at hxc
    omega
  have heq : A ∩ X = X := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hge
  exact Finset.inter_eq_right.mp heq

/-- A mixed column in the cross-edge table gives the induced three-portal
backbone, with the two endpoints on the anchor side. -/
theorem beta_mixed_root_subset (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t v : ℕ × ℕ}
    (ht : zeroRow s t .beta) (hv : zeroRow s v .beta) (hne : t ≠ v)
    {a b x : V} (he : Ends (s.interval t) a b) (hx : x ∈ s.portals v)
    (hmix : (G.Adj a x ∧ ¬ G.Adj b x) ∨ (G.Adj b x ∧ ¬ G.Adj a x)) :
    s.support x ⊆ s.intervalSupport t := by
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
  have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv.1).1).2
  obtain ⟨hp, _, _, hab, _⟩ := shortfall_portal_data s t ht2 a b he
  have hdis := shortfall_portals_disjoint s t ht2.1 v hv2.1 hne
  have hxa : x ≠ a := fun hh => Finset.disjoint_left.mp hdis (by simp [hp, ← hh]) hx
  have hxb : x ≠ b := fun hh => Finset.disjoint_left.mp hdis (by simp [hp, ← hh]) hx
  have hedge := (full_interval s t ⟨ht2, by
    simpa using (zero_row_values s hb ht).2⟩ a b he).1
  have htree : TreeOn G {a, b, x} := by
    rcases hmix with ⟨hax, hbx⟩ | ⟨hbx, hax⟩
    · have hh := (edge_tree hedge).induce_insert_of_unique_adj
        (by simp [hxa, hxb] : x ∉ ({a, b} : Finset V)) (by simp : a ∈ ({a, b} : Finset V))
        hax.symm (by
          intro y hy hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy
          · exact hy
          · exact (hbx (hy ▸ hxy.symm)).elim)
      have hset : ({x, a, b} : Finset V) = {a, b, x} := by
        ext y
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [← hset]
      exact hh
    · have hh := (edge_tree hedge).induce_insert_of_unique_adj
        (by simp [hxa, hxb] : x ∉ ({a, b} : Finset V)) (by simp : b ∈ ({a, b} : Finset V))
        hbx.symm (by
          intro y hy hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy
          · exact (hax (hy ▸ hxy.symm)).elim
          · exact hy)
      have hset : ({x, a, b} : Finset V) = {a, b, x} := by
        ext y
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [← hset]
      exact hh
  exact beta_backbone_subset s hb ht hv he hx htree
    (by simp [hab, Ne.symm hxa, Ne.symm hxb])

/-- If at least one cross edge exists, the common clique on either side
belongs to the opposite support. Mixed rows give the backbone; a full row
and an empty row give two backbones and hence equal supports. -/
theorem beta_nonzero_edges_common (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t v : ℕ × ℕ}
    (ht : zeroRow s t .beta) (hv : zeroRow s v .beta) (hne : t ≠ v)
    (hedge : ∃ x ∈ s.portals t, ∃ y ∈ s.portals v, G.Adj x y) :
    s.commonAt t ⊆ s.intervalSupport v := by
  obtain ⟨a, b, K, A, B, he, hab, hp, hK, ha, hb', hKA, hKB, hAB, hFa, hFb⟩ :=
    beta_supports s hb ht
  obtain ⟨c, d, L, C, D, he', hcd, hp', hL, hc, hd, hLC, hLD, hCD, hFc, hFd⟩ :=
    beta_supports s hb hv
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
  have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv.1).1).2
  have htc := (clique_row_counts s hb ht (Or.inr (Or.inr rfl))).1
  have hvc := (clique_row_counts s hb hv (Or.inr (Or.inr rfl))).1
  simp only [reduceCtorEq, ↓reduceIte] at htc hvc
  have hKt : K ∈ s.intervalSupport t := common_subset s he (by simp [hK])
  rw [hK, Finset.singleton_subset_iff]
  by_contra hmiss
  have norow (x : V) (hx : x ∈ s.portals t) : G.Adj x c ↔ G.Adj x d := by
    have hKx : K ∈ s.support x := (Finset.mem_filter.mp
      (show K ∈ s.commonAt t by simp [hK])).2 x hx
    constructor
    · intro hxc
      by_contra hxd
      have hs := beta_mixed_root_subset s hb hv ht hne.symm he' hx
        (Or.inl ⟨hxc.symm, fun hh => hxd hh.symm⟩)
      exact hmiss (hs hKx)
    · intro hxd
      by_contra hxc
      have hs := beta_mixed_root_subset s hb hv ht hne.symm he' hx
        (Or.inr ⟨hxd.symm, fun hh => hxc hh.symm⟩)
      exact hmiss (hs hKx)
  have haeq := norow a (by simp [hp])
  have hbeq := norow b (by simp [hp])
  have hsome : G.Adj a c ∨ G.Adj b c := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hedge
    simp only [hp, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [hp', Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl hxy
    · exact Or.inl (haeq.mpr hxy)
    · exact Or.inr hxy
    · exact Or.inr (hbeq.mpr hxy)
  by_cases hac : G.Adj a c
  · by_cases hbc : G.Adj b c
    · have hall : ∀ x ∈ s.portals t, ∀ y ∈ s.portals v, G.Adj x y := by
        intro x hx y hy
        simp only [hp, Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [hp', Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact hac
        · exact haeq.mp hac
        · exact hbc
        · exact hbeq.mp hbc
      exact hmiss (beta_four_edges_common s hb ht hv hall (by simp [hK]))
    · have hsc := beta_mixed_root_subset s hb ht hv hne he (by simp [hp']) (Or.inl ⟨hac, hbc⟩)
      have hsd := beta_mixed_root_subset s hb ht hv hne he (by simp [hp'])
        (Or.inl ⟨haeq.mp hac, fun hbd => hbc (hbeq.mpr hbd)⟩)
      have hsub : s.intervalSupport v ⊆ s.intervalSupport t := by
        rw [(shortfall_portal_data s v hv2 c d he').2.2.2.2]
        exact Finset.union_subset hsc hsd
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact hmiss (heq.symm ▸ hKt)
  · have hbc := hsome.resolve_left hac
    have hsc := beta_mixed_root_subset s hb ht hv hne he (by simp [hp']) (Or.inr ⟨hbc, hac⟩)
    have hsd := beta_mixed_root_subset s hb ht hv hne he (by simp [hp'])
      (Or.inr ⟨hbeq.mp hbc, fun had => hac (haeq.mpr had)⟩)
    have hsub : s.intervalSupport v ⊆ s.intervalSupport t := by
      rw [(shortfall_portal_data s v hv2 c d he').2.2.2.2]
      exact Finset.union_subset hsc hsd
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hmiss (heq.symm ▸ hKt)

/-- All cross-edge counts 1..4 satisfy the local beta comparison. -/
theorem beta_nonzero_edges_comparison (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t v : ℕ × ℕ}
    (ht : zeroRow s t .beta) (hv : zeroRow s v .beta) (hne : t ≠ v)
    (hedge : ∃ x ∈ s.portals t, ∃ y ∈ s.portals v, G.Adj x y) :
    2 ≤ incidences s (s.intervalSupport t) v ∧
      (incidences s (s.intervalSupport t) v ≤ 2 → s.commonAt v = s.commonAt t) := by
  apply beta_mutual_common_comparison s hb ht hv
    (beta_nonzero_edges_common s hb ht hv hne hedge)
  apply beta_nonzero_edges_common s hb hv ht hne.symm
  obtain ⟨x, hx, y, hy, hxy⟩ := hedge
  exact ⟨y, hy, x, hx, hxy.symm⟩

/-- With no cross edge, two beta intervals must share a component;
otherwise their explicit five-vertex trees are anticomplete. -/
theorem beta_zero_edges_share (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t v : ℕ × ℕ}
    (ht : zeroRow s t .beta) (hv : zeroRow s v .beta) (hne : t ≠ v)
    (hedge : ∀ x ∈ s.portals t, ∀ y ∈ s.portals v, ¬ G.Adj x y) :
    (s.intervalSupport t ∩ s.intervalSupport v).Nonempty := by
  by_contra hn
  have hdis : Disjoint (s.intervalSupport t) (s.intervalSupport v) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
  have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv.1).1).2
  have hpdis := shortfall_portals_disjoint s t ht2.1 v hv2.1 hne
  have hcomp (H : Finset V) (hH : H ∈ s.intervalSupport t)
      (K : Finset V) (hK : K ∈ s.intervalSupport v) : Anticomplete G H K :=
    components_anticomplete (interval_support_subset s t hH) (interval_support_subset s v hK)
      (fun hh => Finset.disjoint_left.mp hdis hH (hh.symm ▸ hK))
  have hmiss (H : Finset V) (hH : H ∈ s.intervalSupport t)
      (y : V) (hy : y ∈ s.portals v) (z : V) (hz : z ∈ H) : ¬ G.Adj z y := by
    intro hh
    exact Finset.disjoint_left.mp hdis hH (Finset.mem_biUnion.mpr
      ⟨y, hy, Finset.mem_filter.mpr ⟨interval_support_subset s t hH,
        z, Finset.mem_filter.mpr ⟨hz, hh.symm⟩⟩⟩)
  have hmiss' (K : Finset V) (hK : K ∈ s.intervalSupport v)
      (x : V) (hx : x ∈ s.portals t) (z : V) (hz : z ∈ K) : ¬ G.Adj x z := by
    intro hh
    exact Finset.disjoint_left.mp hdis (Finset.mem_biUnion.mpr
      ⟨x, hx, Finset.mem_filter.mpr ⟨interval_support_subset s v hK,
        z, Finset.mem_filter.mpr ⟨hz, hh⟩⟩⟩) hK
  obtain ⟨S, hS, hcS, hs⟩ := zero_nonS₁_portal_tree s hb ht (by decide)
  obtain ⟨T, hT, hcT, ht'⟩ := zero_nonS₁_portal_tree s hb hv (by decide)
  apply zero_separated_four_five s hS hT (by omega) hcT
  constructor
  · apply Finset.disjoint_left.mpr
    intro z hzS hzT
    by_cases hzp : z ∈ s.portals t
    · by_cases hzq : z ∈ s.portals v
      · exact Finset.disjoint_left.mp hpdis hzp hzq
      · obtain ⟨K, hK, hzK⟩ := ht' z hzT hzq
        exact shortfall_portal_outside s ht2.1 hzp
          ((Finset.mem_filter.mp (interval_support_subset s v hK)).2.1 hzK)
    · obtain ⟨H, hH, hzH⟩ := hs z hzS hzp
      by_cases hzq : z ∈ s.portals v
      · exact shortfall_portal_outside s hv2.1 hzq
          ((Finset.mem_filter.mp (interval_support_subset s t hH)).2.1 hzH)
      · obtain ⟨K, hK, hzK⟩ := ht' z hzT hzq
        exact Finset.disjoint_left.mp (hcomp H hH K hK).1 hzH hzK
  · intro x hx y hy
    by_cases hxp : x ∈ s.portals t
    · by_cases hyp : y ∈ s.portals v
      · exact hedge x hxp y hyp
      · obtain ⟨K, hK, hyK⟩ := ht' y hy hyp
        exact hmiss' K hK x hxp y hyK
    · obtain ⟨H, hH, hxH⟩ := hs x hx hxp
      by_cases hyp : y ∈ s.portals v
      · exact hmiss H hH y hyp x hxH
      · obtain ⟨K, hK, hyK⟩ := ht' y hy hyp
        exact (hcomp H hH K hK).2 x hxH y hyK

/-- Join two anticomplete edges through a clique whose vertices have at
most one contact on each edge. The bridge uses one or two clique vertices. -/
theorem clique_bridge_two_edges (S T K : Finset V)
    (hS : TreeOn G S) (hT : TreeOn G T) (hcS : S.card = 2) (hcT : T.card = 2)
    (hst : Anticomplete G S T) (hKS : Disjoint K S) (hKT : Disjoint K T)
    (hK : Clique G K)
    (huS : ∀ z ∈ K, ∀ x ∈ S, ∀ y ∈ S, G.Adj z x → G.Adj z y → x = y)
    (huT : ∀ z ∈ K, ∀ x ∈ T, ∀ y ∈ T, G.Adj z x → G.Adj z y → x = y)
    (hs : ∃ z ∈ K, ∃ x ∈ S, G.Adj z x)
    (ht : ∃ z ∈ K, ∃ x ∈ T, G.Adj z x) :
    ∃ B, TreeOn G B ∧ 5 ≤ B.card ∧ S ∪ T ⊆ B ∧ B ⊆ S ∪ T ∪ K := by
  by_cases hboth : ∃ z ∈ K, (∃ x ∈ S, G.Adj z x) ∧ (∃ y ∈ T, G.Adj z y)
  · obtain ⟨z, hz, ⟨x, hx, hzx⟩, ⟨y, hy, hzy⟩⟩ := hboth
    have hzS := fun hh => Finset.disjoint_left.mp hKS hz hh
    have hzT := fun hh => Finset.disjoint_left.mp hKT hz hh
    have hSz : TreeOn G (insert z S) := hS.induce_insert_of_unique_adj hzS hx hzx
      (fun w hw hzw => huS z hz w hw x hx hzw hzx)
    have hd : Disjoint (insert z S) T := by simpa using And.intro hzT hst.1
    have htree := tree_union_unique_edge hSz hT hd hy (Finset.mem_insert_self z S) hzy.symm (by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp hb with hb | hb
      · subst b
        exact ⟨huT z hz a ha y hy hab.symm hzy, rfl⟩
      · exact (hst.2 b hb a ha hab.symm).elim)
    refine ⟨insert z S ∪ T, htree, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem hzS, hcS, hcT]
    · exact Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact Finset.mem_union_right _ hz
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
  · obtain ⟨z, hz, x, hx, hzx⟩ := hs
    obtain ⟨w, hw, y, hy, hwy⟩ := ht
    have hzT : ∀ a ∈ T, ¬ G.Adj z a := by
      intro a ha hza; exact hboth ⟨z, hz, ⟨x, hx, hzx⟩, ⟨a, ha, hza⟩⟩
    have hwS : ∀ a ∈ S, ¬ G.Adj w a := by
      intro a ha hwa; exact hboth ⟨w, hw, ⟨a, ha, hwa⟩, ⟨y, hy, hwy⟩⟩
    have hzw : z ≠ w := by intro he; exact hzT y hy (he ▸ hwy)
    have hzS := fun hh => Finset.disjoint_left.mp hKS hz hh
    have hwT := fun hh => Finset.disjoint_left.mp hKT hw hh
    have hSz : TreeOn G (insert z S) := hS.induce_insert_of_unique_adj hzS hx hzx
      (fun a ha hza => huS z hz a ha x hx hza hzx)
    have hTw : TreeOn G (insert w T) := hT.induce_insert_of_unique_adj hwT hy hwy
      (fun a ha hwa => huT w hw a ha y hy hwa hwy)
    have hd : Disjoint (insert z S) (insert w T) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      rcases Finset.mem_insert.mp ha with rfl | ha <;>
        rcases Finset.mem_insert.mp hb with he | hb
      · exact hzw he
      · exact Finset.disjoint_left.mp hKT hz hb
      · exact Finset.disjoint_left.mp hKS hw (he ▸ ha)
      · exact Finset.disjoint_left.mp hst.1 ha hb
    have htree := tree_union_unique_edge hSz hTw hd (Finset.mem_insert_self w T)
      (Finset.mem_insert_self z S) (hK w hw z hz hzw.symm) (by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha <;>
          rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ⟨rfl, rfl⟩
        · exact (hwS b hb hab).elim
        · exact (hzT a ha hab.symm).elim
        · exact (hst.2 b hb a ha hab.symm).elim)
    refine ⟨insert z S ∪ insert w T, htree, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem hzS,
        Finset.card_insert_of_notMem hwT, hcS, hcT]
      decide
    · exact Finset.union_subset_union (Finset.subset_insert _ _) (Finset.subset_insert _ _)
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact Finset.mem_union_right _ hz
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact Finset.mem_union_right _ hw
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)

/-- Disjoint masks give at most one contact with a portal pair. -/
theorem portal_pair_unique_contact (s : Setup G) {t : ℕ × ℕ} (ht : s.type2 t)
    {z : V} (hz : z ∈ s.P) {x y : V} (hx : x ∈ s.portals t)
    (hy : y ∈ s.portals t) (hzx : G.Adj z x) (hzy : G.Adj z y) : x = y := by
  obtain ⟨a, b, R, he, _⟩ := shortfall_shortest s t ht
  have hp := (shortfall_portal_data s t ht a b he).1
  have hm := (interval_rigidity s).2.2.1 t ht a b he
  simp only [hp, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact (Finset.disjoint_left.mp hm (Finset.mem_filter.mpr ⟨hz, hzx.symm⟩)
      (Finset.mem_filter.mpr ⟨hz, hzy.symm⟩)).elim
  · exact (Finset.disjoint_left.mp hm (Finset.mem_filter.mpr ⟨hz, hzy.symm⟩)
      (Finset.mem_filter.mpr ⟨hz, hzx.symm⟩)).elim
  · rfl

/-- The bridge through a shared clique leaves no room for a component
occurring on only one side. -/
theorem beta_zero_edges_support_subset (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t v : ℕ × ℕ}
    (ht : zeroRow s t .beta) (hv : zeroRow s v .beta) (hne : t ≠ v)
    (hedge : ∀ x ∈ s.portals t, ∀ y ∈ s.portals v, ¬ G.Adj x y)
    (hshare : (s.intervalSupport t ∩ s.intervalSupport v).Nonempty) :
    s.intervalSupport t ⊆ s.intervalSupport v := by
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
  have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv.1).1).2
  obtain ⟨a, b, R, he, _⟩ := shortfall_shortest s t ht2
  obtain ⟨c, d, Q, he', _⟩ := shortfall_shortest s v hv2
  obtain ⟨hp, haP, hbP, hab, _⟩ := shortfall_portal_data s t ht2 a b he
  obtain ⟨hp', hcP, hdP, hcd, _⟩ := shortfall_portal_data s v hv2 c d he'
  have htfull : s.full t := ⟨ht2, by simpa using (zero_row_values s hb ht).2⟩
  have hvfull : s.full v := ⟨hv2, by simpa using (zero_row_values s hb hv).2⟩
  have htreeS : TreeOn G (s.portals t) := by
    rw [hp]; exact edge_tree (full_interval s t htfull a b he).1
  have htreeT : TreeOn G (s.portals v) := by
    rw [hp']; exact edge_tree (full_interval s v hvfull c d he').1
  obtain ⟨K, hKtv⟩ := hshare
  obtain ⟨hKt, hKv⟩ := Finset.mem_inter.mp hKtv
  have hKH := interval_support_subset s t hKt
  have hKP := (Finset.mem_filter.mp hKH).2.1
  have disj (j : ℕ × ℕ) (hj : j ∈ s.intervals) : Disjoint K (s.portals j) := by
    apply Finset.disjoint_left.mpr
    intro z hz hzj
    exact shortfall_portal_outside s hj hzj (hKP hz)
  have contact (j : ℕ × ℕ) (hj : K ∈ s.intervalSupport j) :
      ∃ z ∈ K, ∃ x ∈ s.portals j, G.Adj z x := by
    obtain ⟨x, hx, hKx⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hKx).2
    exact ⟨z, (Finset.mem_filter.mp hz).1, x, hx, (Finset.mem_filter.mp hz).2.symm⟩
  obtain ⟨B, hB, hBc, hBsub, hsubB⟩ := clique_bridge_two_edges
    (s.portals t) (s.portals v) K htreeS htreeT (by simp [hp, hab]) (by simp [hp', hcd])
    ⟨shortfall_portals_disjoint s t ht2.1 v hv2.1 hne, hedge⟩
    (disj t ht2.1) (disj v hv2.1)
    (clique_row_support s ht (Or.inr (Or.inr rfl)) K hKt)
    (fun z hz x hx y hy hxz hyz => portal_pair_unique_contact s ht2 (hKP hz) hx hy hxz hyz)
    (fun z hz x hx y hy hxz hyz => portal_pair_unique_contact s hv2 (hKP hz) hx hy hxz hyz)
    (contact t hKt) (contact v hKv)
  intro H hHt
  by_contra hHv
  have hHH := interval_support_subset s t hHt
  have hHP := (Finset.mem_filter.mp hHH).2.1
  have hHK : H ≠ K := by intro heq; exact hHv (heq.symm ▸ hKv)
  have hac := components_anticomplete hHH hKH hHK
  obtain ⟨r, hr, hHr⟩ := Finset.mem_biUnion.mp hHt
  obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hHr).2
  obtain ⟨hzH, hrz⟩ := Finset.mem_filter.mp hz
  have hzP := hHP hzH
  have hzB : z ∉ B := by
    intro hzB
    rcases Finset.mem_union.mp (hsubB hzB) with hzB | hzK
    · rcases Finset.mem_union.mp hzB with hzt | hzv
      · exact shortfall_portal_outside s ht2.1 hzt hzP
      · exact shortfall_portal_outside s hv2.1 hzv hzP
    · exact Finset.disjoint_left.mp hac.1 hzH hzK
  have htbig := hB.induce_insert_of_unique_adj hzB
    (hBsub (Finset.mem_union_left _ hr)) hrz.symm (by
      intro y hy hzy
      rcases Finset.mem_union.mp (hsubB hy) with hy | hy
      · rcases Finset.mem_union.mp hy with hy | hy
        · exact portal_pair_unique_contact s ht2 hzP hy hr hzy hrz.symm
        · exact (hHv (Finset.mem_biUnion.mpr ⟨y, hy,
            Finset.mem_filter.mpr ⟨hHH, z, Finset.mem_filter.mpr ⟨hzH, hzy.symm⟩⟩⟩)).elim
      · exact (hac.2 z hzH y hy hzy).elim)
  have hbound := (card_le_largestInducedTreeSize htbig).trans s.bad.2.2.1
  rw [Finset.card_insert_of_notMem hzB] at hbound
  omega

/-- Zero cross edges force equality of the two three-clique supports. -/
theorem beta_zero_edges_equal (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t v : ℕ × ℕ}
    (ht : zeroRow s t .beta) (hv : zeroRow s v .beta) (hne : t ≠ v)
    (hedge : ∀ x ∈ s.portals t, ∀ y ∈ s.portals v, ¬ G.Adj x y) :
    s.intervalSupport t = s.intervalSupport v := by
  have hs := beta_zero_edges_share s hb ht hv hne hedge
  apply Finset.Subset.antisymm (beta_zero_edges_support_subset s hb ht hv hne hedge hs)
  apply beta_zero_edges_support_subset s hb hv ht hne.symm
    (fun y hy x hx hxy => hedge x hx y hy hxy.symm)
  simpa [Finset.inter_comm] using hs

/-- The precise local beta information used in the final count. This is a
consequence of the paper's 0..4 cross-edge table, not an assumed graph law. -/
def BetaLocalComparison (s : Setup G) : Prop :=
  ∀ t ∈ s.positiveIntervals, ∀ v ∈ s.positiveIntervals, v ≠ t →
    2 ≤ incidences s (s.intervalSupport t) v ∧
      (incidences s (s.intervalSupport t) v ≤ 2 → s.commonAt v = s.commonAt t)

/-- The only remaining beta geometry is the zero-cross-edge shared-clique
bridge. The paper proves equal supports in this case; all nonzero counts
are already discharged above. -/
theorem beta_local_of_zero_support (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H)
    (hall : ∀ t ∈ s.positiveIntervals, zeroRow s t .beta)
    (hzero : ∀ t ∈ s.positiveIntervals, ∀ v ∈ s.positiveIntervals, t ≠ v →
      (∀ x ∈ s.portals t, ∀ y ∈ s.portals v, ¬ G.Adj x y) →
      (s.intervalSupport t ∩ s.intervalSupport v).Nonempty →
      s.intervalSupport t = s.intervalSupport v) : BetaLocalComparison s := by
  intro t ht v hv hvt
  by_cases he : ∃ x ∈ s.portals t, ∃ y ∈ s.portals v, G.Adj x y
  · exact beta_nonzero_edges_comparison s hb (hall t ht) (hall v hv) hvt.symm he
  · have hn : ∀ x ∈ s.portals t, ∀ y ∈ s.portals v, ¬ G.Adj x y := by
      intro x hx y hy hxy
      exact he ⟨x, hx, y, hy, hxy⟩
    have hshare := beta_zero_edges_share s hb (hall t ht) (hall v hv) hvt.symm hn
    have heq := hzero t ht v hv hvt.symm hn hshare
    have hfour := (clique_row_counts s hb (hall v hv) (Or.inr (Or.inr rfl))).2.2
    rw [heq]
    exact ⟨by omega, fun hh => by omega⟩

/-- The complete beta comparison, including the zero-edge bridge. -/
theorem beta_local_comparison (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H)
    (hall : ∀ t ∈ s.positiveIntervals, zeroRow s t .beta) : BetaLocalComparison s := by
  apply beta_local_of_zero_support s hb hall
  intro t ht v hv hne hedge _
  exact beta_zero_edges_equal s hb (hall t ht) (hall v hv) hne hedge

/-- The beta incidence comparison follows once the local cross-edge table
has been proved. -/
theorem beta_comparison_of_local (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H)
    (hall : ∀ t ∈ s.positiveIntervals, zeroRow s t .beta)
    (hne : s.positiveIntervals.Nonempty) (hloc : BetaLocalComparison s) :
    2 * s.Nplus ≤ zeroSurplus s + 7 := by
  have h₀ : zeroAbsent s .S₀ := by
    intro t ht
    have hbeta := (zero_row_values s hb (hall t ht.1)).1
    have hzero := (zero_row_values s hb ht).1
    simp at hbeta hzero
    omega
  obtain ⟨t, ht⟩ := hne
  exact three_clique_comparison_of_local s hb h₀ (Or.inr rfl) t (hall t ht)
    (fun v hv hvt => (hloc t ht v hv hvt).1)

/-- Final beta small-case counting, using the geometric
cross-edge table. A repeated common clique costs two incidences; other
intervals supply three into the anchor. -/
theorem beta_small_of_local (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅)
    (hall : ∀ t ∈ s.positiveIntervals, zeroRow s t .beta)
    (hsmall : s.Nplus = 3 ∨ s.Nplus = 4)
    (hloc : BetaLocalComparison s) : False := by
  have hacc := zero_accounting s hb ha
  have hd := zero_delta_nonneg s
  have h₀ : zeroAbsent s .S₀ := by
    intro t ht
    have hbeta := (zero_row_values s hb (hall t ht.1)).1
    have hzero := (zero_row_values s hb ht).1
    simp at hbeta hzero
    omega
  have hncard := positive_net_card s hb h₀
  obtain ⟨t, ht⟩ := zero_positive_nonempty s hb ha
  have hr := hall t ht
  have hc := clique_row_counts s hb hr (Or.inr (Or.inr rfl))
  simp only [reduceCtorEq, ↓reduceIte] at hc
  obtain ⟨K, hK⟩ := Finset.card_eq_one.mp hc.2.1
  have hKI : K ∈ s.intervalSupport t := by
    obtain ⟨_, w, u, he, _⟩ := hr
    exact common_subset s he (by simp [hK])
  have hcl := clique_row_support s hr (Or.inr (Or.inr rfl))
  let B := s.positiveIntervals.filter (fun v => s.commonAt v = s.commonAt t)
  have htB : t ∈ B := by simp [B, ht]
  have hrepeat := common_occurrences_cap s hb K (interval_support_subset s t hKI)
    (hcl K hKI) B (Finset.filter_subset _ _) (by
      intro v hv
      have he := (Finset.mem_filter.mp hv).2
      simp [he, hK])
  have hcap := incidence_sum_cap s hb (s.intervalSupport t)
    (interval_support_subset s t) hcl s.positiveIntervals
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  rw [hc.1] at hcap
  have hlow : ∀ v ∈ s.positiveIntervals.erase t,
      (3 - if v ∈ B then 1 else 0 : ℤ) ≤ incidences s (s.intervalSupport t) v := by
    intro v hv
    obtain ⟨hvt, hv⟩ := Finset.mem_erase.mp hv
    have hh := hloc t ht v hv hvt
    by_cases hvB : v ∈ B
    · simp [hvB]; exact hh.1
    · have hn : s.commonAt v ≠ s.commonAt t := by
        intro he
        exact hvB (Finset.mem_filter.mpr ⟨hv, he⟩)
      have hthree : 3 ≤ incidences s (s.intervalSupport t) v := by
        by_contra h
        exact hn (hh.2 (by omega))
      simpa [hvB] using hthree
  have hsum := Finset.sum_le_sum hlow
  have hsumI := Finset.sum_erase_add s.positiveIntervals
    (incidences s (s.intervalSupport t)) ht
  rw [hc.2.2] at hsumI
  have hsumL := Finset.sum_erase_add s.positiveIntervals
    (fun v => (3 - if v ∈ B then 1 else 0 : ℤ)) ht
  have hBsub : B ⊆ s.positiveIntervals := Finset.filter_subset _ _
  have hformula : (∑ v ∈ s.positiveIntervals, (3 - if v ∈ B then 1 else 0 : ℤ)) =
      3 * (s.positiveIntervals.card : ℤ) - (B.card : ℤ) := by
    simp [Finset.sum_sub_distrib, Finset.inter_eq_right.mpr hBsub, mul_comm]
  rw [hformula, if_pos htB] at hsumL
  rcases hsmall with hsmall | hsmall <;> norm_num at hcap <;> omega


/-- Every supported component supplies at least one forest vertex. -/
theorem supported_attachment_pos (s : Setup G) {x : V} {H : Finset V}
    (hH : H ∈ s.support x) : 1 ≤ attachment G H x := by
  have hHs := (Finset.mem_filter.mp hH).1
  exact Nat.succ_le_of_lt ((shortfall_weight_pos s hHs).trans_le
    (component_attachment H (mask G H x) (Finset.mem_filter.mp hHs).2.2.1
      (Finset.mem_filter.mp hH).2 (Finset.filter_subset _ _)))

/-- Oriented delta-clique data, including the exact 2,1,1 high-root
profile used by the equality cases in the paper. -/
theorem deltaCL_support_profile (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t : ℕ × ℕ}
    (ht : zeroRow s t .deltaCL) :
    ∃ x y K, s.portals t = {x, y} ∧ x ≠ y ∧
      s.commonAt t = {K} ∧ s.support x = s.intervalSupport t ∧
      s.support y = {K} ∧ s.F x = 4 ∧
      attachment G K x = 2 ∧
      ∀ H ∈ s.support x, H ≠ K → attachment G H x = 1 := by
  have hcl := clique_row_support s ht (Or.inr (Or.inl rfl))
  have hcounts := clique_row_counts s hb ht (Or.inr (Or.inl rfl))
  simp only [reduceCtorEq, ↓reduceIte] at hcounts
  obtain ⟨K, hK⟩ := Finset.card_eq_one.mp hcounts.2.1
  obtain ⟨htp, a, b, he, hc⟩ := ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp htp).1).2
  obtain ⟨hp, haP, hbP, hab, hsup⟩ := shortfall_portal_data s t ht2 a b he
  have hcommon : s.common a b = {K} := (zero_commonAt s he).symm.trans hK
  have hKm : K ∈ s.support a ∧ K ∈ s.support b := by
    simpa only [Setup.common, Finset.mem_inter] using
      (show K ∈ s.common a b by simp [hcommon])
  have htwo := shortfall_common_attachment_two s t ht2 a b he K hKm.1 hKm.2
  have hw := shortfall_count_weights s hb t ht2 a b he
  dsimp only at hw
  have exempty (x y : V) (hs : s.exclusive x y ⊆ s.intervalSupport t)
      (hz : s.wt (s.exclusive x y) = 0) : s.support x ⊆ s.support y := by
    have hcard := clique_weight_card s (s.exclusive x y)
      (hs.trans (interval_support_subset s t)) (fun H hH => hcl H (hs hH))
    have hem : s.exclusive x y = ∅ := Finset.card_eq_zero.mp (by omega)
    exact Finset.sdiff_eq_empty_iff_subset.mp hem
  have hsa : s.exclusive a b ⊆ s.intervalSupport t := by
    rw [hsup]; exact Finset.sdiff_subset.trans Finset.subset_union_left
  have hsb : s.exclusive b a ⊆ s.intervalSupport t := by
    rw [hsup]; exact Finset.sdiff_subset.trans Finset.subset_union_right
  have horient :
      (s.support a = s.intervalSupport t ∧ s.support b = {K}) ∨
      (s.support b = s.intervalSupport t ∧ s.support a = {K}) := by
    simp only [ZeroRow.counts] at hc
    rcases hc.2.2.2.2.2 with hc' | hc'
    · have hsub := exempty b a hsb (by omega)
      left
      constructor
      · rw [hsup, Finset.union_eq_left.mpr hsub]
      · rw [← hcommon]
        exact (Finset.inter_eq_right.mpr hsub).symm
    · have hsub := exempty a b hsa (by omega)
      right
      constructor
      · rw [hsup, Finset.union_eq_right.mpr hsub]
      · rw [← hcommon]
        exact (Finset.inter_eq_left.mpr hsub).symm
  have profile (x : V) (hx : x ∉ s.P) (hs : s.support x = s.intervalSupport t)
      (hKx : K ∈ s.support x) (htwo : 2 ≤ attachment G K x) :
      s.F x = 4 ∧ attachment G K x = 2 ∧
        ∀ H ∈ s.support x, H ≠ K → attachment G H x = 1 := by
    have hbound := root_budget s x hx
    have hKval : attachment G K x = 2 := by
      have hle := clique_attachment_le_two (hcl K (hs ▸ hKx)) x
      omega
    have hcard : ((s.support x).erase K).card = 2 := by
      have hh := Finset.card_erase_add_one hKx
      have hsc : (s.support x).card = 3 := hs ▸ hcounts.1
      omega
    have hsum := Finset.sum_erase_add (s.support x) (fun H => attachment G H x) hKx
    rw [← zero_root_sum s x, hKval] at hsum
    have hlow : ∑ H ∈ (s.support x).erase K, 1 ≤
        ∑ H ∈ (s.support x).erase K, attachment G H x :=
      Finset.sum_le_sum (fun H hH => supported_attachment_pos s (Finset.mem_of_mem_erase hH))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard] at hlow
    refine ⟨by omega, hKval, ?_⟩
    have heq : (∑ H ∈ (s.support x).erase K, attachment G H x) =
        ∑ H ∈ (s.support x).erase K, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard]; omega
    have hpoint := (Finset.sum_eq_sum_iff_of_le
      (fun H hH => supported_attachment_pos s (Finset.mem_of_mem_erase hH))).mp heq.symm
    intro H hH hne
    exact (hpoint H (Finset.mem_erase.mpr ⟨hne, hH⟩)).symm
  rcases horient with ⟨hsa, hsb⟩ | ⟨hsb, hsa⟩
  · exact ⟨a, b, K, hp, hab, hK, hsa, hsb, profile a haP hsa hKm.1 htwo.1⟩
  · exact ⟨b, a, K, by simpa [Finset.pair_comm] using hp, hab.symm, hK, hsb, hsa,
      profile b hbP hsb hKm.2 htwo.2⟩

/-- A delta-clique anchor's common clique must occur in any remaining
row supplying only two incidences. -/
theorem deltaCL_two_incidences_meet_common (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) {t v : ℕ × ℕ}
    (ht : zeroRow s t .deltaCL)
    (hv : zeroRow s v .deltaCL ∨ zeroRow s v .beta) (hne : t ≠ v)
    (hsmall : incidences s (s.intervalSupport t) v ≤ 2) :
    s.commonAt t ⊆ s.intervalSupport v := by
  obtain ⟨x, x', K, hp, hxx, hK, hsx, hsx', hFx, hKx, hxone⟩ :=
    deltaCL_support_profile s hb ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
  have hvp : v ∈ s.positiveIntervals := hv.elim (fun h => h.1) (fun h => h.1)
  have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hvp).1).2
  have hx : x ∈ s.portals t := by simp [hp]
  have hxP := shortfall_portal_outside s ht2.1 hx
  have hdis := shortfall_portals_disjoint s t ht2.1 v hv2.1 hne
  have hxy (y : V) (hy : y ∈ s.portals v) : x ≠ y := by
    intro heq; exact Finset.disjoint_left.mp hdis hx (heq.symm ▸ hy)
  rw [hK, Finset.singleton_subset_iff]
  by_contra hmiss
  have hxone' (y : V) (hy : y ∈ s.portals v) (H : Finset V)
      (hH : H ∈ s.support x ∩ s.support y) : attachment G H x = 1 := by
    apply hxone H (Finset.mem_inter.mp hH).1
    intro heq
    exact hmiss (heq ▸ Finset.mem_biUnion.mpr ⟨y, hy, (Finset.mem_inter.mp hH).2⟩)
  have overlap (y : V) (hy : y ∈ s.portals v) (hFy : 3 ≤ s.F y) (m : ℕ)
      (hval : ∀ H ∈ s.support x ∩ s.support y,
        attachment G H x + attachment G H y ≤ m) :
      (s.F y : ℤ) + 1 ≤ m * ((s.support x ∩ s.support y).card : ℤ) := by
    have hov := high_root_overlap s x y hxP (shortfall_portal_outside s hv2.1 hy)
      (hxy y hy) hFx hFy
    have hsum : (∑ H ∈ s.support x ∩ s.support y,
        (attachment G H x + attachment G H y : ℕ)) ≤
        m * (s.support x ∩ s.support y).card := by
      calc
        _ ≤ ∑ _H ∈ s.support x ∩ s.support y, m := Finset.sum_le_sum hval
        _ = _ := by simp [mul_comm]
    have hsumZ : (∑ H ∈ s.support x ∩ s.support y,
        (attachment G H x + attachment G H y : ℤ)) ≤
        m * ((s.support x ∩ s.support y).card : ℤ) := by exact_mod_cast hsum
    rw [hFx] at hov
    omega
  rcases hv with hv | hv
  · obtain ⟨y, y', L, hp', hyy, hL, hsy, hsy', hFy, hLy, hyone⟩ :=
      deltaCL_support_profile s hb hv
    have hy : y ∈ s.portals v := by simp [hp']
    by_cases hLx : L ∈ s.support x
    · have htwo := high_roots_two_shared s x y hxP (shortfall_portal_outside s hv2.1 hy)
        (hxy y hy) hFx hFy (by
          intro H hH
          have hcl := clique_row_support s ht (Or.inr (Or.inl rfl)) H
            (hsx ▸ (Finset.mem_inter.mp hH).1)
          exact ⟨clique_attachment_le_two hcl x, clique_attachment_le_two hcl y⟩)
      have hlow : 1 ≤ (s.support x ∩ s.support y').card :=
        Finset.card_pos.mpr ⟨L, Finset.mem_inter.mpr ⟨hLx, by simp [hsy']⟩⟩
      rw [incidences_by_portals, hp', Finset.sum_pair hyy, ← hsx] at hsmall
      omega
    · have hov := overlap y hy (by omega) 2 (by
        intro H hH
        rw [hxone' y hy H hH, hyone H (Finset.mem_inter.mp hH).2 (by
          intro heq; exact hLx (heq ▸ (Finset.mem_inter.mp hH).1))])
      have hle := portal_incidence_le s (s.intervalSupport t) v y hy
      rw [hsx] at hov
      rw [hFy] at hov
      omega
  · obtain ⟨a, b, L, A, B, he, hab, hp', hL, hsa, hsb, _, _, _, hFa, hFb⟩ :=
      beta_supports s hb hv
    have htwo (y : V) (hy : y ∈ s.portals v) (hFy : 3 ≤ s.F y) :
        2 ≤ (s.support x ∩ s.support y).card := by
      have hov := overlap y hy hFy 3 (by
        intro H hH
        have hcl := clique_row_support s ht (Or.inr (Or.inl rfl)) H
          (hsx ▸ (Finset.mem_inter.mp hH).1)
        have hle := clique_attachment_le_two hcl y
        rw [hxone' y hy H hH]
        omega)
      omega
    have ha := htwo a (by simp [hp']) hFa
    have hb' := htwo b (by simp [hp']) hFb
    rw [incidences_by_portals, hp', Finset.sum_pair hab, ← hsx] at hsmall
    omega

/-- Only delta-clique and beta rows remain after the previous exclusions. -/
theorem deltaCL_or_beta (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H)
    (h₀ : zeroAbsent s .S₀) (h₁ : zeroAbsent s .S₁)
    (hnc : zeroAbsent s .deltaNC) (hα : zeroAbsent s .alpha)
    {t : ℕ × ℕ} (ht : t ∈ s.positiveIntervals) :
    zeroRow s t .deltaCL ∨ zeroRow s t .beta := by
  obtain ⟨r, hr⟩ := zero_row_exhaustive s hb t ht
  cases r with
  | S₀ => exact (h₀ t hr).elim
  | S₁ => exact (h₁ t hr).elim
  | alpha => exact (hα t hr).elim
  | deltaNC => exact (hnc t hr).elim
  | deltaCL => exact Or.inl hr
  | beta => exact Or.inr hr

/-- Four positive intervals overload the delta-clique anchor's common
clique: its two own contacts and three further contacts exceed the budget. -/
theorem deltaCL_four_impossible (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅)
    (h₀ : zeroAbsent s .S₀) (h₁ : zeroAbsent s .S₁)
    (hnc : zeroAbsent s .deltaNC) (hα : zeroAbsent s .alpha)
    {t : ℕ × ℕ} (ht : zeroRow s t .deltaCL) (hn : s.Nplus = 4) : False := by
  have hacc := zero_accounting s hb ha
  have hd := zero_delta_nonneg s
  have hE : zeroSurplus s ≤ 1 := by omega
  have hncard := positive_net_card s hb h₀
  have hcard : s.positiveIntervals.card = 4 := by omega
  have herase : (s.positiveIntervals.erase t).card = 3 := by
    have hh := Finset.card_erase_add_one ht.1
    omega
  have hcounts := clique_row_counts s hb ht (Or.inr (Or.inl rfl))
  simp only [reduceCtorEq, ↓reduceIte] at hcounts
  have hcl := clique_row_support s ht (Or.inr (Or.inl rfl))
  obtain ⟨x, hx, hFx⟩ := deltaCL_high s hb ht
  have hlow (v : ℕ × ℕ) (hv : v ∈ s.positiveIntervals.erase t) :
      2 ≤ incidences s (s.intervalSupport t) v :=
    high_clique_anchor_local s hb h₀ h₁ ht.1 hcl x hx hFx
      (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1
  have hcap := incidence_sum_cap s hb (s.intervalSupport t) (interval_support_subset s t)
    hcl s.positiveIntervals ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  rw [hcounts.1] at hcap
  have hsum := Finset.sum_erase_add s.positiveIntervals (incidences s (s.intervalSupport t)) ht.1
  rw [hcounts.2.2] at hsum
  have hsumlow := Finset.sum_le_sum hlow
  have hconst : (∑ _v ∈ s.positiveIntervals.erase t, (2 : ℤ)) = 6 := by simp [herase]
  rw [hconst] at hsumlow
  have hsumEq : (∑ _v ∈ s.positiveIntervals.erase t, (2 : ℤ)) =
      ∑ v ∈ s.positiveIntervals.erase t, incidences s (s.intervalSupport t) v := by
    rw [hconst]; omega
  have htwo := (Finset.sum_eq_sum_iff_of_le hlow).mp hsumEq
  obtain ⟨K, hK⟩ := Finset.card_eq_one.mp hcounts.2.1
  obtain ⟨a, b, he, _⟩ := ht.2
  have hKI : K ∈ s.intervalSupport t := common_subset s he (by simp [hK])
  have hKH := interval_support_subset s t hKI
  have hcapK := incidence_sum_cap s hb {K} (by simpa using hKH)
    (by simpa using hcl K hKI) s.positiveIntervals
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hlowK (v : ℕ × ℕ) (hv : v ∈ s.positiveIntervals.erase t) :
      1 ≤ incidences s {K} v := by
    obtain ⟨hvt, hvp⟩ := Finset.mem_erase.mp hv
    have hKv := deltaCL_two_incidences_meet_common s hb ht
      (deltaCL_or_beta s hb h₀ h₁ hnc hα hvp) hvt.symm (by rw [← htwo v hv])
    have hmem : K ∈ s.intervalSupport v := hKv (by simp [hK])
    have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hvp).1).2
    have hi := incidences_intersections s {K} hv2
    have hi1 : ({K} ∩ s.intervalSupport v).card = 1 := by simp [hmem]
    rw [hi1] at hi
    have hh : 0 ≤ (({K} ∩ s.commonAt v).card : ℤ) := by positivity
    omega
  have hsumKlow := Finset.sum_le_sum hlowK
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
  have hselfK := incidences_intersections s {K} ht2
  simp only [Finset.singleton_inter_of_mem hKI, hK, Finset.inter_self,
    Finset.card_singleton] at hselfK
  have hsumK := Finset.sum_erase_add s.positiveIntervals (incidences s {K}) ht.1
  simp only [Finset.sum_const, nsmul_eq_mul, herase, Nat.cast_ofNat, mul_one] at hsumKlow
  simp only [Finset.card_singleton, Nat.cast_one] at hcapK
  omega

/-- The three-interval case has contributions exactly three and two.
The two-incidence interval exhausts the remaining common-clique contact,
so the three-incidence interval misses that clique. -/
theorem deltaCL_three_contributions (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅)
    (h₀ : zeroAbsent s .S₀) (h₁ : zeroAbsent s .S₁)
    (hnc : zeroAbsent s .deltaNC) (hα : zeroAbsent s .alpha)
    {t : ℕ × ℕ} (ht : zeroRow s t .deltaCL) (hn : s.Nplus = 3) :
    ∃ u v, u ≠ t ∧ v ≠ t ∧ u ≠ v ∧ s.positiveIntervals = {t, u, v} ∧
      incidences s (s.intervalSupport t) u = 3 ∧
      incidences s (s.intervalSupport t) v = 2 ∧
      s.commonAt t ⊆ s.intervalSupport v ∧
      Disjoint (s.commonAt t) (s.intervalSupport u) := by
  have hacc := zero_accounting s hb ha
  have hd := zero_delta_nonneg s
  have hE : zeroSurplus s = 0 := by omega
  have hncard := positive_net_card s hb h₀
  have hcard : s.positiveIntervals.card = 3 := by omega
  have herase : (s.positiveIntervals.erase t).card = 2 := by
    have hh := Finset.card_erase_add_one ht.1
    omega
  obtain ⟨u, v, huv, huvset⟩ := Finset.card_eq_two.mp herase
  have hu : u ∈ s.positiveIntervals.erase t := by simp [huvset]
  have hv : v ∈ s.positiveIntervals.erase t := by simp [huvset]
  obtain ⟨hut, hup⟩ := Finset.mem_erase.mp hu
  obtain ⟨hvt, hvp⟩ := Finset.mem_erase.mp hv
  have hset : s.positiveIntervals = {t, u, v} := by
    rw [← Finset.insert_erase ht.1, huvset]
  have hcounts := clique_row_counts s hb ht (Or.inr (Or.inl rfl))
  simp only [reduceCtorEq, ↓reduceIte] at hcounts
  have hcl := clique_row_support s ht (Or.inr (Or.inl rfl))
  obtain ⟨x, hx, hFx⟩ := deltaCL_high s hb ht
  have huLow := high_clique_anchor_local s hb h₀ h₁ ht.1 hcl x hx hFx hup hut
  have hvLow := high_clique_anchor_local s hb h₀ h₁ ht.1 hcl x hx hFx hvp hvt
  have hcap := incidence_sum_cap s hb (s.intervalSupport t) (interval_support_subset s t)
    hcl s.positiveIntervals ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hsum := Finset.sum_erase_add s.positiveIntervals (incidences s (s.intervalSupport t)) ht.1
  rw [huvset, Finset.sum_pair huv, hcounts.2.2] at hsum
  rw [hcounts.1, hE] at hcap
  have hsumle : incidences s (s.intervalSupport t) u +
      incidences s (s.intervalSupport t) v ≤ 5 := by omega
  obtain ⟨K, hK⟩ := Finset.card_eq_one.mp hcounts.2.1
  obtain ⟨a, b, he, _⟩ := ht.2
  have hKI : K ∈ s.intervalSupport t := common_subset s he (by simp [hK])
  have hKH := interval_support_subset s t hKI
  have hcapK := incidence_sum_cap s hb {K} (by simpa using hKH)
    (by simpa using hcl K hKI) s.positiveIntervals
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
  have hselfK := incidences_intersections s {K} ht2
  simp only [Finset.singleton_inter_of_mem hKI, hK, Finset.inter_self,
    Finset.card_singleton] at hselfK
  have hsumK := Finset.sum_erase_add s.positiveIntervals (incidences s {K}) ht.1
  rw [huvset, Finset.sum_pair huv] at hsumK
  simp only [Finset.card_singleton, Nat.cast_one, hE] at hcapK
  have hsumKle : incidences s {K} u + incidences s {K} v ≤ 1 := by omega
  have hit (j : ℕ × ℕ) (hjp : j ∈ s.positiveIntervals) (hmem : K ∈ s.intervalSupport j) :
      1 ≤ incidences s {K} j := by
    have hj2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hjp).1).2
    have hi := incidences_intersections s {K} hj2
    have hi1 : ({K} ∩ s.intervalSupport j).card = 1 := by simp [hmem]
    rw [hi1] at hi
    have hh : 0 ≤ (({K} ∩ s.commonAt j).card : ℤ) := by positivity
    omega
  have twohits (j : ℕ × ℕ) (hjp : j ∈ s.positiveIntervals) (hjt : j ≠ t)
      (hij : incidences s (s.intervalSupport t) j = 2) : K ∈ s.intervalSupport j :=
    deltaCL_two_incidences_meet_common s hb ht
      (deltaCL_or_beta s hb h₀ h₁ hnc hα hjp) hjt.symm (by omega) (by simp [hK])
  have hnotboth : ¬ (incidences s (s.intervalSupport t) u = 2 ∧
      incidences s (s.intervalSupport t) v = 2) := by
    rintro ⟨hu2, hv2⟩
    have hku := hit u hup (twohits u hup hut hu2)
    have hkv := hit v hvp (twohits v hvp hvt hv2)
    omega
  have hcases :
      (incidences s (s.intervalSupport t) u = 3 ∧ incidences s (s.intervalSupport t) v = 2) ∨
      (incidences s (s.intervalSupport t) v = 3 ∧ incidences s (s.intervalSupport t) u = 2) := by omega
  have finish (j k : ℕ × ℕ) (hjp : j ∈ s.positiveIntervals) (hkp : k ∈ s.positiveIntervals)
      (hkt : k ≠ t) (hik : incidences s (s.intervalSupport t) k = 2)
      (hsum : incidences s {K} j + incidences s {K} k ≤ 1) :
      s.commonAt t ⊆ s.intervalSupport k ∧ Disjoint (s.commonAt t) (s.intervalSupport j) := by
    have hk := twohits k hkp hkt hik
    have hkone := hit k hkp hk
    have hjmiss : K ∉ s.intervalSupport j := by
      intro hj
      have hjone := hit j hjp hj
      omega
    simpa [hK] using And.intro hk hjmiss
  rcases hcases with ⟨hu3, hv2⟩ | ⟨hv3, hu2⟩
  · exact ⟨u, v, hut, hvt, huv, hset, hu3, hv2,
      finish u v hup hvp hvt hv2 hsumKle⟩
  · exact ⟨v, u, hvt, hut, huv.symm, by simpa [Finset.pair_comm] using hset, hv3, hu2,
      finish v u hvp hup hut hu2 (by omega)⟩

/-- In the three-interval case all nine incidences into the anchor support
are exhausted. A residual hitting portal must share this support, by the
same induced-tree separation used earlier in the shortfall proof; it would
supply a tenth incidence. This directly finishes the paper's exhausted-
boundary argument without naming the intermediate four-clique configuration. -/
theorem deltaCL_three_impossible (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅)
    (h₀ : zeroAbsent s .S₀) (h₁ : zeroAbsent s .S₁)
    (hnc : zeroAbsent s .deltaNC) (hα : zeroAbsent s .alpha)
    {t : ℕ × ℕ} (ht : zeroRow s t .deltaCL) (hn : s.Nplus = 3) : False := by
  have hacc := zero_accounting s hb ha
  have hd := zero_delta_nonneg s
  have hE : zeroSurplus s = 0 := by omega
  obtain ⟨u, v, hut, hvt, huv, hset, hu3, hv2, _⟩ :=
    deltaCL_three_contributions s hb ha h₀ h₁ hnc hα ht hn
  have hcounts := clique_row_counts s hb ht (Or.inr (Or.inl rfl))
  simp only [reduceCtorEq, ↓reduceIte] at hcounts
  have hcl := clique_row_support s ht (Or.inr (Or.inl rfl))
  have hsum : (∑ j ∈ s.positiveIntervals, incidences s (s.intervalSupport t) j) = 9 := by
    rw [hset, Finset.sum_insert (by simp [hut.symm, hvt.symm]), Finset.sum_pair huv,
      hcounts.2.2, hu3, hv2]
    norm_num
  obtain ⟨D, hD⟩ := shortfall_residual_exists s
  obtain ⟨hboundary, hcard⟩ := shortfall_residual_boundary s D hD
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (boundary G D).card by omega)
  rw [hboundary] at hx
  obtain ⟨hxS, hit⟩ := Finset.mem_filter.mp hx
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxS
  have hjnot : j ∉ s.positiveIntervals := by
    intro hjp
    rcases deltaCL_or_beta s hb h₀ h₁ hnc hα hjp with hrow | hrow
    · exact zero_row_no_hits s hb D hD hrow (by decide) x hxj hit
    · exact zero_row_no_hits s hb D hD hrow (by decide) x hxj hit
  obtain ⟨y, y', K, hp, hyy, hK, hys, hy's, hyF, _⟩ :=
    deltaCL_support_profile s hb ht
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht.1).1).2
  have hyt : y ∈ s.portals t := by simp [hp]
  have hyS : y ∈ s.Sall := Finset.mem_biUnion.mpr ⟨t, ht2.1, hyt⟩
  have hmeet := zero_four_root_meets_residual s D hD y hyS
    (shortfall_portal_outside s ht2.1 hyt) hyF x hxS hit
  rw [hys] at hmeet
  have hpos := Finset.card_pos.mpr hmeet
  have hle := portal_incidence_le s (s.intervalSupport t) j x hxj
  have hcap := incidence_sum_cap s hb (s.intervalSupport t) (interval_support_subset s t)
    hcl (insert j s.positiveIntervals) (by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hj
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.1)
  rw [Finset.sum_insert hjnot, hsum, hcounts.1, hE] at hcap
  omega

/-- The three- and four-interval exhausted-incidence contradictions. -/
theorem zero_deltaCL_small (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅)
    (h₀ : zeroAbsent s .S₀) (h₁ : zeroAbsent s .S₁)
    (hnc : zeroAbsent s .deltaNC) (hα : zeroAbsent s .alpha)
    (t : ℕ × ℕ) (ht : zeroRow s t .deltaCL)
    (hsmall : s.Nplus = 3 ∨ s.Nplus = 4) : False := by
  rcases hsmall with hthree | hfour
  · exact deltaCL_three_impossible s hb ha h₀ h₁ hnc hα ht hthree
  · exact deltaCL_four_impossible s hb ha h₀ h₁ hnc hα ht hfour

/-- Paper's beta incidence comparison, including the complete cross-edge split. -/
theorem zero_beta_comparison (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅)
    (hall : ∀ t ∈ s.positiveIntervals, zeroRow s t .beta) :
    2 * s.Nplus ≤ zeroSurplus s + 7 := by
  exact beta_comparison_of_local s hb hall (zero_positive_nonempty s hb ha)
    (beta_local_comparison s hb hall)

/-- The final beta small-case contradiction. -/
theorem zero_beta_small (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅)
    (hall : ∀ t ∈ s.positiveIntervals, zeroRow s t .beta)
    (hsmall : s.Nplus = 3 ∨ s.Nplus = 4) : False := by
  exact beta_small_of_local s hb ha hall hsmall (beta_local_comparison s hb hall)

end K3.ZeroB

-- Audit every theorem, including both completed small-case branches.
#print axioms K3.ZeroB.positive_net_one
#print axioms K3.ZeroB.positive_net_card
#print axioms K3.ZeroB.clique_surplus
#print axioms K3.ZeroB.incidence_sum_cap
#print axioms K3.ZeroB.anchor_comparison
#print axioms K3.ZeroB.high_root_overlap
#print axioms K3.ZeroB.high_roots_two_shared
#print axioms K3.ZeroB.interval_support_subset
#print axioms K3.ZeroB.common_subset
#print axioms K3.ZeroB.clique_weight_card
#print axioms K3.ZeroB.self_incidences
#print axioms K3.ZeroB.clique_row_support
#print axioms K3.ZeroB.clique_row_counts
#print axioms K3.ZeroB.alpha_comparison_of_local
#print axioms K3.ZeroB.three_clique_comparison_of_local
#print axioms K3.ZeroB.clique_attachment_le_two
#print axioms K3.ZeroB.incidences_by_portals
#print axioms K3.ZeroB.portal_incidence_le
#print axioms K3.ZeroB.clique_common_root_values
#print axioms K3.ZeroB.high_clique_anchor_local
#print axioms K3.ZeroB.alpha_high
#print axioms K3.ZeroB.zero_alpha_comparison
#print axioms K3.ZeroB.deltaCL_high
#print axioms K3.ZeroB.zero_deltaCL_comparison
#print axioms K3.ZeroB.row_common_clique
#print axioms K3.ZeroB.row_attachment_le_two
#print axioms K3.ZeroB.deltaNC_common
#print axioms K3.ZeroB.deltaNC_support
#print axioms K3.ZeroB.deltaNC_high
#print axioms K3.ZeroB.deltaNC_high_overlap
#print axioms K3.ZeroB.deltaNC_all_common
#print axioms K3.ZeroB.zero_deltaNC_comparison
#print axioms K3.ZeroB.common_occurrences_cap
#print axioms K3.ZeroB.beta_comparison_of_local
#print axioms K3.ZeroB.beta_small_of_local
#print axioms K3.ZeroB.zero_deltaCL_small
#print axioms K3.ZeroB.zero_beta_comparison
#print axioms K3.ZeroB.zero_beta_small

-- Round 2 geometric helper audit.
#print axioms K3.ZeroB.beta_supports
#print axioms K3.ZeroB.beta_adjacent_roots_meet
#print axioms K3.ZeroB.beta_four_edges_common
#print axioms K3.ZeroB.incidences_intersections
#print axioms K3.ZeroB.beta_mutual_common_comparison
#print axioms K3.ZeroB.beta_four_edges_comparison
#print axioms K3.ZeroB.unique_leaf_budget
#print axioms K3.ZeroB.beta_backbone_subset
#print axioms K3.ZeroB.beta_mixed_root_subset
#print axioms K3.ZeroB.beta_nonzero_edges_common
#print axioms K3.ZeroB.beta_nonzero_edges_comparison
#print axioms K3.ZeroB.beta_zero_edges_share
#print axioms K3.ZeroB.beta_local_of_zero_support

-- Round 3 bridge audit.
#print axioms K3.ZeroB.clique_bridge_two_edges
#print axioms K3.ZeroB.portal_pair_unique_contact
#print axioms K3.ZeroB.beta_zero_edges_support_subset
#print axioms K3.ZeroB.beta_zero_edges_equal
#print axioms K3.ZeroB.beta_local_comparison

#print axioms K3.ZeroB.supported_attachment_pos
#print axioms K3.ZeroB.deltaCL_support_profile

#print axioms K3.ZeroB.deltaCL_two_incidences_meet_common
#print axioms K3.ZeroB.deltaCL_or_beta

#print axioms K3.ZeroB.deltaCL_four_impossible

#print axioms K3.ZeroB.deltaCL_three_contributions

#print axioms K3.ZeroB.deltaCL_three_impossible
