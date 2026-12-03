/- k3hand/sec2_structure.tex: the case with a saturated singleton (a >= 1). -/
import K3.ShortfallCore
namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The singleton term retains its whole deficit, and a full singleton
contributes two additional units to the half-row. -/
theorem sfsat_singleton_cost (s : Setup G) (u : V) (hu : u ∈ s.saturated)
    (t : ℕ × ℕ) (ht : t ∈ s.B₁) :
    2 * s.lowDeficit t + (if s.wt (s.intervalSupport t) = 3 then 4 else 0) ≤
      2 * (s.wt (s.support u ∩ s.intervalSupport t) : ℤ) + 2 * s.lowDeficit t := by
  by_cases hw : s.wt (s.intervalSupport t) = 3
  · have hh := shortfall_full_singleton_row s u hu t ht hw
    have hd : s.lowDeficit t = 0 := by simp [Setup.lowDeficit, hw]
    simpa [hw, hd] using hh
  · simp only [if_neg hw]
    have : (0 : ℤ) ≤ s.wt (s.support u ∩ s.intervalSupport t) := by positivity
    omega

/-- The half-row with the full-singleton cost included. The low deficit
is kept as an integer sum, so weight-one singletons retain both units. -/
theorem sfsat_half_row (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (u : V) (hu : u ∈ s.saturated) :
    2 * ((s.saturated.card : ℤ) - 1) + 3 * (s.B₂.card : ℤ) +
      2 * ((s.B₁.filter fun t => s.wt (s.intervalSupport t) = 3).card : ℤ) +
      (∑ t ∈ s.B₁, s.lowDeficit t) ≤ 6 := by
  have hr := row_inequality s hb u hu
  have ho := shortfall_Omega_nonneg s hb u
  have hout (x : V) (hx : x ∈ s.saturated) : x ∉ s.P := by
    obtain ⟨_, ⟨t, ht, hxt⟩, _⟩ := Finset.mem_filter.mp hx
    exact shortfall_portal_outside s ht.1 hxt
  have hroots : 4 * ((s.saturated.erase u).card : ℤ) ≤
      ∑ v ∈ s.saturated.erase u, (2 * (s.wt (s.support u ∩ s.support v) : ℤ) - 2) := by
    calc
      _ = ∑ _v ∈ s.saturated.erase u, (4 : ℤ) := by simp [mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
        have hh := weight_four_overlap s u v (hout u hu) (hout v hv) hne.symm
          (Finset.mem_filter.mp hu).2.2 (Finset.mem_filter.mp hv).2.2
        omega
  have hsingle := Finset.sum_le_sum (s := s.B₁) (fun t ht =>
    sfsat_singleton_cost s u hu t ht)
  have hbonus : (∑ t ∈ s.B₁, (if s.wt (s.intervalSupport t) = 3 then (4 : ℤ) else 0)) =
      4 * ((s.B₁.filter fun t => s.wt (s.intervalSupport t) = 3).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbonus] at hsingle
  have hpair : (∑ t ∈ s.B₂, s.rowCost u t) = 6 * (s.B₂.card : ℤ) := by
    have he : ∀ t ∈ s.B₂, s.rowCost u t = 6 := fun t ht =>
      shortfall_saturated_row_cost s u hu t (Finset.mem_filter.mp ht).2
    rw [Finset.sum_congr rfl he]
    simp [mul_comm]
  have hc : ((s.saturated.erase u).card : ℤ) + 1 = s.saturated.card := by
    exact_mod_cast Finset.card_erase_add_one hu
  rw [hpair] at hr
  omega

/-- Unpartitioned net balance, convenient when charging hitting intervals
before splitting them into the six positive types. -/
theorem sfsat_net_balance (s : Setup G) :
    3 + ((∑ H ∈ s.Hs \ s.equalityComponents, s.phi H) +
      ∑ H ∈ s.equalityComponents, (weight G H : ℤ) * s.sigma H) +
      (∑ t ∈ s.B₁, s.lowDeficit t) =
      (s.saturated.card : ℤ) + ∑ t ∈ s.B₂, s.net t := by
  have hn := net_identity s
  have hp := net_partition_identity s
  have hs : (∑ t ∈ s.B₂, s.net t) =
      (∑ t ∈ s.B₂, (s.wt (s.commonAt t ∩ s.equalityComponents) : ℤ)) -
      ∑ t ∈ s.B₂, s.deficit t := by
    simp only [Setup.net, Finset.sum_sub_distrib]
  unfold Setup.Dlow at hp
  omega

/-- Saturated singletons cannot hit the residual component. -/
theorem sfsat_saturated_no_hit (s : Setup G) (D : Finset V)
    (hD : s.ResidualComponent D) (x : V) (hx : x ∈ s.saturated) :
    ¬ (mask G D x).Nonempty := by
  obtain ⟨_, ⟨t, ht, hxt⟩, hwt⟩ := Finset.mem_filter.mp hx
  intro hm
  have hF := shortfall_residual_hit_F s D hD t ht.1 x hxt hm
  have hw := shortfall_support_le_F s x
  omega

/-- Residual boundary capacity before the S/non-S split. Each hitting
Type-2 interval contributes at most two; each singleton contributes at
most one, charged either to its full count or to its low deficit. -/
theorem sfsat_hit_bound (s : Setup G) (D : Finset V) (hD : s.ResidualComponent D) :
    3 ≤ 2 * ((s.B₂.filter fun t => ∃ x ∈ s.portals t,
        (mask G D x).Nonempty).card : ℤ) +
      ((s.B₁.filter fun t => s.wt (s.intervalSupport t) = 3).card : ℤ) +
      ∑ t ∈ s.B₁, s.lowDeficit t := by
  let hit : V → ℕ := fun x => if (mask G D x).Nonempty then 1 else 0
  have hsat : (∑ x ∈ s.saturated, hit x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    exact if_neg (sfsat_saturated_no_hit s D hD x hx)
  have hsingle : (∑ t ∈ s.B₁, (∑ x ∈ s.portals t, hit x : ℕ) : ℤ) ≤
      ((s.B₁.filter fun t => s.wt (s.intervalSupport t) = 3).card : ℤ) +
      ∑ t ∈ s.B₁, s.lowDeficit t := by
    have hh : (∑ t ∈ s.B₁, (∑ x ∈ s.portals t, hit x : ℕ) : ℤ) ≤
        ∑ t ∈ s.B₁, ((if s.wt (s.intervalSupport t) = 3 then (1 : ℤ) else 0) +
          s.lowDeficit t) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨x, _, hp, _⟩ := shortfall_singleton s t (Finset.mem_filter.mp ht).2.1
      rw [hp, Finset.sum_singleton]
      have hw := shortfall_low_singleton_weight s t ht
      have hd : s.lowDeficit t = 3 - (s.wt (s.intervalSupport t) : ℤ) := rfl
      dsimp [hit]
      split_ifs <;> omega
    simpa [Finset.sum_add_distrib] using hh
  have hpair : (∑ t ∈ s.B₂, ∑ x ∈ s.portals t, hit x) ≤
      2 * (s.B₂.filter fun t => ∃ x ∈ s.portals t, (mask G D x).Nonempty).card := by
    calc
      _ ≤ ∑ t ∈ s.B₂, if ∃ x ∈ s.portals t, (mask G D x).Nonempty then 2 else 0 := by
        apply Finset.sum_le_sum
        intro t ht
        by_cases hh : ∃ x ∈ s.portals t, (mask G D x).Nonempty
        · rw [if_pos hh]
          obtain ⟨w, v, R, hR⟩ := shortfall_shortest s t (Finset.mem_filter.mp ht).2
          have hp : s.portals t = {w, v} := by simp [Setup.portals, hR.1.1, hR.1.2]
          have hc : (s.portals t).card ≤ 2 := by rw [hp]; exact Finset.card_le_two
          calc
            _ ≤ ∑ _x ∈ s.portals t, 1 := Finset.sum_le_sum (fun x _ => by dsimp [hit]; split_ifs <;> omega)
            _ ≤ 2 := by simpa using hc
        · rw [if_neg hh]
          apply Nat.le_zero.mpr
          apply Finset.sum_eq_zero
          intro x hx
          exact if_neg (fun hm => hh ⟨x, hx, hm⟩)
      _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]
  have hpart := shortfall_portal_sum_partition s hit
  rw [hsat] at hpart
  have hbd := shortfall_residual_boundary s D hD
  have hsum : (∑ x ∈ s.Sall, hit x) = (boundary G D).card := by
    rw [hbd.1]
    simp [hit]
  rw [hsum] at hpart
  have hpair' : ((∑ t ∈ s.B₂, ∑ x ∈ s.portals t, hit x) : ℤ) ≤
      2 * ((s.B₂.filter fun t => ∃ x ∈ s.portals t, (mask G D x).Nonempty).card : ℤ) := by
    exact_mod_cast hpair
  have hpart' : ((boundary G D).card : ℤ) =
      ((∑ t ∈ s.B₁, ∑ x ∈ s.portals t, hit x) : ℤ) +
      ((∑ t ∈ s.B₂, ∑ x ∈ s.portals t, hit x) : ℤ) := by exact_mod_cast (by simpa only [zero_add] using hpart)
  have hbd' : (3 : ℤ) ≤ (boundary G D).card := by exact_mod_cast hbd.2
  simp only [Nat.cast_sum] at hpart' hsingle hpair'
  omega

/-- All B₁ deficits are nonnegative. -/
theorem sfsat_low_nonneg (s : Setup G) : 0 ≤ ∑ t ∈ s.B₁, s.lowDeficit t := by
  apply Finset.sum_nonneg
  intro t ht
  have hw := (shortfall_low_singleton_weight s t ht).2
  unfold Setup.lowDeficit
  omega

/-- The no-S contradiction with the graph counts already assembled.
The two interval hypotheses express the table's non-S net and hit columns. -/
theorem sfsat_no_S_of_net_bounds (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (u : V) (hu : u ∈ s.saturated)
    (D : Finset V) (hD : s.ResidualComponent D)
    (hnet : ∀ t ∈ s.B₂, s.net t ≤ 1)
    (hhit : ∀ t ∈ s.B₂, (∃ x ∈ s.portals t, (mask G D x).Nonempty) →
      s.net t ≤ 0) : False := by
  have hr := sfsat_half_row s hb u hu
  have hh := sfsat_hit_bound s D hD
  have hn := sfsat_net_balance s
  have hE := net_surplus_nonneg s hb
  have hL := sfsat_low_nonneg s
  have hsum : (∑ t ∈ s.B₂, s.net t) ≤ (s.B₂.card : ℤ) -
      ((s.B₂.filter fun t => ∃ x ∈ s.portals t, (mask G D x).Nonempty).card : ℤ) := by
    calc
      _ ≤ ∑ t ∈ s.B₂, (1 - if ∃ x ∈ s.portals t, (mask G D x).Nonempty then (1 : ℤ) else 0) := by
        apply Finset.sum_le_sum
        intro t ht
        split_ifs with hit
        · simpa using hhit t ht hit
        · simpa using hnet t ht
      _ = _ := by simp [Finset.sum_sub_distrib]
  omega

/-- The six-type table gives the exact non-S net cap. -/
theorem sfsat_nonS_net (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (t : ℕ × ℕ)
    (ht : t ∈ s.positiveIntervals) (w v : V) (he : Ends (s.interval t) w v)
    (hS : (shortfallCounts s w v).e = 0) : s.net t ≤ 1 := by
  have htypes := shortfall_positive_types s hb t ht w v he
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hw := shortfall_count_weights s hb t ht2 w v he
  have hn : s.net t = (s.wt (s.commonAt t ∩ s.equalityComponents) : ℤ) -
      (3 - (s.wt (s.intervalSupport t) : ℤ)) := rfl
  dsimp only at htypes hw
  omega

/-- The zero-S alternative is impossible, using the actual positive
interval classification and actual residual boundary. -/
theorem sfsat_no_S (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (u : V) (hu : u ∈ s.saturated)
    (hS : ∀ t ∈ s.positiveIntervals, ∀ w v, Ends (s.interval t) w v →
      (shortfallCounts s w v).e = 0) : False := by
  obtain ⟨D, hD⟩ := shortfall_residual_exists s
  apply sfsat_no_S_of_net_bounds s hb u hu D hD
  · intro t ht
    by_cases hp : 0 < s.net t
    · have htpos : t ∈ s.positiveIntervals := Finset.mem_filter.mpr ⟨ht, hp⟩
      obtain ⟨w, v, R, hR⟩ := shortfall_shortest s t (Finset.mem_filter.mp ht).2
      exact sfsat_nonS_net s hb t htpos w v hR.1 (hS t htpos w v hR.1)
    · omega
  · intro t ht hit
    by_contra hn
    have htpos : t ∈ s.positiveIntervals := Finset.mem_filter.mpr ⟨ht, by omega⟩
    obtain ⟨w, v, R, hR⟩ := shortfall_shortest s t (Finset.mem_filter.mp ht).2
    have hh := shortfall_positive_hit_is_S₁ s hb D hD t htpos w v hR.1 hit
    have hz := hS t htpos w v hR.1
    dsimp only at hh
    omega

/-- A saturated no-shortfall configuration has an actual S interval,
with named portals and a common equality nonclique count of one. -/
theorem sfsat_exists_S (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (u : V) (hu : u ∈ s.saturated) :
    ∃ t ∈ s.positiveIntervals, ∃ w v, Ends (s.interval t) w v ∧
      (shortfallCounts s w v).e = 1 := by
  by_contra hn
  apply sfsat_no_S s hb u hu
  intro t ht w v he
  have htypes := shortfall_positive_types s hb t ht w v he
  have hne : (shortfallCounts s w v).e ≠ 1 := fun hh => hn ⟨t, ht, w, v, he, hh⟩
  dsimp only at htypes
  omega

/-- Every Type-2 interval has net at most two; a residual hit reduces
the upper bound to one. -/
theorem sfsat_interval_net_cap (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (D : Finset V)
    (hD : s.ResidualComponent D) (t : ℕ × ℕ) (ht : t ∈ s.B₂) :
    s.net t ≤ 2 - if ∃ x ∈ s.portals t, (mask G D x).Nonempty then 1 else 0 := by
  by_cases hp : 0 < s.net t
  · have htpos : t ∈ s.positiveIntervals := Finset.mem_filter.mpr ⟨ht, hp⟩
    obtain ⟨w, v, R, hR⟩ := shortfall_shortest s t (Finset.mem_filter.mp ht).2
    by_cases hit : ∃ x ∈ s.portals t, (mask G D x).Nonempty
    · have hh := shortfall_positive_hit_is_S₁ s hb D hD t htpos w v hR.1 hit
      dsimp only at hh
      simp only [if_pos hit]
      omega
    · have htypes := shortfall_positive_types s hb t htpos w v hR.1
      have hw := shortfall_count_weights s hb t (Finset.mem_filter.mp ht).2 w v hR.1
      have hn : s.net t = (s.wt (s.commonAt t ∩ s.equalityComponents) : ℤ) -
        (3 - (s.wt (s.intervalSupport t) : ℤ)) := rfl
      dsimp only at htypes hw
      simp only [if_neg hit]
      omega
  · split_ifs <;> omega

/-- Exact Type-2 row costs force the entire remaining configuration:
two hitting intervals, one saturated root, no B₁ cost, and zero surplus. -/
theorem sfsat_two_interval_reduction (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (u : V) (hu : u ∈ s.saturated)
    (D : Finset V) (hD : s.ResidualComponent D) :
    s.B₂.card = 2 ∧ s.saturated.card = 1 ∧
    (s.B₁.filter fun t => s.wt (s.intervalSupport t) = 3).card = 0 ∧
    (∑ t ∈ s.B₁, s.lowDeficit t) = 0 ∧
    ((∑ H ∈ s.Hs \ s.equalityComponents, s.phi H) +
      ∑ H ∈ s.equalityComponents, (weight G H : ℤ) * s.sigma H) = 0 ∧
    (∑ t ∈ s.B₂, s.net t) = 2 ∧
    (∀ t ∈ s.B₂, ∃ x ∈ s.portals t, (mask G D x).Nonempty) := by
  have hr := sfsat_half_row s hb u hu
  have hh := sfsat_hit_bound s D hD
  have hn := sfsat_net_balance s
  have hE := net_surplus_nonneg s hb
  have hL := sfsat_low_nonneg s
  have ha := Finset.card_pos.mpr ⟨u, hu⟩
  have hk := shortfall_saturated_at_most_two_intervals s hb u hu
  have hsub : (s.B₂.filter fun t => ∃ x ∈ s.portals t,
      (mask G D x).Nonempty) ⊆ s.B₂ := Finset.filter_subset _ _
  have hcard := Finset.card_le_card hsub
  have hsum : (∑ t ∈ s.B₂, s.net t) ≤ 2 * (s.B₂.card : ℤ) -
      ((s.B₂.filter fun t => ∃ x ∈ s.portals t, (mask G D x).Nonempty).card : ℤ) := by
    calc
      _ ≤ ∑ t ∈ s.B₂, (2 - if ∃ x ∈ s.portals t, (mask G D x).Nonempty then (1 : ℤ) else 0) :=
        Finset.sum_le_sum (fun t ht => sfsat_interval_net_cap s hb D hD t ht)
      _ = _ := by simp [Finset.sum_sub_distrib, mul_comm]
  have hk2 : s.B₂.card = 2 := by omega
  have ha1 : s.saturated.card = 1 := by omega
  have hbf : (s.B₁.filter fun t => s.wt (s.intervalSupport t) = 3).card = 0 := by omega
  have hl0 : (∑ t ∈ s.B₁, s.lowDeficit t) = 0 := by omega
  have hh2 : (s.B₂.filter fun t => ∃ x ∈ s.portals t, (mask G D x).Nonempty).card = 2 := by omega
  refine ⟨hk2, ha1, hbf, hl0, by omega, by omega, ?_⟩
  have heq : (s.B₂.filter fun t => ∃ x ∈ s.portals t, (mask G D x).Nonempty) = s.B₂ :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  intro t ht
  have hm : t ∈ s.B₂.filter (fun t => ∃ x ∈ s.portals t, (mask G D x).Nonempty) := by
    rw [heq]
    exact ht
  exact (Finset.mem_filter.mp hm).2

/-- Both remaining intervals are positive S₁ intervals. -/
theorem sfsat_all_S₁ (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (u : V) (hu : u ∈ s.saturated)
    (D : Finset V) (hD : s.ResidualComponent D) (t : ℕ × ℕ) (ht : t ∈ s.B₂) :
    s.net t = 1 ∧ s.deficit t = 1 ∧
    ∀ w v, Ends (s.interval t) w v → (shortfallCounts s w v).e = 1 := by
  obtain ⟨hk, _, _, _, _, hsum, hit⟩ := sfsat_two_interval_reduction s hb u hu D hD
  have hle : ∀ q ∈ s.B₂, s.net q ≤ 1 := by
    intro q hq
    have hh := sfsat_interval_net_cap s hb D hD q hq
    simpa [hit q hq] using hh
  have heq : (∑ q ∈ s.B₂, s.net q) = ∑ _q ∈ s.B₂, (1 : ℤ) := by simp [hsum, hk]
  have hn := (Finset.sum_eq_sum_iff_of_le hle).mp heq t ht
  have hpos : t ∈ s.positiveIntervals := Finset.mem_filter.mpr ⟨ht, by omega⟩
  obtain ⟨w, v, R, hR⟩ := shortfall_shortest s t (Finset.mem_filter.mp ht).2
  have htype := shortfall_positive_hit_is_S₁ s hb D hD t hpos w v hR.1 (hit t ht)
  dsimp only at htype
  refine ⟨hn, htype.2.2.2.2.2.2.2.1, ?_⟩
  intro a b he
  exact (shortfall_positive_hit_is_S₁ s hb D hD t hpos a b he (hit t ht)).1

/-- Zero surplus excludes a common equality component shared by the
two remaining intervals: two common incidences require four portals. -/
theorem sfsat_common_count_le_one (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (u : V) (hu : u ∈ s.saturated)
    (D : Finset V) (hD : s.ResidualComponent D) (H : Finset V)
    (hH : H ∈ s.equalityComponents) : s.commonCount H ≤ 1 := by
  have hzero := (sfsat_two_interval_reduction s hb u hu D hD).2.2.2.2.1
  have hstrict : 0 ≤ ∑ K ∈ s.Hs \ s.equalityComponents, s.phi K :=
    Finset.sum_nonneg (fun K hK => strict_component_surplus s hb K hK)
  have hterms : ∀ K ∈ s.equalityComponents, 0 ≤ (weight G K : ℤ) * s.sigma K := by
    intro K hK
    exact mul_nonneg (by positivity)
      (component_sigma_nonneg s K (Finset.mem_filter.mp hK).1)
  have hsingle := Finset.single_le_sum hterms hH
  have hHH := (Finset.mem_filter.mp hH).1
  have hw := shortfall_weight_pos s hHH
  have hs := component_sigma_nonneg s H hHH
  have hnonneg := hterms H hH
  have hprod : (weight G H : ℤ) * s.sigma H = 0 := by omega
  have hs0 : s.sigma H = 0 := (mul_eq_zero.mp hprod).resolve_left (by exact_mod_cast (Nat.ne_of_gt hw))
  have hc := common_count_bound s H hHH
  unfold Setup.sigma at hs0
  omega

/-- Each remaining S₁ interval has a unique support component, a weight-two
equality nonclique; both portal supports equal its singleton. -/
theorem sfsat_S₁_support (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (u : V) (hu : u ∈ s.saturated)
    (D : Finset V) (hD : s.ResidualComponent D) (t : ℕ × ℕ) (ht : t ∈ s.B₂) :
    ∃ H ∈ s.equalityComponents, ¬ Clique G H ∧ weight G H = 2 ∧
      s.intervalSupport t = {H} ∧ H ∈ s.commonAt t ∧
      ∀ x ∈ s.portals t, s.support x = {H} := by
  obtain ⟨hn, hd, he⟩ := sfsat_all_S₁ s hb u hu D hD t ht
  obtain ⟨w, v, R, hR⟩ := shortfall_shortest s t (Finset.mem_filter.mp ht).2
  have he1 := he w v hR.1
  have hnon : (((s.common w v).filter fun H => ¬ Clique G H) ∩ s.equalityComponents).Nonempty := by
    apply Finset.card_pos.mp
    change 0 < (shortfallCounts s w v).e
    omega
  obtain ⟨H, hH⟩ := hnon
  obtain ⟨hc, heq⟩ := Finset.mem_inter.mp hH
  obtain ⟨hcommon, hnc⟩ := Finset.mem_filter.mp hc
  obtain ⟨hw, hv⟩ := Finset.mem_inter.mp hcommon
  have hHH := (Finset.mem_filter.mp heq).1
  have hweight := shortfall_nonclique_weight s hb H hHH hnc
  have hp : s.portals t = {w, v} := by simp [Setup.portals, hR.1.1, hR.1.2]
  have hcom : H ∈ s.commonAt t := by
    apply Finset.mem_filter.mpr
    refine ⟨hHH, ?_⟩
    intro x hx
    rw [hp] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hw
    · exact Finset.mem_singleton.mp hx ▸ hv
  have hmem : H ∈ s.intervalSupport t :=
    Finset.mem_biUnion.mpr ⟨w, by simp [hp], hw⟩
  have hwt : s.wt (s.intervalSupport t) = 2 := by
    unfold Setup.deficit at hd
    omega
  have hsum := Finset.sum_erase_add (s.intervalSupport t) (weight G) hmem
  change (∑ K ∈ (s.intervalSupport t).erase H, weight G K) + weight G H =
    s.wt (s.intervalSupport t) at hsum
  have hsup : s.intervalSupport t = {H} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hmem, ?_⟩
    intro K hK
    by_contra hne
    have hKH : K ∈ s.Hs := by
      obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hK
      exact (Finset.mem_filter.mp hx).1
    have hpos := shortfall_weight_pos s hKH
    have hle := Finset.single_le_sum (f := weight G) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hne, hK⟩)
    omega
  refine ⟨H, heq, hnc, hweight, hsup, hcom, ?_⟩
  intro x hx
  apply Finset.Subset.antisymm
  · intro K hK
    rw [← hsup]
    exact Finset.mem_biUnion.mpr ⟨x, hx, hK⟩
  · exact Finset.singleton_subset_iff.mpr ((Finset.mem_filter.mp hcom).2 x hx)

/-- The two S₁ intervals must use distinct components. -/
theorem sfsat_distinct_common_components (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (u : V) (hu : u ∈ s.saturated)
    (D : Finset V) (hD : s.ResidualComponent D)
    (t q : ℕ × ℕ) (ht : t ∈ s.B₂) (hq : q ∈ s.B₂) (hne : t ≠ q)
    (H : Finset V) (hH : H ∈ s.equalityComponents)
    (htH : H ∈ s.commonAt t) (hqH : H ∈ s.commonAt q) : False := by
  have hlo : 2 ≤ s.commonCount H := by
    have hsub : {t, q} ⊆ s.B₂.filter (fun r => H ∈ s.commonAt r) := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact Finset.mem_filter.mpr ⟨ht, htH⟩
      · exact Finset.mem_singleton.mp hr ▸ Finset.mem_filter.mpr ⟨hq, hqH⟩
    have hh := Finset.card_le_card hsub
    simpa [Setup.commonCount, hne] using hh
  have hhi := sfsat_common_count_le_one s hb u hu D hD H hH
  omega

theorem sfsat_pair_backbone_budget (s : Setup G) (B : Finset V) (w u : V)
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
    exact shortfall_pair_edge_count s.P H (E H) B w u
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
  have hh := shortfall_indexed_attachment s.P B A E hA hB hd
    (fun H _ => (hs H).1) (fun H _ => (hs H).2.1.1) hcount
  have hle := (card_le_largestInducedTreeSize hh.1).trans s.bad.2.2.1
  rw [hh.2] at hle
  exact (Nat.add_le_add_left (Finset.sum_le_sum hweight) B.card).trans hle

/-- Two portals hitting a connected residual component admit an induced
tree backbone whose other vertices miss P. This also handles adjacent roots. -/
theorem sfsat_residual_backbone (s : Setup G) (D : Finset V)
    (hD : s.ResidualComponent D) (x y : V)
    (hx : (mask G D x).Nonempty) (hy : (mask G D y).Nonempty) :
    ∃ B, TreeOn G B ∧ x ∈ B ∧ y ∈ B ∧ Anticomplete G (B \ {x, y}) s.P := by
  obtain ⟨d, hd⟩ := hx
  obtain ⟨e, he⟩ := hy
  obtain ⟨hdD, hxd⟩ := Finset.mem_filter.mp hd
  obtain ⟨heD, hye⟩ := Finset.mem_filter.mp he
  have hc := (Finset.mem_filter.mp hD.1).2.2.1
  have hcx : ConnectedOn G (insert x D) := by
    have hh := connected_induce_union (singleton_tree (G := G) x).connected.preconnected
      hc.preconnected (by simp : x ∈ ({x} : Finset V)) hdD hxd
    have heq : (({x} : Finset V) : Set V) ∪ (D : Set V) = ((insert x D : Finset V) : Set V) := by
      ext z
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_union]
    rw [heq] at hh
    exact hh
  have hcy : ConnectedOn G (insert y (insert x D)) := by
    have hh := connected_induce_union (singleton_tree (G := G) y).connected.preconnected
      hcx.preconnected (by simp : y ∈ ({y} : Finset V)) (Finset.mem_insert_of_mem heD) hye
    have heq : (({y} : Finset V) : Set V) ∪ ((insert x D : Finset V) : Set V) =
        ((insert y (insert x D) : Finset V) : Set V) := by
      ext z
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_union]
    rw [heq] at hh
    exact hh
  obtain ⟨B, hsub, hxB, hyB, hB⟩ := shortfall_tree_in_connected _ hcy x y (by simp) (by simp)
  have hBD : B \ {x, y} ⊆ D := by
    intro z hz
    have hzB := hsub (Finset.mem_sdiff.mp hz).1
    have hn := (Finset.mem_sdiff.mp hz).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzB hn
    tauto
  refine ⟨B, hB, hxB, hyB, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro z hz hp
    exact (shortfall_residual_free s D hD z (hBD hz)).1 (Finset.mem_union_left _ hp)
  · intro z hz a ha hza
    have hm : a ∈ mask G s.P z := Finset.mem_filter.mpr ⟨ha, hza⟩
    rw [(shortfall_residual_free s D hD z (hBD hz)).2] at hm
    exact Finset.notMem_empty _ hm

/-- Singleton support localizes the whole P-mask to that component. -/
theorem sfsat_mask_subset (s : Setup G) (x : V) (H : Finset V)
    (hs : s.support x = {H}) : mask G s.P x ⊆ H := by
  intro a ha
  obtain ⟨haP, hxa⟩ := Finset.mem_filter.mp ha
  obtain ⟨K, hK, haK⟩ := component_cover s.P a haP
  have hm : K ∈ s.support x := Finset.mem_filter.mpr
    ⟨hK, a, Finset.mem_filter.mpr ⟨haK, hxa⟩⟩
  rw [hs] at hm
  exact Finset.mem_singleton.mp hm ▸ haK

/-- Distinct weight-two singleton supports at residual-hitting portals
produce the forbidden induced tree by attaching forests to the bridge. -/
theorem sfsat_distinct_bridge (s : Setup G) (D : Finset V)
    (hD : s.ResidualComponent D) (x y : V) (hxy : x ≠ y)
    (hxP : x ∉ s.P) (hyP : y ∉ s.P)
    (hxD : (mask G D x).Nonempty) (hyD : (mask G D y).Nonempty)
    (H K : Finset V) (hH : H ∈ s.Hs) (hK : K ∈ s.Hs) (hne : H ≠ K)
    (hx : s.support x = {H}) (hy : s.support y = {K})
    (hwH : weight G H = 2) (hwK : weight G K = 2) : False := by
  obtain ⟨B, hB, hxB, hyB, hint⟩ := sfsat_residual_backbone s D hD x y hxD hyD
  have hd := (components_anticomplete hH hK hne).1
  have hm := hd.mono (sfsat_mask_subset s x H hx) (sfsat_mask_subset s y K hy)
  have hbudget := (sfsat_pair_backbone_budget s B x y hB hxB hyB hxP hyP hint hm).2
  have hcard : 2 ≤ B.card := by
    have hh := Finset.card_le_card (show ({x, y} : Finset V) ⊆ B from by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hxB, hyB⟩)
    simpa [hxy] using hh
  have hwt : s.wt (s.support x ∪ s.support y) = 4 := by
    simp [hx, hy, Setup.wt, hne, hwH, hwK]
  omega

-- sec2_structure.tex, proof of thm:s-shortfall, the case a >= 1.
theorem shortfall_saturated_case (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (u : V) (hu : u ∈ s.saturated) : False := by
  obtain ⟨D, hD⟩ := shortfall_residual_exists s
  have hred := sfsat_two_interval_reduction s hb u hu D hD
  obtain ⟨t, q, htq, hB⟩ := Finset.card_eq_two.mp hred.1
  have ht : t ∈ s.B₂ := by rw [hB]; simp
  have hq : q ∈ s.B₂ := by rw [hB]; simp
  obtain ⟨H, hH, _, hwH, _, htH, hsH⟩ := sfsat_S₁_support s hb u hu D hD t ht
  obtain ⟨K, hK, _, hwK, _, hqK, hsK⟩ := sfsat_S₁_support s hb u hu D hD q hq
  have hne : H ≠ K := by
    intro he
    subst K
    exact sfsat_distinct_common_components s hb u hu D hD t q ht hq htq H hH htH hqK
  obtain ⟨x, hx, hxD⟩ := hred.2.2.2.2.2.2 t ht
  obtain ⟨y, hy, hyD⟩ := hred.2.2.2.2.2.2 q hq
  have htI := (Finset.mem_filter.mp ht).2.1
  have hqI := (Finset.mem_filter.mp hq).2.1
  have hxy : x ≠ y := by
    intro he
    exact Finset.disjoint_left.mp (shortfall_portals_disjoint s t htI q hqI htq) hx (he ▸ hy)
  exact sfsat_distinct_bridge s D hD x y hxy
    (shortfall_portal_outside s htI hx) (shortfall_portal_outside s hqI hy) hxD hyD H K
    (Finset.mem_filter.mp hH).1 (Finset.mem_filter.mp hK).1 hne
    (hsH x hx) (hsK y hy) hwH hwK

end K3

-- Public theorem axiom audit.
#print axioms K3.sfsat_singleton_cost
#print axioms K3.sfsat_half_row
#print axioms K3.sfsat_net_balance
#print axioms K3.sfsat_saturated_no_hit
#print axioms K3.sfsat_hit_bound
#print axioms K3.sfsat_low_nonneg
#print axioms K3.sfsat_no_S_of_net_bounds
#print axioms K3.sfsat_nonS_net
#print axioms K3.sfsat_no_S
#print axioms K3.sfsat_exists_S
#print axioms K3.sfsat_interval_net_cap
#print axioms K3.sfsat_two_interval_reduction
#print axioms K3.sfsat_all_S₁
#print axioms K3.sfsat_common_count_le_one
#print axioms K3.sfsat_S₁_support
#print axioms K3.sfsat_distinct_common_components
#print axioms K3.sfsat_pair_backbone_budget
#print axioms K3.sfsat_residual_backbone
#print axioms K3.sfsat_mask_subset
#print axioms K3.sfsat_distinct_bridge
#print axioms K3.shortfall_saturated_case
