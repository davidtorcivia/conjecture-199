/- k3hand/sec2_structure.tex:1–638. No copied Lean proofs. -/
import K3.Budget
import K3.ShortfallCases
namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
theorem shortfall_run_unique {q : List V} {A : Finset V}
    {i j k l p : ℕ} (hij : Setup.IsRun q A i j) (hkl : Setup.IsRun q A k l)
    (hip : i ≤ p) (hpj : p < j) (hkp : k ≤ p) (hpl : p < l) : i = k ∧ j = l := by
  have hjq := hij.2.1
  have hlq := hkl.2.1
  have hik : i = k := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hm := hij.2.2.1 (k - 1) (by omega) (by omega) (by omega)
      exact hkl.2.2.2.1 (k - 1) (by omega) (by omega) hm
    · have hm := hkl.2.2.1 (i - 1) (by omega) (by omega) (by omega)
      exact hij.2.2.2.1 (i - 1) (by omega) (by omega) hm
  refine ⟨hik, ?_⟩
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact hij.2.2.2.2 (by omega) (hkl.2.2.1 j (by omega) (by omega) h)
  · exact hkl.2.2.2.2 (by omega) (hij.2.2.1 l (by omega) (by omega) h)

theorem shortfall_interval_index (s : Setup G) (t : ℕ × ℕ)
    (x : V) (hx : x ∈ (s.interval t).toFinset) :
    ∃ i, ∃ hi : i < s.Q₀.length, t.1 ≤ i ∧ i < t.2 ∧ s.Q₀[i] = x := by
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
  have hb : j < min (t.2 - t.1) (s.Q₀.length - t.1) := by
    simpa [Setup.interval] using hj
  refine ⟨t.1 + j, by omega, by omega, by omega, ?_⟩
  simpa [Setup.interval] using he

theorem shortfall_portal_mem (s : Setup G) (t : ℕ × ℕ)
    {x : V} (hx : x ∈ s.portals t) : x ∈ (s.interval t).toFinset := by
  simp only [Setup.portals, List.mem_toFinset, List.mem_append, Option.mem_toList] at hx
  rcases hx with hx | hx
  · exact List.mem_toFinset.mpr (List.mem_of_mem_head? hx)
  · exact List.mem_toFinset.mpr (List.mem_of_mem_getLast? hx)

theorem shortfall_saturated_outside (s : Setup G) (u : V)
    (hu : u ∈ s.saturated) (t : ℕ × ℕ) (ht : s.type2 t) :
    u ∉ s.P ∪ (s.interval t).toFinset := by
  obtain ⟨_, ⟨v, hv, huv⟩, _⟩ := Finset.mem_filter.mp hu
  obtain ⟨i, hi, hvi, hiv, hei⟩ := shortfall_interval_index s v u
    (shortfall_portal_mem s v huv)
  have hr := (Finset.mem_filter.mp hv.1).2
  have huP : u ∉ s.P := by
    have hh := hr.2.2.1 i hi hvi hiv
    rw [hei] at hh
    exact (Finset.mem_sdiff.mp hh).2
  simp only [Finset.mem_union, not_or]
  refine ⟨huP, ?_⟩
  intro hut
  obtain ⟨j, hj, htj, hjt, hej⟩ := shortfall_interval_index s t u hut
  have heij : i = j := (List.Nodup.getElem_inj_iff s.cover.path_valid.2.1).mp
    (hei.trans hej.symm)
  subst j
  have he := shortfall_run_unique hr (Finset.mem_filter.mp ht.1).2 hvi hiv htj hjt
  have hvt : v = t := Prod.ext he.1 he.2
  rw [hvt] at hv
  have hlen := ht.2
  have hvlen := hv.2
  omega

theorem shortfall_shortest (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t) :
    ∃ w u R, s.ShortestPortalPath t w u R := by
  have hn : s.interval t ≠ [] := by
    intro he
    have hh := ht.2
    rw [he] at hh
    simp at hh
  let w := (s.interval t).head hn
  let u := (s.interval t).getLast hn
  have he : Ends (s.interval t) w u :=
    ⟨List.head?_eq_some_head hn, List.getLast?_eq_some_getLast hn⟩
  have hp : PathList G (s.interval t) := ⟨hn, s.cover.path_valid.2.1.drop.take,
    (s.cover.path_valid.2.2.drop _).take _⟩
  let good := fun n => ∃ R : List V, PathList G R ∧ Ends R w u ∧
    R.toFinset ⊆ (s.interval t).toFinset ∧ R.length = n
  have hex : ∃ n, good n := ⟨_, s.interval t, hp, he, Finset.Subset.refl _, rfl⟩
  obtain ⟨R, hR, heR, hsub, hlen⟩ := Nat.find_spec hex
  refine ⟨w, u, R, he, hR, heR, hsub, ?_⟩
  intro R' hR' heR' hsub'
  rw [hlen]
  exact Nat.find_min' hex ⟨R', hR', heR', hsub', rfl⟩

theorem shortfall_interval_length (s : Setup G) (t : ℕ × ℕ)
    (ht : t ∈ s.intervals) : (s.interval t).length = t.2 - t.1 ∧ 0 < (s.interval t).length := by
  have hr := (Finset.mem_filter.mp ht).2
  have hlt := hr.1
  have hle := hr.2.1
  simp only [Setup.interval, List.length_take, List.length_drop]
  omega

theorem shortfall_interval_disjoint (s : Setup G) {t v : ℕ × ℕ}
    (ht : t ∈ s.intervals) (hv : v ∈ s.intervals) (hne : t ≠ v) :
    Disjoint (s.interval t).toFinset (s.interval v).toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi, hti, hit, hei⟩ := shortfall_interval_index s t x hx
  obtain ⟨j, hj, hvj, hjv, hej⟩ := shortfall_interval_index s v x hy
  have hij : i = j := (List.Nodup.getElem_inj_iff s.cover.path_valid.2.1).mp
    (hei.trans hej.symm)
  subst j
  have he := shortfall_run_unique (Finset.mem_filter.mp ht).2
    (Finset.mem_filter.mp hv).2 hti hit hvj hjv
  exact hne (Prod.ext he.1 he.2)

theorem shortfall_portals_disjoint (s : Setup G) :
    ∀ t ∈ s.intervals, ∀ v ∈ s.intervals, t ≠ v → Disjoint (s.portals t) (s.portals v) := by
  intro t ht v hv hne
  exact (shortfall_interval_disjoint s ht hv hne).mono
    (fun _ hx => shortfall_portal_mem s t hx) (fun _ hx => shortfall_portal_mem s v hx)

theorem shortfall_portal_outside (s : Setup G) {t : ℕ × ℕ}
    (ht : t ∈ s.intervals) {x : V} (hx : x ∈ s.portals t) : x ∉ s.P := by
  obtain ⟨i, hi, hti, hit, hei⟩ := shortfall_interval_index s t x (shortfall_portal_mem s t hx)
  have hh := (Finset.mem_filter.mp ht).2.2.2.1 i hi hti hit
  rw [hei] at hh
  exact (Finset.mem_sdiff.mp hh).2

theorem shortfall_singleton (s : Setup G) (t : ℕ × ℕ) (ht : s.type1 t) :
    ∃ x, s.interval t = [x] ∧ s.portals t = {x} ∧ s.intervalSupport t = s.support x := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp ht.2
  refine ⟨x, hx, ?_, ?_⟩
  · simp [Setup.portals, hx]
  · simp [Setup.intervalSupport, Setup.portals, hx]

/-- Local incidence accounting: a common Type-2 component is counted twice
at portals, but only once at the interval. -/
theorem interval_incidence_count (s : Setup G) (t : ℕ × ℕ)
    (ht : t ∈ s.intervals) (H : Finset V) :
    ((s.portals t).filter (fun x => H ∈ s.support x)).card =
      (if H ∈ s.intervalSupport t then 1 else 0) +
      (if s.type2 t ∧ H ∈ s.commonAt t then 1 else 0) := by
  classical
  by_cases hlen : (s.interval t).length = 1
  · obtain ⟨x, hx, hp, hs⟩ := shortfall_singleton s t ⟨ht, hlen⟩
    have hn : ¬ s.type2 t := by intro h; have := h.2; omega
    by_cases hh : H ∈ s.support x <;> simp [hp, hs, hn, Finset.filter_singleton, hh]
  · have ht2 : s.type2 t := ⟨ht, by have := (shortfall_interval_length s t ht).2; omega⟩
    obtain ⟨w, u, R, hR⟩ := shortfall_shortest s t ht2
    have hp : s.portals t = {w, u} := by simp [Setup.portals, hR.1.1, hR.1.2]
    have hne : w ≠ u := by
      have hlen := ht2.2
      have h0 : 0 < (s.interval t).length := by omega
      have hl : (s.interval t).length - 1 < (s.interval t).length := by omega
      have hw : (s.interval t)[0] = w := by
        simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] using hR.1.1
      have hu : (s.interval t)[(s.interval t).length - 1] = u := by
        simpa [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl] using hR.1.2
      intro he
      have hh := (List.Nodup.getElem_inj_iff s.cover.path_valid.2.1.drop.take).mp
        (hw.trans (he.trans hu.symm))
      omega
    have hc : H ∈ s.commonAt t ↔ H ∈ s.support w ∧ H ∈ s.support u := by
      simp only [Setup.commonAt, Finset.mem_filter, hp, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      constructor
      · tauto
      · intro hh
        exact ⟨(Finset.mem_filter.mp hh.1).1, hh⟩
    have hs : s.intervalSupport t = s.support w ∪ s.support u := by
      simp [Setup.intervalSupport, hp]
    rw [hp, hs]
    by_cases hw : H ∈ s.support w <;> by_cases hu : H ∈ s.support u <;>
      simp [Finset.filter_insert, Finset.filter_singleton, hw, hu, hne, ht2, hc]

/-- Portal incidences decompose over the disjoint intervals. -/
theorem portal_incidence_sum (s : Setup G) (H : Finset V) (hH : H ∈ s.Hs) :
    s.portalIncidence H = ∑ t ∈ s.intervals,
      ((s.portals t).filter (fun x => H ∈ s.support x)).card := by
  classical
  have he : boundary G H ∩ s.Sall = s.intervals.biUnion
      (fun t => (s.portals t).filter (fun x => H ∈ s.support x)) := by
    ext x
    simp only [Finset.mem_inter, Setup.Sall, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨hb, t, ht, hx⟩
      refine ⟨t, ht, hx, Finset.mem_filter.mpr ⟨hH, ?_⟩⟩
      obtain ⟨_, _, y, hy, hadj⟩ := Finset.mem_filter.mp hb
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, hadj⟩⟩
    · rintro ⟨t, ht, hx, hs⟩
      obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hs).2
      obtain ⟨hyH, hadj⟩ := Finset.mem_filter.mp hy
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, y, hyH, hadj⟩, t, ht, hx⟩
      intro hxH
      exact shortfall_portal_outside s ht hx ((Finset.mem_filter.mp hH).2.1 hxH)
  unfold Setup.portalIncidence
  rw [he, Finset.card_biUnion]
  intro t ht v hv hne
  exact (shortfall_portals_disjoint s t ht v hv hne).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- The signed incidence definition is exactly the number of supporting intervals. -/
theorem incidence_eq_interval_count (s : Setup G) (H : Finset V) (hH : H ∈ s.Hs) :
    s.incidence H = ((s.intervals.filter (fun t => H ∈ s.intervalSupport t)).card : ℤ) := by
  classical
  have hp := portal_incidence_sum s H hH
  have hl := Finset.sum_congr rfl (fun t ht => interval_incidence_count s t ht H)
  rw [hl] at hp
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole] at hp
  have he : s.intervals.filter (fun t => s.type2 t ∧ H ∈ s.commonAt t) =
      s.B₂.filter (fun t => H ∈ s.commonAt t) := by
    ext t
    simp [Setup.B₂, and_assoc]
  rw [he] at hp
  unfold Setup.incidence Setup.commonCount
  norm_cast at hp
  omega

theorem shortfall_saturated_union (s : Setup G) :
    s.saturated = (s.intervals.filter
      (fun t => s.type1 t ∧ s.wt (s.intervalSupport t) = 4)).biUnion s.portals := by
  classical
  let A := s.intervals.filter (fun t => s.type1 t ∧ s.wt (s.intervalSupport t) = 4)
  have he : s.saturated = A.biUnion s.portals := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, ⟨t, ht, hxt⟩, hw⟩ := Finset.mem_filter.mp hx
      obtain ⟨y, _, hp, hs⟩ := shortfall_singleton s t ht
      have hxy : x = y := by simpa [hp] using hxt
      refine Finset.mem_biUnion.mpr ⟨t, ?_, hxt⟩
      exact Finset.mem_filter.mpr ⟨ht.1, ht, by simpa [hs, ← hxy] using hw⟩
    · intro hx
      obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨htI, ht, hw⟩ := Finset.mem_filter.mp ht
      obtain ⟨y, _, hp, hs⟩ := shortfall_singleton s t ht
      have hxy : x = y := by simpa [hp] using hxt
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, htI, hxt⟩,
        ⟨t, ht, hxt⟩, by simpa [hs, ← hxy] using hw⟩
  exact he

/-- Saturated singleton intervals and saturated vertices have the same count. -/
theorem saturated_interval_count (s : Setup G) :
    (s.intervals.filter (fun t => s.type1 t ∧ s.wt (s.intervalSupport t) = 4)).card =
      s.saturated.card := by
  classical
  let A := s.intervals.filter (fun t => s.type1 t ∧ s.wt (s.intervalSupport t) = 4)
  have he : s.saturated = A.biUnion s.portals := shortfall_saturated_union s
  rw [he, Finset.card_biUnion]
  · change A.card = ∑ t ∈ A, (s.portals t).card
    calc
      A.card = ∑ _t ∈ A, 1 := by simp
      _ = ∑ t ∈ A, (s.portals t).card := by
        apply Finset.sum_congr rfl
        intro t ht
        obtain ⟨x, _, hp, _⟩ := shortfall_singleton s t (Finset.mem_filter.mp ht).2.1
        simp [hp]
  · intro t ht v hv hne
    exact shortfall_portals_disjoint s t (Finset.mem_filter.mp ht).1
      v (Finset.mem_filter.mp hv).1 hne

/-- Total interval weight in terms of the low deficits. -/
theorem interval_weight_sum (s : Setup G) :
    (∑ t ∈ s.intervals, (s.wt (s.intervalSupport t) : ℤ)) + s.Dlow =
      3 * s.intervals.card + s.saturated.card := by
  classical
  have point : ∀ t ∈ s.intervals,
      (s.wt (s.intervalSupport t) : ℤ) +
        (if s.type1 t ∧ s.wt (s.intervalSupport t) ≠ 4 then s.lowDeficit t else 0) +
        (if s.type2 t then s.deficit t else 0) =
      3 + (if s.type1 t ∧ s.wt (s.intervalSupport t) = 4 then 1 else 0) := by
    intro t ht
    have hpos := (shortfall_interval_length s t ht).2
    by_cases hl : (s.interval t).length = 1
    · have ht1 : s.type1 t := ⟨ht, hl⟩
      have ht2 : ¬ s.type2 t := by intro h; have := h.2; omega
      by_cases hw : s.wt (s.intervalSupport t) = 4 <;>
        simp [ht1, ht2, hw, Setup.lowDeficit]
    · have ht1 : ¬ s.type1 t := fun h => hl h.2
      have ht2 : s.type2 t := ⟨ht, by omega⟩
      simp [ht1, ht2, Setup.deficit]
  have hh := Finset.sum_congr rfl point
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_boole] at hh
  have hlow : (∑ t ∈ s.intervals,
      if s.type1 t ∧ s.wt (s.intervalSupport t) ≠ 4 then s.lowDeficit t else 0) +
      (∑ t ∈ s.intervals, if s.type2 t then s.deficit t else 0) = s.Dlow := by
    simp only [Setup.Dlow, Setup.B₁, Setup.B₂, Finset.sum_filter]
  rw [add_assoc, hlow, saturated_interval_count] at hh
  simpa [mul_comm] using hh

/-- Weighted double counting of supporting intervals. -/
theorem weighted_incidence_sum (s : Setup G) :
    (∑ H ∈ s.Hs, (weight G H : ℤ) * s.incidence H) =
      ∑ t ∈ s.intervals, (s.wt (s.intervalSupport t) : ℤ) := by
  classical
  have point : ∀ H ∈ s.Hs, (weight G H : ℤ) * s.incidence H =
      ∑ t ∈ s.intervals, if H ∈ s.intervalSupport t then (weight G H : ℤ) else 0 := by
    intro H hH
    rw [incidence_eq_interval_count s H hH, ← Finset.sum_filter]
    simp [mul_comm]
  rw [Finset.sum_congr rfl point, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.sum_filter]
  simp only [Setup.wt, Nat.cast_sum]
  apply Finset.sum_congr
  · ext H
    simp only [Finset.mem_filter]
    constructor
    · exact And.right
    · intro hH
      obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hH
      exact ⟨(Finset.mem_filter.mp hx).1, hH⟩
  · intro H _; rfl

-- s:genid, sec2_structure.tex:38–43.
theorem incidence_identity (s : Setup G) :
    (∑ H ∈ s.Hs, (weight G H : ℤ) * s.incidence H) =
      3 * s.intervals.card + s.saturated.card - s.Dlow ∧
    3 + (∑ H ∈ s.Hs, s.phi H) + s.Dlow = s.saturated.card := by
  have hw := weighted_incidence_sum s
  have hi := interval_weight_sum s
  have hb : (s.intervals.card : ℤ) + 1 = ∑ H ∈ s.Hs, (s.b H : ℤ) := by
    exact_mod_cast (block_invariance s).2.2
  have hp : (∑ H ∈ s.Hs, s.phi H) =
      (∑ H ∈ s.Hs, (weight G H : ℤ) * s.incidence H) - 3 * ∑ H ∈ s.Hs, (s.b H : ℤ) := by
    simp only [Setup.phi, Finset.sum_sub_distrib, Finset.mul_sum]
  constructor <;> omega

/-- Equality-component credit counted by intervals or by components. -/
theorem common_credit_identity (s : Setup G) :
    (∑ t ∈ s.B₂, (s.wt (s.commonAt t ∩ s.equalityComponents) : ℤ)) =
      ∑ H ∈ s.equalityComponents, (weight G H : ℤ) * s.commonCount H := by
  classical
  simp only [Setup.wt, Nat.cast_sum, Setup.commonCount, Finset.card_eq_sum_ones,
    Nat.cast_sum, Nat.cast_one, Finset.mul_sum]
  have point (t) :
      (∑ H ∈ s.commonAt t ∩ s.equalityComponents, (weight G H : ℤ)) =
      ∑ H ∈ s.equalityComponents, if H ∈ s.commonAt t then (weight G H : ℤ) else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext H; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
    · intro H _; rfl
  simp_rw [point]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  rw [← Finset.sum_filter]
  simp

/-- Splitting the interval nets into their positive and nonpositive parts. -/
theorem net_partition_identity (s : Setup G) :
    s.Delta - s.Nplus = s.Dlow -
      ∑ t ∈ s.B₂, (s.wt (s.commonAt t ∩ s.equalityComponents) : ℤ) := by
  classical
  have hsub : s.positiveIntervals ⊆ s.B₂ := Finset.filter_subset _ _
  have split := Finset.sum_sdiff hsub (f := s.net)
  unfold Setup.Delta Setup.Nplus Setup.Dlow
  rw [Finset.sum_neg_distrib]
  have hn : (∑ t ∈ s.B₂, s.net t) =
      (∑ t ∈ s.B₂, (s.wt (s.commonAt t ∩ s.equalityComponents) : ℤ)) -
      ∑ t ∈ s.B₂, s.deficit t := by
    simp only [Setup.net, Finset.sum_sub_distrib]
  omega

-- s:netid, sec2_structure.tex:53–58.
theorem net_identity (s : Setup G) :
    3 + (∑ H ∈ s.Hs \ s.equalityComponents, s.phi H) +
      (∑ H ∈ s.equalityComponents, (weight G H : ℤ) * s.sigma H) + s.Delta =
      s.saturated.card + s.Nplus := by
  classical
  have hi := (incidence_identity s).2
  have hp := net_partition_identity s
  rw [common_credit_identity s] at hp
  have heq : ∀ H ∈ s.equalityComponents,
      s.phi H = (weight G H : ℤ) * s.sigma H -
        (weight G H : ℤ) * s.commonCount H := by
    intro H hH
    have hb := (Finset.mem_filter.mp hH).2
    simp only [Setup.phi, Setup.incidence, Setup.sigma, hb]
    ring
  have hs := Finset.sum_sdiff (Finset.filter_subset (fun H => s.b H = weight G H) s.Hs)
    (f := s.phi)
  change (∑ H ∈ s.Hs \ s.equalityComponents, s.phi H) +
    (∑ H ∈ s.equalityComponents, s.phi H) = ∑ H ∈ s.Hs, s.phi H at hs
  have he := Finset.sum_congr rfl heq
  rw [Finset.sum_sub_distrib] at he
  change (∑ H ∈ s.equalityComponents, s.phi H) =
    (∑ H ∈ s.equalityComponents, (weight G H : ℤ) * s.sigma H) -
    (∑ H ∈ s.equalityComponents, (weight G H : ℤ) * s.commonCount H) at he
  rw [he] at hs
  omega

/-- Connectivity three gives three distinct portal neighbours per endpoint component. -/
theorem portal_incidence_lower (s : Setup G) (H : Finset V) (hH : H ∈ s.Hs) :
    3 ≤ s.portalIncidence H := by
  classical
  have hcomp := (Finset.mem_filter.mp hH).2
  have hsub : boundary G H ⊆ s.Sall := by
    intro x hx
    obtain ⟨_, hxn, y, hy, he⟩ := Finset.mem_filter.mp hx
    have hxP : x ∉ s.P := by
      intro hxP
      exact hxn (hcomp.2.2 y hy x hxP he.symm)
    have hb : x ∈ boundary G s.P := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hxP, y, hcomp.1 hy, he⟩
    exact (Finset.mem_union.mp ((endpoint_confinement s).2.2.2.1 hb)).resolve_left hxP
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ s.residual
  have hcvalid := s.cover.cycles_valid c hc
  have hcn : c ≠ [] := hcvalid.2.1.1
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hcn
  have hanti := (endpoint_confinement s).2.2.2.2 c hc
  have hzP : z ∉ s.P := fun hp => Finset.disjoint_left.mp hanti.1 hp (List.mem_toFinset.mpr hz)
  have hzH : z ∉ H := fun hh => hzP (hcomp.1 hh)
  have hzB : z ∉ boundary G H := by
    intro hzB
    obtain ⟨_, _, y, hy, he⟩ := Finset.mem_filter.mp hzB
    exact hanti.2 y (hcomp.1 hy) z (List.mem_toFinset.mpr hz) he.symm
  obtain ⟨x, hx⟩ := component_nonempty hH
  have hxB : x ∉ boundary G H := fun h => (Finset.mem_filter.mp h).2.1 hx
  have hcut : ¬ (G.induce ((boundary G H : Set V)ᶜ)).Connected := by
    intro hconn
    let x' : {x : V // x ∉ boundary G H} := ⟨x, hxB⟩
    let z' : {x : V // x ∉ boundary G H} := ⟨z, hzB⟩
    have hr := hconn.preconnected x' z'
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have closed : ∀ y : {x : V // x ∉ boundary G H},
        Relation.ReflTransGen (G.induce ((boundary G H : Set V)ᶜ)).Adj x' y → y.val ∈ H := by
      intro y hr
      induction hr with
      | refl => exact hx
      | @tail a b hr he ih =>
        by_contra hn
        exact b.property (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hn, a.val, ih, he.symm⟩)
    exact hzH (closed z' hr)
  have hk : vertexConnectivity G ≤ (boundary G H).card := by
    unfold vertexConnectivity
    split_ifs
    · exact Nat.zero_le _
    · exact csInf_le' ⟨boundary G H, rfl, Or.inl hcut⟩
  rw [s.bad.2.1] at hk
  simpa [Setup.portalIncidence, Finset.inter_eq_left.mpr hsub] using hk

/-- Two portal incidences are needed for each common Type-2 occurrence. -/
theorem common_count_bound (s : Setup G) (H : Finset V) (hH : H ∈ s.Hs) :
    2 * s.commonCount H ≤ s.portalIncidence H := by
  classical
  have hp := portal_incidence_sum s H hH
  have hsub : s.B₂.filter (fun t => H ∈ s.commonAt t) ⊆
      s.intervals.filter (fun t => H ∈ s.intervalSupport t) := by
    intro t ht
    obtain ⟨htB, hc⟩ := Finset.mem_filter.mp ht
    have ht2 := (Finset.mem_filter.mp htB).2
    obtain ⟨w, u, R, hR⟩ := shortfall_shortest s t ht2
    have hw : w ∈ s.portals t := by simp [Setup.portals, hR.1.1, hR.1.2]
    exact Finset.mem_filter.mpr ⟨ht2.1, Finset.mem_biUnion.mpr
      ⟨w, hw, (Finset.mem_filter.mp hc).2 w hw⟩⟩
  have hcard := Finset.card_le_card hsub
  have hi := incidence_eq_interval_count s H hH
  unfold Setup.incidence Setup.commonCount at *
  omega

/-- All endpoint components have weight at most three. -/
theorem shortfall_weight_le_three (s : Setup G) (H : Finset V) : weight G H ≤ 3 := by
  have ht : treeNumber G H ≤ 5 := treeNumber_le_of_bound
    (fun T _ hT => (card_le_largestInducedTreeSize hT).trans s.bad.2.2.1)
  unfold weight
  omega

/-- Under no shortfall, every non-equality component has nonnegative surplus. -/
theorem strict_component_surplus (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (H : Finset V)
    (hH : H ∈ s.Hs \ s.equalityComponents) : 0 ≤ s.phi H := by
  obtain ⟨hH, hne⟩ := Finset.mem_sdiff.mp hH
  have hlt : s.b H < weight G H := by
    have hle := hb H hH
    have hn : s.b H ≠ weight G H := by
      intro he
      exact hne (Finset.mem_filter.mpr ⟨hH, he⟩)
    omega
  have hpos := component_block_pos s hH
  have hw := shortfall_weight_le_three s H
  have hn := portal_incidence_lower s H hH
  have hr := common_count_bound s H hH
  exact ShortfallCases.strict_surplus (s.b H) (weight G H) (s.portalIncidence H)
    (s.commonCount H) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Equality surplus is nonnegative even without the no-shortfall hypothesis. -/
theorem component_sigma_nonneg (s : Setup G) (H : Finset V) (hH : H ∈ s.Hs) :
    0 ≤ s.sigma H := by
  have hh := portal_incidence_lower s H hH
  unfold Setup.sigma
  omega

/-- Partition the interval sum into saturated roots, other singletons, and Type-2 intervals. -/
theorem interval_sum_partition (s : Setup G) (f : Finset (Finset V) → ℤ) :
    (∑ t ∈ s.intervals, f (s.intervalSupport t)) =
      (∑ x ∈ s.saturated, f (s.support x)) +
      (∑ t ∈ s.B₁, f (s.intervalSupport t)) +
      ∑ t ∈ s.B₂, f (s.intervalSupport t) := by
  classical
  have hs : (∑ x ∈ s.saturated, f (s.support x)) =
      ∑ t ∈ s.intervals, if s.type1 t ∧ s.wt (s.intervalSupport t) = 4
        then f (s.intervalSupport t) else 0 := by
    rw [shortfall_saturated_union, Finset.sum_biUnion]
    · rw [← Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨x, _, hp, hsup⟩ := shortfall_singleton s t (Finset.mem_filter.mp ht).2.1
      simp [hp, hsup]
    · intro t ht v hv hne
      exact shortfall_portals_disjoint s t (Finset.mem_filter.mp ht).1
        v (Finset.mem_filter.mp hv).1 hne
  rw [hs]
  simp only [Setup.B₁, Setup.B₂, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hp := (shortfall_interval_length s t ht).2
  by_cases hl : (s.interval t).length = 1
  · have ht1 : s.type1 t := ⟨ht, hl⟩
    have ht2 : ¬ s.type2 t := by intro h; have := h.2; omega
    by_cases hw : s.wt (s.intervalSupport t) = 4 <;> simp [ht1, ht2, hw]
  · have ht1 : ¬ s.type1 t := fun h => hl h.2
    have ht2 : s.type2 t := ⟨ht, by omega⟩
    simp [ht1, ht2]

/-- Double counting restricted to any family of endpoint components. -/
theorem restricted_incidence_sum (s : Setup G) (A : Finset (Finset V)) (hA : A ⊆ s.Hs) :
    (∑ H ∈ A, (weight G H : ℤ) * s.incidence H) =
      ∑ t ∈ s.intervals, (s.wt (A ∩ s.intervalSupport t) : ℤ) := by
  classical
  have point : ∀ H ∈ A, (weight G H : ℤ) * s.incidence H =
      ∑ t ∈ s.intervals, if H ∈ s.intervalSupport t then (weight G H : ℤ) else 0 := by
    intro H hH
    rw [incidence_eq_interval_count s H (hA hH), ← Finset.sum_filter]
    simp [mul_comm]
  rw [Finset.sum_congr rfl point, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_filter]
  simp only [Setup.wt, Nat.cast_sum]
  apply Finset.sum_congr
  · ext H; simp
  · intro H _; rfl

/-- Off-support common equality credits, counted componentwise. -/
theorem off_support_credit (s : Setup G) (A : Finset (Finset V)) :
    (∑ t ∈ s.B₂, (s.wt ((s.commonAt t ∩ s.equalityComponents) \ A) : ℤ)) =
      ∑ H ∈ s.equalityComponents \ A, (weight G H : ℤ) * s.commonCount H := by
  classical
  simp only [Setup.wt, Nat.cast_sum, Setup.commonCount, Finset.card_eq_sum_ones,
    Nat.cast_sum, Nat.cast_one, Finset.mul_sum]
  have point (t) :
      (∑ H ∈ (s.commonAt t ∩ s.equalityComponents) \ A, (weight G H : ℤ)) =
      ∑ H ∈ s.equalityComponents \ A, if H ∈ s.commonAt t then (weight G H : ℤ) else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext H; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_sdiff]; tauto
    · intro H _; rfl
  simp_rw [point]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  rw [← Finset.sum_filter]
  simp

/-- The negative equality terms are precisely paid by their off-support credits. -/
theorem off_support_surplus (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (A : Finset (Finset V)) :
    0 ≤ (∑ H ∈ s.Hs \ A, s.phi H) +
      ∑ t ∈ s.B₂, (s.wt ((s.commonAt t ∩ s.equalityComponents) \ A) : ℤ) := by
  classical
  rw [off_support_credit]
  have hsub : s.equalityComponents \ A ⊆ s.Hs \ A :=
    Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) (Finset.Subset.refl A)
  have hsplit := Finset.sum_sdiff hsub (f := s.phi)
  have hrest : 0 ≤ ∑ H ∈ (s.Hs \ A) \ (s.equalityComponents \ A), s.phi H := by
    apply Finset.sum_nonneg
    intro H hH
    apply strict_component_surplus s hb H
    simp only [Finset.mem_sdiff] at hH ⊢
    tauto
  have heq : 0 ≤ ∑ H ∈ s.equalityComponents \ A,
      (s.phi H + (weight G H : ℤ) * s.commonCount H) := by
    apply Finset.sum_nonneg
    intro H hH
    have hEq := (Finset.mem_sdiff.mp hH).1
    obtain ⟨hHs, hbH⟩ := Finset.mem_filter.mp hEq
    have hn := component_sigma_nonneg s H hHs
    have he : s.phi H + (weight G H : ℤ) * s.commonCount H =
        (weight G H : ℤ) * s.sigma H := by
      simp only [Setup.phi, Setup.incidence, Setup.sigma, hbH]
      ring
    rw [he]
    exact mul_nonneg (by omega) hn
  rw [Finset.sum_add_distrib] at heq
  omega

/-- Nonnegative total surplus in the no-shortfall case (equation s:surplus). -/
theorem net_surplus_nonneg (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) :
    0 ≤ (∑ H ∈ s.Hs \ s.equalityComponents, s.phi H) +
      ∑ H ∈ s.equalityComponents, (weight G H : ℤ) * s.sigma H := by
  apply add_nonneg
  · exact Finset.sum_nonneg (fun H hH => strict_component_surplus s hb H hH)
  · apply Finset.sum_nonneg
    intro H hH
    exact mul_nonneg (by omega) (component_sigma_nonneg s H (Finset.mem_filter.mp hH).1)

-- s:genrow, sec2_structure.tex:101–112; the temporary no-shortfall assumption is essential.
theorem row_inequality (s : Setup G) (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H)
    (u : V) (hu : u ∈ s.saturated) :
    (∑ v ∈ s.saturated.erase u, (2 * (s.wt (s.support u ∩ s.support v) : ℤ) - 2)) +
    (∑ t ∈ s.B₁, (2 * (s.wt (s.support u ∩ s.intervalSupport t) : ℤ) + 2 * s.lowDeficit t)) +
    (∑ t ∈ s.B₂, s.rowCost u t) ≤ 12 - 6 * s.Omega u := by
  classical
  have hA : s.support u ⊆ s.Hs := Finset.filter_subset _ _
  have hw := (Finset.mem_filter.mp hu).2.2
  have hi := (incidence_identity s).2
  have hoff := off_support_surplus s hb (s.support u)
  have hsplit := Finset.sum_sdiff hA (f := s.phi)
  have hp : (∑ H ∈ s.support u, s.phi H) =
      (∑ H ∈ s.support u, (weight G H : ℤ) * s.incidence H) -
      3 * ∑ H ∈ s.support u, (s.b H : ℤ) := by
    simp only [Setup.phi, Finset.sum_sub_distrib, Finset.mul_sum]
  have ho : s.Omega u = 4 - ∑ H ∈ s.support u, (s.b H : ℤ) := by
    have hw' : (∑ H ∈ s.support u, (weight G H : ℤ)) = 4 := by
      exact_mod_cast hw
    simp only [Setup.Omega, Finset.sum_sub_distrib, hw']
  have hinc := restricted_incidence_sum s (s.support u) hA
  have hpart := interval_sum_partition s (fun A => (s.wt (s.support u ∩ A) : ℤ))
  have herase := Finset.sum_erase_add (s.saturated) (fun v =>
    (s.wt (s.support u ∩ s.support v) : ℤ)) hu
  norm_num only [Finset.inter_self, hw, Nat.cast_ofNat] at herase
  have hcard : ((s.saturated.erase u).card : ℤ) + 1 = s.saturated.card := by
    exact_mod_cast Finset.card_erase_add_one hu
  have hrow :
      (∑ v ∈ s.saturated.erase u, (2 * (s.wt (s.support u ∩ s.support v) : ℤ) - 2)) +
      (∑ t ∈ s.B₁, (2 * (s.wt (s.support u ∩ s.intervalSupport t) : ℤ) + 2 * s.lowDeficit t)) +
      (∑ t ∈ s.B₂, s.rowCost u t) =
      2 * (∑ H ∈ s.support u, (weight G H : ℤ) * s.incidence H) -
      2 * s.saturated.card - 6 + 2 * s.Dlow -
      2 * ∑ t ∈ s.B₂, (s.wt ((s.commonAt t ∩ s.equalityComponents) \ s.support u) : ℤ) := by
    simp only [Setup.rowCost, Setup.Dlow, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hinc, hpart, ← herase]
    linarith only [hcard]
  rw [hrow]
  linarith

/-- The declared cohesion bounds exhaust the interval weight at a saturated root. -/
theorem saturated_contains_interval_support (s : Setup G) (u : V)
    (hu : u ∈ s.saturated) (t : ℕ × ℕ) (ht : s.type2 t) :
    s.intervalSupport t ⊆ s.support u := by
  obtain ⟨w, v, R, hR⟩ := shortfall_shortest s t ht
  have hout := shortfall_saturated_outside s u hu t ht
  have ha : u ∉ s.P ∪ R.toFinset := by
    intro hm
    apply hout
    rcases Finset.mem_union.mp hm with hm | hm
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (hR.2.2.2.1 hm)
  have hw := (Finset.mem_filter.mp hu).2.2
  have hlo := interval_overlap_lower s t ht w v R hR u ha hw
  have hd := interval_budget s t ht
  have hdef : s.deficit t = 3 - (s.wt (s.intervalSupport t) : ℤ) := rfl
  have hge : s.wt (s.intervalSupport t) ≤ s.wt (s.support u ∩ s.intervalSupport t) := by
    by_cases hz : s.deficit t = 0
    · have hh := hlo.1 hz
      omega
    · have hh := hlo.2 (by omega)
      omega
  intro H hH
  by_contra hn
  have hHH : H ∈ s.Hs := by
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hH
    exact (Finset.mem_filter.mp hx).1
  have hpos : 0 < weight G H := by
    obtain ⟨x, hx⟩ := component_nonempty hHH
    let : Nonempty (H : Set V) := ⟨⟨x, hx⟩⟩
    have hh := one_le_largestInducedTreeSize (G.induce (H : Set V))
    unfold weight treeNumber
    omega
  have hh := Finset.sum_lt_sum_of_subset (f := weight G)
    (show s.support u ∩ s.intervalSupport t ⊆ s.intervalSupport t from Finset.inter_subset_right) hH
    (by simp [hn]) hpos (fun _ _ _ => Nat.zero_le _)
  exact (not_lt_of_ge hge) hh

-- s:offroot, sec2_structure.tex:115–118. No block-count hypothesis in the proposition.
theorem common_nonclique_saturated (s : Setup G) (u : V) (hu : u ∈ s.saturated)
    (t : ℕ × ℕ) (ht : s.type2 t) (H : Finset V)
    (hH : H ∈ s.commonAt t ∩ s.equalityComponents) (hn : ¬ Clique G H) :
    H ∈ s.support u := by
  obtain ⟨w, v, R, hR⟩ := shortfall_shortest s t ht
  have hw : w ∈ s.portals t := by simp [Setup.portals, hR.1.1, hR.1.2]
  have hc := (Finset.mem_filter.mp (Finset.mem_inter.mp hH).1).2 w hw
  exact saturated_contains_interval_support s u hu t ht
    (Finset.mem_biUnion.mpr ⟨w, hw, hc⟩)

-- Local explicit forest unions for the shortfall tree constructions.
theorem shortfall_indexed_attachment_local (S B : Finset V) (A : Finset (Finset V))
    (E : Finset V → Finset V) (hA : A ⊆ components G S)
    (hB : TreeOn G B) (hd : ∀ H ∈ A, Disjoint B (E H))
    (hE : ∀ H ∈ A, E H ⊆ H)
    (hf : ∀ H ∈ A, (G.induce (E H : Set V)).IsAcyclic)
    (ha : ∀ H ∈ A, ∀ K ∈ components G (E H),
      ((K.product B).filter fun xy => G.Adj xy.1 xy.2).card = 1) :
    TreeOn G (B ∪ A.biUnion E) ∧
      (B ∪ A.biUnion E).card = B.card + ∑ H ∈ A, (E H).card := by
  have hES : ∀ H ∈ A, E H ⊆ S := fun H hH =>
    (hE H hH).trans (Finset.mem_filter.mp (hA hH)).2.1
  have hpair : ∀ H ∈ A, ∀ K ∈ A, H ≠ K → Anticomplete G (E H) (E K) := by
    intro H hH K hK hne
    have hh := components_anticomplete (hA hH) (hA hK) hne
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

theorem shortfall_indexed_attachment (S B : Finset V) (A : Finset (Finset V))
    (E : Finset V → Finset V) (hA : A ⊆ components G S)
    (hB : TreeOn G B) (hd : Disjoint B S)
    (hE : ∀ H ∈ A, E H ⊆ H)
    (hf : ∀ H ∈ A, (G.induce (E H : Set V)).IsAcyclic)
    (ha : ∀ H ∈ A, ∀ K ∈ components G (E H),
      ((K.product B).filter fun xy => G.Adj xy.1 xy.2).card = 1) :
    TreeOn G (B ∪ A.biUnion E) ∧
      (B ∪ A.biUnion E).card = B.card + ∑ H ∈ A, (E H).card := by
  apply shortfall_indexed_attachment_local S B A E hA hB _ hE hf ha
  intro H hH
  exact hd.mono_right ((hE H hH).trans (Finset.mem_filter.mp (hA hH)).2.1)

theorem shortfall_root_edge_count (H E : Finset V) (x : V)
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

theorem shortfall_root_tree_supported (s : Setup G) (x : V) (hx : x ∉ s.P) :
    ∃ T : Finset V, TreeOn G T ∧ T.card = 1 + s.F x ∧
      x ∈ T ∧ T ⊆ insert x s.P ∧
      ∀ y ∈ T, y ≠ x → ∃ H ∈ s.support x, y ∈ H := by
  let E := fun H => optimalForest G H (mask G H x)
  have hs H := optimalForest_spec (G := G) H (mask G H x)
  have hh := shortfall_indexed_attachment s.P {x} s.Hs E (by intro H hH; exact hH)
    (singleton_tree x) (by simpa) (fun H _ => (hs H).1)
    (fun H _ => (hs H).2.1.1)
    (fun H _ => shortfall_root_edge_count H (E H) x (hs H).1 (hs H).2.1)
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

theorem shortfall_root_tree (s : Setup G) (x : V) (hx : x ∉ s.P) :
    ∃ T : Finset V, TreeOn G T ∧ T.card = 1 + s.F x ∧
      x ∈ T ∧ T ⊆ insert x s.P := by
  obtain ⟨T, hT, hc, hxT, hsub, _⟩ := shortfall_root_tree_supported s x hx
  exact ⟨T, hT, hc, hxT, hsub⟩


theorem shortfall_pair_edge_count (P H E B : Finset V) (w u : V)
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


theorem shortfall_path_connected {R : List V} (hR : PathList G R) :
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

theorem shortfall_tree_in_connected (S : Finset V) (hc : ConnectedOn G S)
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

theorem shortfall_interval_subset (s : Setup G) (t : ℕ × ℕ) (ht : t ∈ s.intervals) :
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

theorem shortfall_interval_path (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t) :
    PathList G (s.interval t) := by
  refine ⟨by intro he; have := ht.2; rw [he] at this; simp at this,
    s.cover.path_valid.2.1.drop.take,
    (s.cover.path_valid.2.2.drop t.1).take _⟩

theorem shortfall_ends_ne {R : List V} (hn : R.Nodup) (hl : 2 ≤ R.length)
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

theorem shortfall_portal_data (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t)
    (w u : V) (he : Ends (s.interval t) w u) :
    s.portals t = {w, u} ∧ w ∉ s.P ∧ u ∉ s.P ∧ w ≠ u ∧
      s.intervalSupport t = s.support w ∪ s.support u := by
  have hp : s.portals t = {w, u} := by simp [Setup.portals, he.1, he.2]
  have hw := shortfall_interval_subset s t ht.1 (List.mem_toFinset.mpr (List.mem_of_mem_head? he.1))
  have hu := shortfall_interval_subset s t ht.1 (List.mem_toFinset.mpr (List.mem_of_mem_getLast? he.2))
  refine ⟨hp, (Finset.mem_sdiff.mp hw).2, (Finset.mem_sdiff.mp hu).2,
    shortfall_ends_ne (shortfall_interval_path s t ht).2.1 ht.2 he, ?_⟩
  simp [Setup.intervalSupport, hp]


/-- The weight-three anchor is an actual induced five-vertex tree. -/
theorem weight_three_tree (s : Setup G) (H : Finset V) (hw : weight G H = 3) :
    ∃ T ⊆ H, TreeOn G T ∧ T.card = 5 := by
  have bound (T : Finset V) (ht : TreeOn G T) : T.card ≤ 5 :=
    (card_le_largestInducedTreeSize ht).trans s.bad.2.2.1
  by_contra hn
  have hb : treeNumber G H ≤ 4 := treeNumber_le_of_bound (by
    intro T hTH ht
    have hle := bound T ht
    have hne : T.card ≠ 5 := fun he => hn ⟨T, hTH, ht, he⟩
    omega)
  unfold weight at hw
  omega

/-- Separation bounds any tree anticomplete to the weight-three anchor.
The two trees and their closest pair are explicit in the proof. -/
theorem weight_three_anticomplete_tree (s : Setup G) (H T : Finset V)
    (hw : weight G H = 3) (ht : TreeOn G T) (ha : Anticomplete G H T) :
    T.card ≤ 3 := by
  obtain ⟨U, hUH, hU, hcU⟩ := weight_three_tree s H hw
  have hUT : Anticomplete G U T :=
    ⟨ha.1.mono_left hUH, fun x hx y hy => ha.2 x (hUH hx) y hy⟩
  obtain ⟨x⟩ := hU.connected.nonempty
  obtain ⟨y⟩ := ht.connected.nonempty
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (U.product T)
    (fun p => G.dist p.1 p.2)
    ⟨(x.val, y.val), Finset.mem_product.mpr ⟨x.property, y.property⟩⟩
  obtain ⟨hpU, hpT⟩ := Finset.mem_product.mp hp
  have hne : p.1 ≠ p.2 := by
    intro he
    exact Finset.disjoint_left.mp hUT.1 (he ▸ hpU) hpT
  have hd0 := dist_ne_zero_iff_ne_and_reachable.mpr ⟨hne, s.bad.1 p.1 p.2⟩
  have hd1 : G.dist p.1 p.2 ≠ 1 :=
    fun he => hUT.2 p.1 hpU p.2 hpT (dist_eq_one_iff_adj.mp he)
  have hh := tree_separation s.bad.1 U T hU ht hUT (G.dist p.1 p.2)
    ⟨p.1, hpU, p.2, hpT, rfl⟩
    (fun a ha b hb => hmin (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩))
  rw [hcU] at hh
  have hb := s.bad.2.2.1
  omega

/-- All other endpoint components have tree number at most three. -/
theorem weight_three_other_treeNumber (s : Setup G) (H K : Finset V)
    (hH : H ∈ s.Hs) (hK : K ∈ s.Hs) (hne : H ≠ K) (hw : weight G H = 3) :
    treeNumber G K ≤ 3 := by
  have ha := components_anticomplete hH hK hne
  apply treeNumber_le_of_bound
  intro T hTK ht
  exact weight_three_anticomplete_tree s H T hw ht
    ⟨ha.1.mono_right hTK, fun x hx y hy => ha.2 x hx y (hTK hy)⟩

theorem shortfall_induced_path_tree {R : List V} (hR : InducedPath G R) :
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
      have hn : a ∉ (b :: L).toFinset := by
        simpa using (List.nodup_cons.mp hR.1.2.1).1
      have hab := (List.isChain_cons_cons.mp hR.1.2.2).1
      have hh := (ih ht).induce_insert_of_unique_adj hn
        (by simp : b ∈ (b :: L).toFinset) hab (by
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

/-- The induced P₄ supplied by a split component contradicts separation. -/
theorem weight_three_other_one_block (s : Setup G) (H K : Finset V)
    (hH : H ∈ s.Hs) (hK : K ∈ s.Hs) (hne : H ≠ K) (hw : weight G H = 3) :
    s.b K = 1 := by
  have hp := component_block_pos s hK
  by_contra hn
  obtain ⟨q, hq, hlen, hsub⟩ := (split_not_join s K hK (by omega)).2
  have ha := components_anticomplete hH hK hne
  have hb := weight_three_anticomplete_tree s H q.toFinset hw
    (shortfall_induced_path_tree hq)
    ⟨ha.1.mono_right hsub, fun x hx y hy => ha.2 x hx y (hsub hy)⟩
  rw [List.toFinset_card_of_nodup hq.1.2.1, hlen] at hb
  omega

theorem shortfall_weight_pos (s : Setup G) {H : Finset V} (hH : H ∈ s.Hs) :
    0 < weight G H := by
  obtain ⟨v, hv⟩ := component_nonempty hH
  let : Nonempty (H : Set V) := ⟨⟨v, hv⟩⟩
  have hh := one_le_largestInducedTreeSize (G.induce (H : Set V))
  unfold weight treeNumber
  omega

theorem shortfall_support_nonempty (s : Setup G) (t : ℕ × ℕ)
    (ht : t ∈ s.intervals) (x : V) (hx : x ∈ s.portals t) :
    (s.support x).Nonempty := by
  obtain ⟨v, hv⟩ := (interval_rigidity s).2.2.2 x
    (Finset.mem_biUnion.mpr ⟨t, ht, hx⟩)
  obtain ⟨hvP, hxv⟩ := Finset.mem_filter.mp hv
  obtain ⟨H, hH, hvH⟩ := component_cover s.P v hvP
  exact ⟨H, Finset.mem_filter.mpr ⟨hH, v, Finset.mem_filter.mpr ⟨hvH, hxv⟩⟩⟩

/-- A Type-2 interval meeting a weight-three component has precisely that
component at each portal; in particular the occurrence is common. -/
theorem weight_three_interval_support (s : Setup G) (H : Finset V)
    (hw : weight G H = 3) (t : ℕ × ℕ) (ht : s.type2 t)
    (hHI : H ∈ s.intervalSupport t) :
    s.intervalSupport t = {H} ∧ ∀ x ∈ s.portals t, s.support x = {H} := by
  have hle := (interval_budget s t ht).1
  have hsub : s.intervalSupport t ⊆ {H} := by
    intro K hK
    by_contra hn
    have hne : K ≠ H := by simpa using hn
    have hKH : K ∈ s.Hs := by
      obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hK
      exact (Finset.mem_filter.mp hx).1
    have hh := Finset.sum_le_sum_of_subset (f := weight G)
      (show {K, H} ⊆ s.intervalSupport t from Finset.insert_subset hK
        (Finset.singleton_subset_iff.mpr hHI))
    have hpos := shortfall_weight_pos s hKH
    simp only [Finset.sum_pair hne, hw] at hh
    change weight G K + 3 ≤ s.wt (s.intervalSupport t) at hh
    omega
  have heq := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hHI)
  refine ⟨heq, ?_⟩
  intro x hx
  have hxsub : s.support x ⊆ {H} := fun K hK =>
    hsub (Finset.mem_biUnion.mpr ⟨x, hx, hK⟩)
  obtain ⟨K, hK⟩ := shortfall_support_nonempty s t ht.1 x hx
  have he : K = H := Finset.mem_singleton.mp (hxsub hK)
  exact Finset.Subset.antisymm hxsub
    (Finset.singleton_subset_iff.mpr (he ▸ hK))

/-- The selected root forest has at least the total weight of its support. -/
theorem shortfall_support_le_F (s : Setup G) (x : V) :
    s.wt (s.support x) ≤ s.F x := by
  apply (Finset.sum_le_sum ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  intro H hH
  obtain ⟨hH, hm⟩ := Finset.mem_filter.mp hH
  exact component_attachment H (mask G H x) (Finset.mem_filter.mp hH).2.2.1 hm
    (Finset.filter_subset _ _)

/-- A root of forest value at least three must meet the weight-three anchor.
The separating tree is the union of all optimal forests with this root. -/
theorem weight_three_root_meets (s : Setup G) (H : Finset V) (hH : H ∈ s.Hs)
    (hw : weight G H = 3) (x : V) (hx : x ∉ s.P) (hf : 3 ≤ s.F x) :
    H ∈ s.support x := by
  by_contra hn
  obtain ⟨T, hT, hc, hxT, hsub, hs⟩ := shortfall_root_tree_supported s x hx
  have hHP := (Finset.mem_filter.mp hH).2.1
  have hmiss : ∀ y ∈ H, ¬ G.Adj x y := by
    intro y hy he
    exact hn (Finset.mem_filter.mpr ⟨hH, y, Finset.mem_filter.mpr ⟨hy, he⟩⟩)
  have ha : Anticomplete G H T := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro y hyH hyT
      by_cases he : y = x
      · exact hx (he ▸ hHP hyH)
      · obtain ⟨K, hK, hyK⟩ := hs y hyT he
        exact Finset.disjoint_left.mp
          (components_anticomplete hH (Finset.mem_filter.mp hK).1
            (fun he => hn (he.symm ▸ hK))).1 hyH hyK
    · intro y hy z hz he
      by_cases heq : z = x
      · exact hmiss y hy (heq ▸ he.symm)
      · obtain ⟨K, hK, hzK⟩ := hs z hz heq
        exact (components_anticomplete hH (Finset.mem_filter.mp hK).1
          (fun he => hn (he.symm ▸ hK))).2 y hy z hzK he
  have hb := weight_three_anticomplete_tree s H T hw hT ha
  omega

/-- Weight-three full singletons have no second supported component. -/
theorem weight_three_full_root_support (s : Setup G) (H : Finset V) (hH : H ∈ s.Hs)
    (hw : weight G H = 3) (x : V) (hx : x ∉ s.P)
    (hwt : s.wt (s.support x) = 3) : s.support x = {H} := by
  have hm := weight_three_root_meets s H hH hw x hx
    (hwt ▸ shortfall_support_le_F s x)
  apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hm)
  intro K hK
  by_contra hn
  have hne : K ≠ H := by simpa using hn
  have hp := shortfall_weight_pos s (Finset.mem_filter.mp hK).1
  have hh := Finset.sum_le_sum_of_subset (f := weight G)
    (show {K, H} ⊆ s.support x from Finset.insert_subset hK
      (Finset.singleton_subset_iff.mpr hm))
  simp only [Finset.sum_pair hne, hw] at hh
  change weight G K + 3 ≤ s.wt (s.support x) at hh
  omega

/-- One portal of an interval meeting the anchor has forest value four. -/
theorem weight_three_interval_saturated_portal (s : Setup G) (H : Finset V)
    (hw : weight G H = 3) (t : ℕ × ℕ) (ht : s.type2 t)
    (hHI : H ∈ s.intervalSupport t) :
    ∃ x ∈ s.portals t, s.F x = 4 := by
  obtain ⟨w, u, R, hR⟩ := shortfall_shortest s t ht
  have hp : s.portals t = {w, u} := by simp [Setup.portals, hR.1.1, hR.1.2]
  have hwP : w ∈ s.portals t := by simp [hp]
  have huP : u ∈ s.portals t := by simp [hp]
  have hs := (weight_three_interval_support s H hw t ht hHI).2
  have hHw : H ∈ s.support w := by rw [hs w hwP]; simp
  have hHu : H ∈ s.support u := by rw [hs u huP]; simp
  obtain ⟨hHH, hmW⟩ := Finset.mem_filter.mp hHw
  have hmU := (Finset.mem_filter.mp hHu).2
  have hHP := (Finset.mem_filter.mp hHH).2.1
  have hd := (interval_rigidity s).2.2.1 t ht w u hR.1
  have hdm : Disjoint (mask G H w) (mask G H u) := hd.mono
    (fun v hv => Finset.mem_filter.mpr ⟨hHP (Finset.mem_filter.mp hv).1,
      (Finset.mem_filter.mp hv).2⟩)
    (fun v hv => Finset.mem_filter.mpr ⟨hHP (Finset.mem_filter.mp hv).1,
      (Finset.mem_filter.mp hv).2⟩)
  have hcard : 2 ≤ H.card := by
    obtain ⟨v, hv⟩ := hmW
    obtain ⟨z, hz⟩ := hmU
    have hne : v ≠ z := fun he => Finset.disjoint_left.mp hdm (he ▸ hv) hz
    have hh := Finset.card_le_card (show {v, z} ⊆ H from
      Finset.insert_subset (Finset.mem_filter.mp hv).1
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hz).1))
    simpa [hne] using hh
  have hb := (disjoint_mask_boost H (mask G H w) (mask G H u)
    (Finset.mem_filter.mp hHH).2.2.1 hcard
    (treeNumber_le_of_bound (fun T _ hT =>
      (card_le_largestInducedTreeSize hT).trans s.bad.2.2.1))
    hmW hmU (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdm).1
  have hwle : attachment G H w ≤ s.F w :=
    Finset.single_le_sum (f := fun K => attachment G K w) (fun _ _ => Nat.zero_le _) hHH
  have hule : attachment G H u ≤ s.F u :=
    Finset.single_le_sum (f := fun K => attachment G K u) (fun _ _ => Nat.zero_le _) hHH
  have hfw := root_budget s w (shortfall_portal_outside s ht.1 hwP)
  have hfu := root_budget s u (shortfall_portal_outside s ht.1 huP)
  change 2 * weight G H + 1 ≤ attachment G H w + attachment G H u at hb
  rw [hw] at hb
  have he : s.F w = 4 ∨ s.F u = 4 := by omega
  exact he.elim (fun h => ⟨w, hwP, h⟩) (fun h => ⟨u, huP, h⟩)

/-- Residual vertices have no neighbours in P. -/
theorem shortfall_residual_free (s : Setup G) (D : Finset V)
    (hD : s.ResidualComponent D) (v : V) (hv : v ∈ D) :
    v ∉ s.P ∪ s.Sall ∧ mask G s.P v = ∅ := by
  have hout := (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hD.1).2.1 hv)).2
  refine ⟨hout, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro p hp
  obtain ⟨hpP, hvp⟩ := Finset.mem_filter.mp hp
  have hb : v ∈ boundary G s.P := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun hh => hout (Finset.mem_union_left _ hh), p, hpP, hvp⟩
  exact hout ((endpoint_confinement s).2.2.2.1 hb)

/-- The forest-value-four portal cannot hit the residual component. -/
theorem weight_three_interval_misses_portal (s : Setup G) (H D : Finset V)
    (hw : weight G H = 3) (hD : s.ResidualComponent D)
    (t : ℕ × ℕ) (ht : s.type2 t) (hHI : H ∈ s.intervalSupport t) :
    ∃ x ∈ s.portals t, mask G D x = ∅ := by
  obtain ⟨x, hx, hf⟩ := weight_three_interval_saturated_portal s H hw t ht hHI
  refine ⟨x, hx, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro v hv
  obtain ⟨hvD, hxv⟩ := Finset.mem_filter.mp hv
  have hfree := shortfall_residual_free s D hD v hvD
  have hxS : x ∈ s.Sall := Finset.mem_biUnion.mpr ⟨t, ht.1, hx⟩
  exact saturated_root_no_free_neighbor s x (shortfall_portal_outside s ht.1 hx) hf v
    (fun he => hfree.1 (Finset.mem_union_right _ (he.symm ▸ hxS)))
    (fun hh => hfree.1 (Finset.mem_union_left _ hh)) hfree.2 hxv

/-- The weight-three intervals contribute at most one residual hit each. -/
theorem weight_three_interval_hit_count (s : Setup G) (H D : Finset V)
    (hw : weight G H = 3) (hD : s.ResidualComponent D)
    (t : ℕ × ℕ) (ht : s.type2 t) (hHI : H ∈ s.intervalSupport t) :
    ((s.portals t).filter fun x => (mask G D x).Nonempty).card ≤ 1 := by
  obtain ⟨x, hx, hempty⟩ := weight_three_interval_misses_portal s H D hw hD t ht hHI
  have hsub : (s.portals t).filter (fun x => (mask G D x).Nonempty) ⊆
      (s.portals t).erase x := by
    intro y hy
    obtain ⟨hy, hm⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_erase.mpr ⟨?_, hy⟩
    intro he
    subst y
    rw [hempty] at hm
    exact Finset.not_nonempty_empty hm
  have hh := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at hh
  obtain ⟨w, u, R, hR⟩ := shortfall_shortest s t ht
  have hp : s.portals t = {w, u} := by simp [Setup.portals, hR.1.1, hR.1.2]
  have hcard : (s.portals t).card ≤ 2 := by
    rw [hp]
    by_cases he : w = u <;> simp [he]
  omega

/-- Attaching a residual neighbour to the explicit root tree adds one leaf.
This is the tree used to rule out low singletons of weight two. -/
theorem shortfall_residual_root_tree (s : Setup G) (D : Finset V)
    (hD : s.ResidualComponent D) (x d : V) (hx : x ∈ s.Sall)
    (hxP : x ∉ s.P) (hd : d ∈ D) (he : G.Adj x d) :
    ∃ T, TreeOn G T ∧ T.card = 2 + s.F x ∧
      d ∈ T ∧ x ∈ T ∧
      ∀ y ∈ T, y ≠ d → y ≠ x → ∃ H ∈ s.support x, y ∈ H := by
  have hf := shortfall_residual_free s D hD d hd
  obtain ⟨T, hT, hc, hxT, hTP, hs⟩ := shortfall_root_tree_supported s x hxP
  have hdx : d ≠ x := fun he => hf.1 (Finset.mem_union_right _ (he.symm ▸ hx))
  have hdT : d ∉ T := by
    intro hh
    rcases Finset.mem_insert.mp (hTP hh) with hh | hh
    · exact hdx hh
    · exact hf.1 (Finset.mem_union_left _ hh)
  have ht := hT.induce_insert_of_unique_adj hdT hxT he.symm (by
    intro y hy hadj
    rcases Finset.mem_insert.mp (hTP hy) with hy | hy
    · exact hy
    · have hm : y ∈ mask G s.P d := Finset.mem_filter.mpr ⟨hy, hadj⟩
      rw [hf.2] at hm
      exact (Finset.notMem_empty _ hm).elim)
  refine ⟨insert d T, ht, ?_, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem hxT, ?_⟩
  · rw [Finset.card_insert_of_notMem hdT, hc]; omega
  · intro y hy hyd hyx
    exact hs y ((Finset.mem_insert.mp hy).resolve_left hyd) hyx

/-- A residual hit at a root missing the weight-three anchor forces weight
at most one. This includes every low singleton of weight at most two. -/
theorem weight_three_hit_root_forest (s : Setup G) (H D : Finset V)
    (hH : H ∈ s.Hs) (hw : weight G H = 3) (hD : s.ResidualComponent D)
    (x : V) (hx : x ∈ s.Sall) (hxP : x ∉ s.P)
    (hmiss : H ∉ s.support x) (hit : (mask G D x).Nonempty) :
    s.F x ≤ 1 := by
  obtain ⟨d, hd⟩ := hit
  obtain ⟨hdD, hxd⟩ := Finset.mem_filter.mp hd
  obtain ⟨T, hT, hc, _, _, hs⟩ :=
    shortfall_residual_root_tree s D hD x d hx hxP hdD hxd
  have hf := shortfall_residual_free s D hD d hdD
  have hHP := (Finset.mem_filter.mp hH).2.1
  have hdx : ∀ y ∈ H, ¬ G.Adj d y := by
    intro y hy he
    have hm : y ∈ mask G s.P d := Finset.mem_filter.mpr ⟨hHP hy, he⟩
    rw [hf.2] at hm
    exact Finset.notMem_empty _ hm
  have hxx : ∀ y ∈ H, ¬ G.Adj x y := by
    intro y hy he
    exact hmiss (Finset.mem_filter.mpr ⟨hH, y, Finset.mem_filter.mpr ⟨hy, he⟩⟩)
  have ha : Anticomplete G H T := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro y hyH hyT
      by_cases hyd : y = d
      · exact hf.1 (Finset.mem_union_left _ (hyd ▸ hHP hyH))
      by_cases hyx : y = x
      · exact hxP (hyx ▸ hHP hyH)
      obtain ⟨K, hK, hyK⟩ := hs y hyT hyd hyx
      exact Finset.disjoint_left.mp
        (components_anticomplete hH (Finset.mem_filter.mp hK).1
          (fun he => hmiss (he.symm ▸ hK))).1 hyH hyK
    · intro y hy z hz he
      by_cases hzd : z = d
      · exact hdx y hy (hzd ▸ he.symm)
      by_cases hzx : z = x
      · exact hxx y hy (hzx ▸ he.symm)
      obtain ⟨K, hK, hzK⟩ := hs z hz hzd hzx
      exact (components_anticomplete hH (Finset.mem_filter.mp hK).1
        (fun he => hmiss (he.symm ▸ hK))).2 y hy z hzK he
  have hb := weight_three_anticomplete_tree s H T hw hT ha
  have hwt := shortfall_support_le_F s x
  omega

/-- Explicit pair tree: retain an induced portal backbone and attach the
optimal forests for the union of its two masks in each supported component. -/
theorem shortfall_interval_tree (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t) :
    ∃ B T, B ⊆ (s.interval t).toFinset ∧ 2 ≤ B.card ∧
      TreeOn G T ∧ B ⊆ T ∧
      B.card + s.wt (s.intervalSupport t) ≤ T.card ∧
      ∀ v ∈ T, v ∉ B → ∃ H ∈ s.intervalSupport t, v ∈ H := by
  obtain ⟨w, u, R, hR⟩ := shortfall_shortest s t ht
  obtain ⟨hp, hwP, huP, hne, hsup⟩ := shortfall_portal_data s t ht w u hR.1
  obtain ⟨B, hBI, hwB, huB, hB⟩ := shortfall_tree_in_connected
    (s.interval t).toFinset (shortfall_path_connected (shortfall_interval_path s t ht))
    w u (List.mem_toFinset.mpr (List.mem_of_mem_head? hR.1.1))
    (List.mem_toFinset.mpr (List.mem_of_mem_getLast? hR.1.2))
  have hd : Disjoint B s.P := by
    apply Finset.disjoint_left.mpr
    intro x hx hxp
    exact (Finset.mem_sdiff.mp (shortfall_interval_subset s t ht.1 (hBI hx))).2 hxp
  have hint : Anticomplete G (B \ {w, u}) s.P := by
    refine ⟨hd.mono_left Finset.sdiff_subset, ?_⟩
    intro x hx p hpP
    apply (interval_rigidity s).2.1 t ht.1 x _ p hpP
    rw [hp]
    exact Finset.mem_sdiff.mpr ⟨hBI (Finset.mem_sdiff.mp hx).1,
      (Finset.mem_sdiff.mp hx).2⟩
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
  have hh := shortfall_indexed_attachment s.P B A E hA hB hd
    (fun H _ => (hs H).1) (fun H _ => (hs H).2.1.1)
    (fun H hH => shortfall_pair_edge_count s.P H (E H) B w u
      (Finset.mem_filter.mp (hA hH)).2.1 (hs H).1 hwB huB hint
      ((interval_rigidity s).2.2.1 t ht w u hR.1) (hs H).2.1)
  refine ⟨B, B ∪ A.biUnion E, hBI, ?_, hh.1, Finset.subset_union_left, ?_, ?_⟩
  · have hh := Finset.card_le_card (show {w, u} ⊆ B from
      Finset.insert_subset hwB (Finset.singleton_subset_iff.mpr huB))
    simpa [hne] using hh
  · rw [hh.2]
    exact Nat.add_le_add_left (Finset.sum_le_sum hweight) _
  · intro v hv hn
    obtain ⟨H, hH, hv⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hv).resolve_left hn)
    exact ⟨H, hH, (hs H).1 hv⟩

/-- A Type-2 interval missing the anchor has total support weight at most one.
The explicit pair tree would otherwise be an anticomplete four-tree. -/
theorem weight_three_missing_interval_weight (s : Setup G) (H : Finset V)
    (hH : H ∈ s.Hs) (hw : weight G H = 3) (t : ℕ × ℕ) (ht : s.type2 t)
    (hmiss : H ∉ s.intervalSupport t) : s.wt (s.intervalSupport t) ≤ 1 := by
  obtain ⟨B, T, hBI, hcard, hT, _, hsize, hs⟩ := shortfall_interval_tree s t ht
  have hHP := (Finset.mem_filter.mp hH).2.1
  have hBP : Disjoint B s.P := by
    apply Finset.disjoint_left.mpr
    intro x hx hxp
    exact (Finset.mem_sdiff.mp (shortfall_interval_subset s t ht.1 (hBI hx))).2 hxp
  have hBH : ∀ x ∈ B, ∀ y ∈ H, ¬ G.Adj x y := by
    intro x hx y hy he
    by_cases hxportal : x ∈ s.portals t
    · exact hmiss (Finset.mem_biUnion.mpr ⟨x, hxportal,
        Finset.mem_filter.mpr ⟨hH, y, Finset.mem_filter.mpr ⟨hy, he⟩⟩⟩)
    · exact (interval_rigidity s).2.1 t ht.1 x
        (Finset.mem_sdiff.mpr ⟨hBI hx, hxportal⟩) y (hHP hy) he
  have hsup (K : Finset V) (hK : K ∈ s.intervalSupport t) : K ∈ s.Hs := by
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hK
    exact (Finset.mem_filter.mp hx).1
  have ha : Anticomplete G H T := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro y hyH hyT
      by_cases hyB : y ∈ B
      · exact Finset.disjoint_left.mp hBP hyB (hHP hyH)
      obtain ⟨K, hK, hyK⟩ := hs y hyT hyB
      exact Finset.disjoint_left.mp
        (components_anticomplete hH (hsup K hK)
          (fun he => hmiss (he.symm ▸ hK))).1 hyH hyK
    · intro y hy z hz he
      by_cases hzB : z ∈ B
      · exact hBH z hzB y hy he.symm
      obtain ⟨K, hK, hzK⟩ := hs z hz hzB
      exact (components_anticomplete hH (hsup K hK)
        (fun he => hmiss (he.symm ▸ hK))).2 y hy z hzK he
  have hb := weight_three_anticomplete_tree s H T hw hT ha
  omega

/-- A common component contributes at least two forest vertices at either
portal: its two nonempty masks are disjoint, hence each is proper. -/
theorem shortfall_common_attachment_two (s : Setup G) (t : ℕ × ℕ)
    (ht : s.type2 t) (w u : V) (he : Ends (s.interval t) w u) (K : Finset V)
    (hKw : K ∈ s.support w) (hKu : K ∈ s.support u) :
    2 ≤ attachment G K w ∧ 2 ≤ attachment G K u := by
  have hK := (Finset.mem_filter.mp hKw).1
  have hKP := (Finset.mem_filter.mp hK).2.1
  have hw := (Finset.mem_filter.mp hKw).2
  have hu := (Finset.mem_filter.mp hKu).2
  have hd := (interval_rigidity s).2.2.1 t ht w u he
  have hdm : Disjoint (mask G K w) (mask G K u) := hd.mono
    (fun v hv => Finset.mem_filter.mpr ⟨hKP (Finset.mem_filter.mp hv).1,
      (Finset.mem_filter.mp hv).2⟩)
    (fun v hv => Finset.mem_filter.mpr ⟨hKP (Finset.mem_filter.mp hv).1,
      (Finset.mem_filter.mp hv).2⟩)
  have proper (x y : V) (hy : (mask G K y).Nonempty)
      (hd : Disjoint (mask G K x) (mask G K y)) : mask G K x ≠ K := by
    intro heq
    obtain ⟨v, hv⟩ := hy
    have hvx : v ∈ mask G K x := by rw [heq]; exact (Finset.mem_filter.mp hv).1
    exact Finset.disjoint_left.mp hd hvx hv
  exact ⟨forest_two_le_of_proper (Finset.mem_filter.mp hK).2.2.1 hw
      (Finset.filter_subset _ _) (proper w u hu hdm),
    forest_two_le_of_proper (Finset.mem_filter.mp hK).2.2.1 hu
      (Finset.filter_subset _ _) (proper u w hw hdm.symm)⟩

/-- A positive support of total weight at most one is a singleton. -/
theorem shortfall_support_weight_one (s : Setup G) (A : Finset (Finset V))
    (hA : A ⊆ s.Hs) (hne : A.Nonempty) (hw : s.wt A ≤ 1) :
    ∃ K, A = {K} ∧ weight G K = 1 := by
  obtain ⟨K, hK⟩ := hne
  have hp := shortfall_weight_pos s (hA hK)
  have hk : weight G K ≤ s.wt A :=
    Finset.single_le_sum (f := weight G) (fun _ _ => Nat.zero_le _) hK
  have he : A = {K} := by
    apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hK)
    intro L hL
    by_contra hn
    have hne : L ≠ K := by simpa using hn
    have hpos := shortfall_weight_pos s (hA hL)
    have hh := Finset.sum_le_sum_of_subset (f := weight G)
      (show {L, K} ⊆ A from Finset.insert_subset hL (Finset.singleton_subset_iff.mpr hK))
    simp only [Finset.sum_pair hne] at hh
    change weight G L + weight G K ≤ s.wt A at hh
    omega
  exact ⟨K, he, by omega⟩

/-- Weight one in a connected endpoint component is equivalent to a clique. -/
theorem shortfall_weight_one_iff_clique (s : Setup G) (H : Finset V) (hH : H ∈ s.Hs) :
    weight G H = 1 ↔ Clique G H := by
  have hc := (Finset.mem_filter.mp hH).2.2.1
  constructor
  · intro hw x hx y hy hne
    let x' : (H : Set V) := ⟨x, hx⟩
    let y' : (H : Set V) := ⟨y, hy⟩
    obtain ⟨p, hp, hd⟩ := hc.exists_path_of_dist x' y'
    have hh := card_le_largestInducedTreeSize (p.induce_support_isTree_of_length_eq_dist hd)
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hd] at hh
    have hpos := hc.pos_dist_of_ne
      (show x' ≠ y' from fun he => hne (congrArg Subtype.val he))
    have heq : (G.induce (H : Set V)).dist x' y' = 1 := by
      unfold weight treeNumber at hw
      omega
    exact (dist_eq_one_iff_adj (G := G.induce (H : Set V))).mp heq
  · intro hcl
    have hf := (forest_value_one_iff H H hc (component_nonempty hH)
      (Finset.Subset.refl H)).mpr ⟨hcl, rfl⟩
    have hb := component_attachment H H hc (component_nonempty hH) (Finset.Subset.refl H)
    have hp := shortfall_weight_pos s hH
    rw [hf] at hb
    omega

/-- Every Type-2 interval missing a weight-three component has one common
clique, deficit two, and net minus one. -/
theorem weight_three_missing_interval_type (s : Setup G) (H : Finset V)
    (hH : H ∈ s.Hs) (hw : weight G H = 3) (t : ℕ × ℕ) (ht : s.type2 t)
    (hmiss : H ∉ s.intervalSupport t) :
    ∃ K, K ∈ s.Hs ∧ Clique G K ∧ weight G K = 1 ∧
      s.intervalSupport t = {K} ∧ s.commonAt t = {K} ∧
      (∀ x ∈ s.portals t, s.support x = {K}) ∧ s.deficit t = 2 ∧ s.net t = -1 := by
  obtain ⟨w, u, R, hR⟩ := shortfall_shortest s t ht
  have hp : s.portals t = {w, u} := by simp [Setup.portals, hR.1.1, hR.1.2]
  have hwP : w ∈ s.portals t := by simp [hp]
  have hA : s.intervalSupport t ⊆ s.Hs := by
    intro K hK
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hK
    exact (Finset.mem_filter.mp hx).1
  have hn : (s.intervalSupport t).Nonempty := by
    obtain ⟨K, hK⟩ := shortfall_support_nonempty s t ht.1 w hwP
    exact ⟨K, Finset.mem_biUnion.mpr ⟨w, hwP, hK⟩⟩
  obtain ⟨K, hI, hKwt⟩ := shortfall_support_weight_one s _ hA hn
    (weight_three_missing_interval_weight s H hH hw t ht hmiss)
  have hK : K ∈ s.Hs := hA (by rw [hI]; simp)
  have hcl := (shortfall_weight_one_iff_clique s K hK).mp hKwt
  have hs : ∀ x ∈ s.portals t, s.support x = {K} := by
    intro x hx
    have hsub : s.support x ⊆ {K} := by
      rw [← hI]
      exact fun L hL => Finset.mem_biUnion.mpr ⟨x, hx, hL⟩
    obtain ⟨L, hL⟩ := shortfall_support_nonempty s t ht.1 x hx
    have he : L = K := Finset.mem_singleton.mp (hsub hL)
    exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (he ▸ hL))
  have hcommon : s.commonAt t = {K} := by
    ext L
    simp only [Setup.commonAt, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hh⟩
      have hm := hh w hwP
      simpa [hs w hwP] using hm
    · intro he
      subst L
      exact ⟨hK, fun x hx => by rw [hs x hx]; simp⟩
  have hEq : K ∈ s.equalityComponents := Finset.mem_filter.mpr
    ⟨hK, (clique_one_block s K hK hcl).trans hKwt.symm⟩
  refine ⟨K, hK, hcl, hKwt, hI, hcommon, hs, ?_, ?_⟩
  · simp [Setup.deficit, hI, Setup.wt, hKwt]
  · simp [Setup.net, Setup.deficit, hI, hcommon, hEq, Setup.wt, hKwt]

/-- Missing-anchor intervals have no residual hits. Their common proper
mask provides two forest vertices, contradicting the four-tree bound. -/
theorem weight_three_missing_interval_no_hits (s : Setup G) (H D : Finset V)
    (hH : H ∈ s.Hs) (hw : weight G H = 3) (hD : s.ResidualComponent D)
    (t : ℕ × ℕ) (ht : s.type2 t) (hmiss : H ∉ s.intervalSupport t) :
    ∀ x ∈ s.portals t, mask G D x = ∅ := by
  obtain ⟨K, hK, _, _, _, _, hs, _, _⟩ :=
    weight_three_missing_interval_type s H hH hw t ht hmiss
  obtain ⟨w, u, R, hR⟩ := shortfall_shortest s t ht
  have hp : s.portals t = {w, u} := by simp [Setup.portals, hR.1.1, hR.1.2]
  have hwP : w ∈ s.portals t := by simp [hp]
  have huP : u ∈ s.portals t := by simp [hp]
  have hb := shortfall_common_attachment_two s t ht w u hR.1 K
    (by rw [hs w hwP]; simp) (by rw [hs u huP]; simp)
  intro x hx
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro hit
  have hlo : 2 ≤ s.F x := by
    have hwle : attachment G K w ≤ s.F w :=
      Finset.single_le_sum (f := fun L => attachment G L w) (fun _ _ => Nat.zero_le _) hK
    have hule : attachment G K u ≤ s.F u :=
      Finset.single_le_sum (f := fun L => attachment G L u) (fun _ _ => Nat.zero_le _) hK
    rw [hp] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    · have he := Finset.mem_singleton.mp hx
      subst x
      omega
  have hhi := weight_three_hit_root_forest s H D hH hw hD x
    (Finset.mem_biUnion.mpr ⟨t, ht.1, hx⟩) (shortfall_portal_outside s ht.1 hx)
    (fun hh => hmiss (Finset.mem_biUnion.mpr ⟨x, hx, hh⟩)) hit
  omega

/-- The weight-three anchor is met by every saturated singleton. -/
theorem weight_three_saturated_meets (s : Setup G) (H : Finset V)
    (hH : H ∈ s.Hs) (hw : weight G H = 3) (x : V) (hx : x ∈ s.saturated) :
    H ∈ s.support x := by
  obtain ⟨_, ⟨t, ht, hxt⟩, hwt⟩ := Finset.mem_filter.mp hx
  apply weight_three_root_meets s H hH hw x (shortfall_portal_outside s ht.1 hxt)
  have hf := shortfall_support_le_F s x
  omega

/-- Every nonsaturated singleton has support weight one, two, or three. -/
theorem shortfall_low_singleton_weight (s : Setup G) (t : ℕ × ℕ) (ht : t ∈ s.B₁) :
    1 ≤ s.wt (s.intervalSupport t) ∧ s.wt (s.intervalSupport t) ≤ 3 := by
  obtain ⟨_, ht1, hnot⟩ := Finset.mem_filter.mp ht
  obtain ⟨x, _, hp, hsup⟩ := shortfall_singleton s t ht1
  have hx : x ∈ s.portals t := by rw [hp]; simp
  obtain ⟨K, hK⟩ := shortfall_support_nonempty s t ht1.1 x hx
  have hpos := shortfall_weight_pos s (Finset.mem_filter.mp hK).1
  have hk : weight G K ≤ s.wt (s.support x) :=
    Finset.single_le_sum (f := weight G) (fun _ _ => Nat.zero_le _) hK
  have hf := shortfall_support_le_F s x
  have hb := root_budget s x (shortfall_portal_outside s ht1.1 hx)
  rw [hsup] at hnot ⊢
  omega

/-- Among B₁ singletons, precisely the full ones meet the anchor. -/
theorem weight_three_singleton_meets_iff (s : Setup G) (H : Finset V)
    (hH : H ∈ s.Hs) (hw : weight G H = 3) (t : ℕ × ℕ) (ht : t ∈ s.B₁) :
    H ∈ s.intervalSupport t ↔ s.wt (s.intervalSupport t) = 3 := by
  obtain ⟨x, _, hp, hsup⟩ := shortfall_singleton s t (Finset.mem_filter.mp ht).2.1
  have hx : x ∈ s.portals t := by rw [hp]; simp
  constructor
  · intro hh
    have hb := (shortfall_low_singleton_weight s t ht).2
    have hlo : weight G H ≤ s.wt (s.intervalSupport t) :=
      Finset.single_le_sum (f := weight G) (fun _ _ => Nat.zero_le _) hh
    omega
  · intro hh
    rw [hsup] at hh ⊢
    rw [weight_three_full_root_support s H hH hw x
      (shortfall_portal_outside s (Finset.mem_filter.mp ht).2.1.1 hx) hh]
    simp

/-- An anchor occurrence is common, and every common occurrence is an
anchor occurrence. This identifies the c count without choosing portal order. -/
theorem weight_three_common_iff (s : Setup G) (H : Finset V)
    (hw : weight G H = 3) (t : ℕ × ℕ) (ht : s.type2 t) :
    H ∈ s.commonAt t ↔ H ∈ s.intervalSupport t := by
  obtain ⟨w, u, R, hR⟩ := shortfall_shortest s t ht
  have hwP : w ∈ s.portals t := by simp [Setup.portals, hR.1.1, hR.1.2]
  constructor
  · intro hh
    exact Finset.mem_biUnion.mpr ⟨w, hwP, (Finset.mem_filter.mp hh).2 w hwP⟩
  · intro hh
    have hs := (weight_three_interval_support s H hw t ht hh).2
    have hHw : H ∈ s.support w := by rw [hs w hwP]; simp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hHw).1,
      fun x hx => by rw [hs x hx]; simp⟩

/-- Exact anchor incidence: a + f + c intervals, with c additional portals. -/
theorem weight_three_incidence_counts (s : Setup G) (H : Finset V)
    (hH : H ∈ s.Hs) (hw : weight G H = 3) :
    s.incidence H = (s.saturated.card : ℤ) +
      ((s.B₁.filter fun t => s.wt (s.intervalSupport t) = 3).card : ℤ) +
      ((s.B₂.filter fun t => H ∈ s.intervalSupport t).card : ℤ) ∧
    s.portalIncidence H = s.saturated.card +
      (s.B₁.filter fun t => s.wt (s.intervalSupport t) = 3).card +
      2 * (s.B₂.filter fun t => H ∈ s.intervalSupport t).card := by
  have hc : s.commonCount H =
      (s.B₂.filter fun t => H ∈ s.intervalSupport t).card := by
    unfold Setup.commonCount
    congr 1
    apply Finset.filter_congr
    intro t ht
    exact weight_three_common_iff s H hw t (Finset.mem_filter.mp ht).2
  have hi := interval_sum_partition s
    (fun A => if H ∈ A then (1 : ℤ) else 0)
  have hs : (∑ x ∈ s.saturated, if H ∈ s.support x then (1 : ℤ) else 0) =
      s.saturated.card := by
    rw [Finset.sum_congr rfl (fun x hx => if_pos (weight_three_saturated_meets s H hH hw x hx))]
    simp
  have hf : (∑ t ∈ s.B₁, if H ∈ s.intervalSupport t then (1 : ℤ) else 0) =
      (s.B₁.filter fun t => s.wt (s.intervalSupport t) = 3).card := by
    have he : ∀ t ∈ s.B₁,
        (if H ∈ s.intervalSupport t then (1 : ℤ) else 0) =
          if s.wt (s.intervalSupport t) = 3 then 1 else 0 := by
      intro t ht
      simp only [weight_three_singleton_meets_iff s H hH hw t ht]
    rw [Finset.sum_congr rfl he]
    simp
  rw [hs, hf] at hi
  simp only [Finset.sum_boole] at hi
  have hi' := incidence_eq_interval_count s H hH
  have hn : s.incidence H = (s.saturated.card : ℤ) +
      ((s.B₁.filter fun t => s.wt (s.intervalSupport t) = 3).card : ℤ) +
      ((s.B₂.filter fun t => H ∈ s.intervalSupport t).card : ℤ) := by
    rw [hi']
    exact hi
  refine ⟨hn, ?_⟩
  unfold Setup.incidence at hn
  rw [hc] at hn
  omega

/-- The anchor boundary supplies the first of the two numerical inequalities
in the weight-three exclusion. -/
theorem weight_three_boundary_count (s : Setup G) (H : Finset V)
    (hH : H ∈ s.Hs) (hw : weight G H = 3) :
    3 ≤ s.saturated.card +
      (s.B₁.filter fun t => s.wt (s.intervalSupport t) = 3).card +
      2 * (s.B₂.filter fun t => H ∈ s.intervalSupport t).card := by
  rw [← (weight_three_incidence_counts s H hH hw).2]
  exact portal_incidence_lower s H hH

/-- In the weight-three case each Type-2 deficit pays all equality credits
off the anchor. This is the local form of the net accounting used below. -/
theorem weight_three_off_credit_le_deficit (s : Setup G) (H : Finset V)
    (hH : H ∈ s.Hs) (hw : weight G H = 3) (t : ℕ × ℕ) (ht : s.type2 t) :
    (s.wt ((s.commonAt t ∩ s.equalityComponents) \ {H}) : ℤ) ≤ s.deficit t := by
  by_cases hm : H ∈ s.intervalSupport t
  · have he : (s.commonAt t ∩ s.equalityComponents) \ {H} = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro K hK
      obtain ⟨hK, hn⟩ := Finset.mem_sdiff.mp hK
      obtain ⟨w, u, R, hR⟩ := shortfall_shortest s t ht
      have hwP : w ∈ s.portals t := by simp [Setup.portals, hR.1.1, hR.1.2]
      have hKw := (Finset.mem_filter.mp (Finset.mem_inter.mp hK).1).2 w hwP
      have hs := (weight_three_interval_support s H hw t ht hm).2 w hwP
      exact hn (hs ▸ hKw)
    rw [he]
    simpa [Setup.wt] using (interval_budget s t ht).2.1
  · obtain ⟨K, _, _, hwt, _, hc, _, hd, _⟩ :=
      weight_three_missing_interval_type s H hH hw t ht hm
    have hsub : (s.commonAt t ∩ s.equalityComponents) \ {H} ⊆ {K} := by
      rw [← hc]
      exact Finset.sdiff_subset.trans Finset.inter_subset_left
    have hh := Finset.sum_le_sum_of_subset (f := weight G) hsub
    have hb : s.wt ((s.commonAt t ∩ s.equalityComponents) \ {H}) ≤ 1 := by
      simpa [Setup.wt, hwt] using hh
    rw [hd]
    omega

/-- Weight-one singletons each cost two units; all other B₁ deficits are
nonnegative. -/
theorem shortfall_weight_one_deficit_sum (s : Setup G) :
    2 * ((s.B₁.filter fun t => s.wt (s.intervalSupport t) = 1).card : ℤ) ≤
      ∑ t ∈ s.B₁, s.lowDeficit t := by
  have hh : (∑ t ∈ s.B₁, if s.wt (s.intervalSupport t) = 1 then (2 : ℤ) else 0) ≤
      ∑ t ∈ s.B₁, s.lowDeficit t := by
    apply Finset.sum_le_sum
    intro t ht
    have hb := shortfall_low_singleton_weight s t ht
    unfold Setup.lowDeficit
    split_ifs <;> omega
  have he : (∑ t ∈ s.B₁, if s.wt (s.intervalSupport t) = 1 then (2 : ℤ) else 0) =
      2 * ((s.B₁.filter fun t => s.wt (s.intervalSupport t) = 1).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  rwa [he] at hh

/-- GEN-ID with the anchor retained and all other components paid for by
their common equality credits gives the weight-three accounting inequality. -/
theorem weight_three_accounting (s : Setup G)
    (hb : ∀ K ∈ s.Hs, s.b K ≤ weight G K) (H : Finset V)
    (hH : H ∈ s.Hs) (hw : weight G H = 3) :
    2 * s.saturated.card +
      3 * (s.B₁.filter fun t => s.wt (s.intervalSupport t) = 3).card +
      3 * (s.B₂.filter fun t => H ∈ s.intervalSupport t).card +
      2 * (s.B₁.filter fun t => s.wt (s.intervalSupport t) = 1).card ≤ 6 := by
  have hoff := off_support_surplus s hb {H}
  have hsum := Finset.sum_erase_add s.Hs s.phi hH
  have he : s.Hs \ {H} = s.Hs.erase H := by ext K; simp; tauto
  rw [he] at hoff
  have hi := (incidence_identity s).2
  have hcount := (weight_three_incidence_counts s H hH hw).1
  have hphi : s.phi H = 3 * s.incidence H - 3 * s.b H := by
    simp only [Setup.phi, hw, Nat.cast_ofNat]
  have hlow := shortfall_weight_one_deficit_sum s
  have hcost := Finset.sum_le_sum (s := s.B₂) (fun t ht =>
    weight_three_off_credit_le_deficit s H hH hw t (Finset.mem_filter.mp ht).2)
  have hbound := hb H hH
  unfold Setup.Dlow at hi
  rw [hw] at hbound
  omega

/-- A residual cover cycle lies in a residual component. This local
existence lemma avoids an import from the later endgame file. -/
theorem shortfall_residual_exists (s : Setup G) : ∃ D, s.ResidualComponent D := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ s.residual
  have hcv := s.cover.cycles_valid c hc
  have hd := setup_cycle_disjoint s hc
  have hS : s.Sall ⊆ s.W := by
    intro x hx
    obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_sdiff.mp (shortfall_interval_subset s t ht
      (shortfall_portal_mem s t hx))).1
  have hsub : c.toFinset ⊆ Finset.univ \ (s.P ∪ s.Sall) := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact Finset.disjoint_left.mp hd (endSet_subset hm) hx
    · exact Finset.disjoint_left.mp hd (hS hm) hx
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hcv.2.1.1
  have hxc : x ∈ c.toFinset := List.mem_toFinset.mpr hx
  obtain ⟨D, hD, hxD⟩ := component_cover _ x (hsub hxc)
  refine ⟨D, hD, c, hc, ?_⟩
  exact component_subset_of_meets hD (shortfall_path_connected hcv.2.1) hsub
    ⟨x, Finset.mem_inter.mpr ⟨hxc, hxD⟩⟩

/-- A nonempty set with a vertex beyond its closed neighbourhood has
boundary size at least three in a Setup. -/
theorem shortfall_boundary_three (s : Setup G) (S : Finset V) (hn : S.Nonempty)
    (hz : ∃ z, z ∉ S ∧ z ∉ boundary G S) : 3 ≤ (boundary G S).card := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨z, hzS, hzB⟩ := hz
  have hxB : x ∉ boundary G S := fun h => (Finset.mem_filter.mp h).2.1 hx
  have hcut : ¬ (G.induce ((boundary G S : Set V)ᶜ)).Connected := by
    intro hconn
    let x' : {x : V // x ∉ boundary G S} := ⟨x, hxB⟩
    let z' : {x : V // x ∉ boundary G S} := ⟨z, hzB⟩
    have hr := hconn.preconnected x' z'
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have closed : ∀ y : {x : V // x ∉ boundary G S},
        Relation.ReflTransGen (G.induce ((boundary G S : Set V)ᶜ)).Adj x' y → y.val ∈ S := by
      intro y hr
      induction hr with
      | refl => exact hx
      | @tail a b hr he ih =>
        by_contra hn
        exact b.property (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hn, a.val, ih, he.symm⟩)
    exact hzS (closed z' hr)
  have hk : vertexConnectivity G ≤ (boundary G S).card := by
    unfold vertexConnectivity
    split_ifs
    · exact Nat.zero_le _
    · exact csInf_le' ⟨boundary G S, rfl, Or.inl hcut⟩
  rwa [s.bad.2.1] at hk

/-- The residual boundary is exactly the set of hitting portals, and it
contains at least three vertices. -/
theorem shortfall_residual_boundary (s : Setup G) (D : Finset V)
    (hD : s.ResidualComponent D) :
    boundary G D = s.Sall.filter (fun x => (mask G D x).Nonempty) ∧
      3 ≤ (boundary G D).card := by
  have hd := (Finset.mem_filter.mp hD.1).2
  have hb : boundary G D ⊆ s.Sall := by
    intro x hx
    obtain ⟨_, hxD, d, hdD, hxd⟩ := Finset.mem_filter.mp hx
    have hf := shortfall_residual_free s D hD d hdD
    have hxP : x ∉ s.P := by
      intro hh
      have hm : x ∈ mask G s.P d := Finset.mem_filter.mpr ⟨hh, hxd.symm⟩
      rw [hf.2] at hm
      exact Finset.notMem_empty _ hm
    by_contra hxS
    exact hxD (hd.2.2 d hdD x (by simp [hxP, hxS]) hxd.symm)
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨_, _, d, hdD, hxd⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hb hx, d, Finset.mem_filter.mpr ⟨hdD, hxd⟩⟩
    · intro hx
      obtain ⟨hxS, d, hdmask⟩ := Finset.mem_filter.mp hx
      obtain ⟨hdD, hxd⟩ := Finset.mem_filter.mp hdmask
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hxD => (shortfall_residual_free s D hD x hxD).1
          (Finset.mem_union_right _ hxS), d, hdD, hxd⟩
  · let z := s.Q₀.head s.cover.path_valid.1
    have hzP : z ∈ s.P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      s.Q₀, Closure.base, Or.inl (List.head?_eq_some_head _)⟩
    apply shortfall_boundary_three s D (component_nonempty hD.1)
    refine ⟨z, ?_, ?_⟩
    · intro hzD
      exact (shortfall_residual_free s D hD z hzD).1 (Finset.mem_union_left _ hzP)
    · intro hzB
      obtain ⟨_, _, d, hdD, hzd⟩ := Finset.mem_filter.mp hzB
      have hm : z ∈ mask G s.P d := Finset.mem_filter.mpr ⟨hzP, hzd.symm⟩
      rw [(shortfall_residual_free s D hD d hdD).2] at hm
      exact Finset.notMem_empty _ hm

/-- Partition any function on portals by saturated singleton roots, other
singletons, and Type-2 intervals. -/
theorem shortfall_portal_sum_partition (s : Setup G) (f : V → ℕ) :
    (∑ x ∈ s.Sall, f x) = (∑ x ∈ s.saturated, f x) +
      (∑ t ∈ s.B₁, ∑ x ∈ s.portals t, f x) +
      ∑ t ∈ s.B₂, ∑ x ∈ s.portals t, f x := by
  have hs : (∑ x ∈ s.saturated, f x) =
      ∑ t ∈ s.intervals, if s.type1 t ∧ s.wt (s.intervalSupport t) = 4
        then ∑ x ∈ s.portals t, f x else 0 := by
    rw [shortfall_saturated_union, Finset.sum_biUnion]
    · rw [← Finset.sum_filter]
    · intro t ht u hu hne
      exact shortfall_portals_disjoint s t (Finset.mem_filter.mp ht).1
        u (Finset.mem_filter.mp hu).1 hne
  rw [hs, Setup.Sall, Finset.sum_biUnion]
  · simp only [Setup.B₁, Setup.B₂, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have hl := (shortfall_interval_length s t ht).2
    by_cases he : (s.interval t).length = 1
    · have ht1 : s.type1 t := ⟨ht, he⟩
      have ht2 : ¬ s.type2 t := by intro h; have := h.2; omega
      by_cases hw : s.wt (s.intervalSupport t) = 4 <;> simp [ht1, ht2, hw]
    · have ht1 : ¬ s.type1 t := fun h => he h.2
      have ht2 : s.type2 t := ⟨ht, by omega⟩
      simp [ht1, ht2]
  · intro t ht u hu hne
    exact shortfall_portals_disjoint s t ht u hu hne

/-- The residual boundary has capacity at most f + c + l in the
weight-three case. All contributing sets are the actual portal sets. -/
theorem weight_three_residual_hit_count (s : Setup G) (H D : Finset V)
    (hH : H ∈ s.Hs) (hw : weight G H = 3) (hD : s.ResidualComponent D) :
    3 ≤ (s.B₁.filter fun t => s.wt (s.intervalSupport t) = 3).card +
      (s.B₂.filter fun t => H ∈ s.intervalSupport t).card +
      (s.B₁.filter fun t => s.wt (s.intervalSupport t) = 1).card := by
  let hit : V → ℕ := fun x => if (mask G D x).Nonempty then 1 else 0
  have hsat : (∑ x ∈ s.saturated, hit x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply if_neg
    intro hm
    obtain ⟨hxS, ⟨t, ht, hxt⟩, hwt⟩ := Finset.mem_filter.mp hx
    have hxP := shortfall_portal_outside s ht.1 hxt
    have hf := shortfall_support_le_F s x
    obtain ⟨d, hd⟩ := hm
    obtain ⟨hdD, hxd⟩ := Finset.mem_filter.mp hd
    obtain ⟨T, hT, hc, _⟩ := shortfall_residual_root_tree s D hD x d hxS hxP hdD hxd
    have hh := (card_le_largestInducedTreeSize hT).trans s.bad.2.2.1
    omega
  have hsingle : (∑ t ∈ s.B₁, ∑ x ∈ s.portals t, hit x) ≤
      (s.B₁.filter fun t => s.wt (s.intervalSupport t) = 3).card +
      (s.B₁.filter fun t => s.wt (s.intervalSupport t) = 1).card := by
    have hh : (∑ t ∈ s.B₁, ∑ x ∈ s.portals t, hit x) ≤
        ∑ t ∈ s.B₁, ((if s.wt (s.intervalSupport t) = 3 then 1 else 0) +
          (if s.wt (s.intervalSupport t) = 1 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨x, _, hp, hsup⟩ := shortfall_singleton s t (Finset.mem_filter.mp ht).2.1
      have hx : x ∈ s.portals t := by rw [hp]; simp
      rw [hp, Finset.sum_singleton]
      by_cases hm : (mask G D x).Nonempty
      · have hwt : s.wt (s.intervalSupport t) = 3 ∨
            s.wt (s.intervalSupport t) = 1 := by
          by_cases he : s.wt (s.intervalSupport t) = 3
          · exact Or.inl he
          · have hmiss : H ∉ s.support x := by
              rw [← hsup]
              exact fun hh => he ((weight_three_singleton_meets_iff s H hH hw t ht).mp hh)
            have hf := weight_three_hit_root_forest s H D hH hw hD x
              (Finset.mem_biUnion.mpr ⟨t, (Finset.mem_filter.mp ht).1, hx⟩)
              (shortfall_portal_outside s (Finset.mem_filter.mp ht).1 hx) hmiss hm
            have hle := shortfall_support_le_F s x
            have hlo := (shortfall_low_singleton_weight s t ht).1
            rw [hsup] at hlo ⊢
            exact Or.inr (by omega)
        rcases hwt with hwt | hwt <;> simp [hit, hm, hwt]
      · simp [hit, hm]
    simpa [Finset.sum_add_distrib] using hh
  have hpair : (∑ t ∈ s.B₂, ∑ x ∈ s.portals t, hit x) ≤
      (s.B₂.filter fun t => H ∈ s.intervalSupport t).card := by
    have hh : (∑ t ∈ s.B₂, ∑ x ∈ s.portals t, hit x) ≤
        ∑ t ∈ s.B₂, if H ∈ s.intervalSupport t then 1 else 0 := by
      apply Finset.sum_le_sum
      intro t ht
      have ht2 := (Finset.mem_filter.mp ht).2
      by_cases hm : H ∈ s.intervalSupport t
      · simpa [hit, hm] using weight_three_interval_hit_count s H D hw hD t ht2 hm
      · have hn := weight_three_missing_interval_no_hits s H D hH hw hD t ht2 hm
        simp only [if_neg hm, Nat.le_zero]
        apply Finset.sum_eq_zero
        intro x hx
        simp [hit, hn x hx]
    simpa using hh
  have hpart := shortfall_portal_sum_partition s hit
  rw [hsat] at hpart
  have hbd := shortfall_residual_boundary s D hD
  have hsum : (∑ x ∈ s.Sall, hit x) = (boundary G D).card := by
    rw [hbd.1]
    simp [hit]
  rw [hsum] at hpart
  omega

/-- Complete weight-three exclusion, in the paper's order: explicit trees,
anchor incidences, residual hits, then the accounting contradiction. -/
theorem shortfall_weights_le_two (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) :
    ∀ H ∈ s.Hs, weight G H ≤ 2 := by
  intro H hH
  have hbound := shortfall_weight_le_three s H
  by_contra hn
  have hw : weight G H = 3 := by omega
  obtain ⟨D, hD⟩ := shortfall_residual_exists s
  exact ShortfallCases.weight_three_impossible s.saturated.card
    (s.B₁.filter fun t => s.wt (s.intervalSupport t) = 3).card
    (s.B₂.filter fun t => H ∈ s.intervalSupport t).card
    (s.B₁.filter fun t => s.wt (s.intervalSupport t) = 1).card
    (weight_three_boundary_count s H hH hw)
    (weight_three_residual_hit_count s H D hH hw hD)
    (weight_three_accounting s hb H hH hw)

/-- Counts in the six-type table; common noncliques are split according to
whether they are equality components. -/
structure ShortfallCounts where
  e : ℕ
  o : ℕ
  c : ℕ
  h₀ : ℕ
  k₀ : ℕ
  h₁ : ℕ
  k₁ : ℕ

noncomputable def shortfallCounts (s : Setup G) (w u : V) : ShortfallCounts where
  e := (((s.common w u).filter fun H => ¬ Clique G H) ∩ s.equalityComponents).card
  o := (((s.common w u).filter fun H => ¬ Clique G H) \ s.equalityComponents).card
  c := ((s.common w u).filter (Clique G)).card
  h₀ := ((s.exclusive w u).filter fun H => ¬ Clique G H).card
  k₀ := ((s.exclusive w u).filter (Clique G)).card
  h₁ := ((s.exclusive u w).filter fun H => ¬ Clique G H).card
  k₁ := ((s.exclusive u w).filter (Clique G)).card

/-- With weight three excluded, noncliques have weight two. -/
theorem shortfall_nonclique_weight (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (H : Finset V)
    (hH : H ∈ s.Hs) (hn : ¬ Clique G H) : weight G H = 2 := by
  have hp := shortfall_weight_pos s hH
  have hle := shortfall_weights_le_two s hb H hH
  have hne : weight G H ≠ 1 := fun hh =>
    hn ((shortfall_weight_one_iff_clique s H hH).mp hh)
  omega

/-- Weight is the weighted count of noncliques and cliques. -/
theorem shortfall_weight_count (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (A : Finset (Finset V)) (hA : A ⊆ s.Hs) :
    s.wt A = 2 * (A.filter fun H => ¬ Clique G H).card +
      (A.filter (Clique G)).card := by
  have point : ∀ H ∈ A, weight G H =
      (if ¬ Clique G H then 2 else 0) + (if Clique G H then 1 else 0) := by
    intro H hH
    by_cases hc : Clique G H
    · simp [hc, (shortfall_weight_one_iff_clique s H (hA hH)).mpr hc]
    · simp [hc, shortfall_nonclique_weight s hb H (hA hH) hc]
  unfold Setup.wt
  rw [Finset.sum_congr rfl point, Finset.sum_add_distrib, ← Finset.sum_filter]
  simp [mul_comm]

/-- Disjoint portal masks give the combined forest budget for one common
component, including the stronger clique contribution of four. -/
theorem shortfall_common_forest_boost (s : Setup G) (t : ℕ × ℕ) (ht : s.type2 t)
    (w u : V) (he : Ends (s.interval t) w u) (H : Finset V)
    (hHw : H ∈ s.support w) (hHu : H ∈ s.support u) :
    2 * weight G H + 1 ≤ attachment G H w + attachment G H u ∧
      (Clique G H → 4 ≤ attachment G H w + attachment G H u) := by
  obtain ⟨hH, hmW⟩ := Finset.mem_filter.mp hHw
  have hmU := (Finset.mem_filter.mp hHu).2
  have hHP := (Finset.mem_filter.mp hH).2.1
  have hd := (interval_rigidity s).2.2.1 t ht w u he
  have hdm : Disjoint (mask G H w) (mask G H u) := hd.mono
    (fun v hv => Finset.mem_filter.mpr ⟨hHP (Finset.mem_filter.mp hv).1,
      (Finset.mem_filter.mp hv).2⟩)
    (fun v hv => Finset.mem_filter.mpr ⟨hHP (Finset.mem_filter.mp hv).1,
      (Finset.mem_filter.mp hv).2⟩)
  have hcard : 2 ≤ H.card := by
    obtain ⟨v, hv⟩ := hmW
    obtain ⟨z, hz⟩ := hmU
    have hne : v ≠ z := fun he => Finset.disjoint_left.mp hdm (he ▸ hv) hz
    have hh := Finset.card_le_card (show {v, z} ⊆ H from
      Finset.insert_subset (Finset.mem_filter.mp hv).1
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hz).1))
    simpa [hne] using hh
  exact disjoint_mask_boost H (mask G H w) (mask G H u)
    (Finset.mem_filter.mp hH).2.2.1 hcard
    (treeNumber_le_of_bound (fun T _ hT =>
      (card_le_largestInducedTreeSize hT).trans s.bad.2.2.1))
    hmW hmU (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdm

/-- Split any component sum over a portal support into exclusive and common
parts. This keeps the combined forest count separate from the table arithmetic. -/
theorem shortfall_support_sum_split (s : Setup G) (w u : V) (f : Finset V → ℕ) :
    (∑ H ∈ s.exclusive w u, f H) + (∑ H ∈ s.common w u, f H) =
      ∑ H ∈ s.support w, f H := by
  unfold Setup.exclusive Setup.common
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]

/-- The combined forest contribution of all common and exclusive components
cannot exceed the sum of the two portal budgets. -/
theorem shortfall_combined_forest_count (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (t : ℕ × ℕ) (ht : s.type2 t)
    (w u : V) (he : Ends (s.interval t) w u) :
    let n := shortfallCounts s w u
    5 * (n.e + n.o) + 4 * n.c + 2 * (n.h₀ + n.h₁) + n.k₀ + n.k₁ ≤ 8 := by
  let C := s.common w u
  let A := s.exclusive w u
  let B := s.exclusive u w
  have hCs : C ⊆ s.Hs := Finset.inter_subset_left.trans (Finset.filter_subset _ _)
  have hAs : A ⊆ s.Hs := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hBs : B ⊆ s.Hs := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hc : 5 * (C.filter fun H => ¬ Clique G H).card + 4 * (C.filter (Clique G)).card ≤
      ∑ H ∈ C, (attachment G H w + attachment G H u) := by
    have hh : (∑ H ∈ C, ((if ¬ Clique G H then 5 else 0) +
        (if Clique G H then 4 else 0))) ≤
        ∑ H ∈ C, (attachment G H w + attachment G H u) := by
      apply Finset.sum_le_sum
      intro H hH
      have hm := Finset.mem_inter.mp hH
      have hh := shortfall_common_forest_boost s t ht w u he H hm.1 hm.2
      by_cases hcl : Clique G H
      · simpa [hcl] using hh.2 hcl
      · have hwt := shortfall_nonclique_weight s hb H (hCs hH) hcl
        simpa [hcl, hwt] using hh.1
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hh
    simpa [mul_comm] using hh
  have ha : s.wt A ≤ ∑ H ∈ A, attachment G H w := by
    apply Finset.sum_le_sum
    intro H hH
    have hm := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hH).1).2
    exact component_attachment H _ (Finset.mem_filter.mp (hAs hH)).2.2.1 hm
      (Finset.filter_subset _ _)
  have hb' : s.wt B ≤ ∑ H ∈ B, attachment G H u := by
    apply Finset.sum_le_sum
    intro H hH
    have hm := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hH).1).2
    exact component_attachment H _ (Finset.mem_filter.mp (hBs hH)).2.2.1 hm
      (Finset.filter_subset _ _)
  have hw := shortfall_support_sum_split s w u (fun H => attachment G H w)
  have hu := shortfall_support_sum_split s u w (fun H => attachment G H u)
  have hsym : s.common u w = C := by simp [C, Setup.common, Finset.inter_comm]
  rw [hsym] at hu
  have hwle : (∑ H ∈ s.support w, attachment G H w) ≤ s.F w :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hule : (∑ H ∈ s.support u, attachment G H u) ≤ s.F u :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hbud := portal_budgets s t ht w u he
  have hwa := shortfall_weight_count s hb A hAs
  have hwb := shortfall_weight_count s hb B hBs
  have hsplit := Finset.card_inter_add_card_sdiff (C.filter fun H => ¬ Clique G H)
    s.equalityComponents
  rw [Finset.sum_add_distrib] at hc
  dsimp only [shortfallCounts]
  change 5 * (((C.filter fun H => ¬ Clique G H) ∩ s.equalityComponents).card +
    ((C.filter fun H => ¬ Clique G H) \ s.equalityComponents).card) +
    4 * (C.filter (Clique G)).card + 2 * ((A.filter fun H => ¬ Clique G H).card +
    (B.filter fun H => ¬ Clique G H).card) + (A.filter (Clique G)).card +
    (B.filter (Clique G)).card ≤ 8
  change (∑ H ∈ A, attachment G H w) + (∑ H ∈ C, attachment G H w) = _ at hw
  change (∑ H ∈ B, attachment G H u) + (∑ H ∈ C, attachment G H u) = _ at hu
  omega

/-- Translate the graph supports and equality credits into the seven
finite counts used by the positive-type classification. -/
theorem shortfall_count_weights (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (t : ℕ × ℕ) (ht : s.type2 t)
    (w u : V) (he : Ends (s.interval t) w u) :
    let n := shortfallCounts s w u
    s.wt (s.common w u) = 2 * (n.e + n.o) + n.c ∧
    s.wt (s.exclusive w u) = 2 * n.h₀ + n.k₀ ∧
    s.wt (s.exclusive u w) = 2 * n.h₁ + n.k₁ ∧
    s.wt (s.intervalSupport t) =
      2 * (n.e + n.o + n.h₀ + n.h₁) + n.c + n.k₀ + n.k₁ ∧
    s.wt (s.commonAt t ∩ s.equalityComponents) = 2 * n.e + n.c := by
  let C := s.common w u
  let A := s.exclusive w u
  let B := s.exclusive u w
  have hCs : C ⊆ s.Hs := Finset.inter_subset_left.trans (Finset.filter_subset _ _)
  have hAs : A ⊆ s.Hs := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hBs : B ⊆ s.Hs := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hc := shortfall_weight_count s hb C hCs
  have ha := shortfall_weight_count s hb A hAs
  have hb' := shortfall_weight_count s hb B hBs
  have hsplit := Finset.card_inter_add_card_sdiff (C.filter fun H => ¬ Clique G H)
    s.equalityComponents
  obtain ⟨hp, _, _, _, hsup⟩ := shortfall_portal_data s t ht w u he
  have hcommon : s.commonAt t = C := by
    ext H
    simp only [Setup.commonAt, Finset.mem_filter, hp, Finset.mem_insert,
      Finset.mem_singleton, C, Setup.common, Finset.mem_inter]
    constructor
    · rintro ⟨_, hh⟩
      exact ⟨hh w (Or.inl rfl), hh u (Or.inr rfl)⟩
    · rintro ⟨hw, hu⟩
      refine ⟨(Finset.mem_filter.mp hw).1, ?_⟩
      intro x hx
      rcases hx with rfl | rfl
      · exact hw
      · exact hu
  have heqC : (C ∩ s.equalityComponents).filter (Clique G) = C.filter (Clique G) := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · tauto
    · rintro ⟨hHC, hcl⟩
      have hwt := (shortfall_weight_one_iff_clique s H (hCs hHC)).mpr hcl
      have hEq : H ∈ s.equalityComponents := Finset.mem_filter.mpr
        ⟨hCs hHC, (clique_one_block s H (hCs hHC) hcl).trans hwt.symm⟩
      exact ⟨⟨hHC, hEq⟩, hcl⟩
  have heqN : (C ∩ s.equalityComponents).filter (fun H => ¬ Clique G H) =
      (C.filter fun H => ¬ Clique G H) ∩ s.equalityComponents := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  have hcredit := shortfall_weight_count s hb (C ∩ s.equalityComponents)
    (Finset.inter_subset_left.trans hCs)
  rw [heqC, heqN] at hcredit
  have hset : s.exclusive w u ∪ s.support u = s.support w ∪ s.support u := by
    ext H
    simp only [Setup.exclusive, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdis : Disjoint (s.exclusive w u) (s.support u) := by
    apply Finset.disjoint_left.mpr
    intro H hH hu
    exact (Finset.mem_sdiff.mp hH).2 hu
  have hsum : s.wt (s.intervalSupport t) = s.wt A + s.wt (s.support u) := by
    rw [hsup, ← hset]
    exact Finset.sum_union hdis
  have hu := shortfall_support_sum_split s u w (weight G)
  have hsym : s.common u w = C := by simp [C, Setup.common, Finset.inter_comm]
  rw [hsym] at hu
  change s.wt B + s.wt C = s.wt (s.support u) at hu
  dsimp only [shortfallCounts]
  change s.wt C = _ ∧ s.wt A = _ ∧ s.wt B = _ ∧ _ ∧ _
  rw [hcommon]
  dsimp only [C, A, B] at *
  exact ⟨by omega, ha, hb', by omega, hcredit⟩

/-- All hypotheses of the finite positive-type table follow from Setup:
union weight, both portal budgets, the combined forest budget, and positivity. -/
theorem shortfall_positive_count_budgets (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (t : ℕ × ℕ)
    (ht : t ∈ s.positiveIntervals) (w u : V) (he : Ends (s.interval t) w u) :
    let n := shortfallCounts s w u
    2 * (n.e + n.o + n.h₀ + n.h₁) + n.c + n.k₀ + n.k₁ ≤ 3 ∧
    2 * (n.e + n.o + n.c + n.h₀) + n.k₀ ≤ 4 ∧
    2 * (n.e + n.o + n.c + n.h₁) + n.k₁ ≤ 4 ∧
    5 * (n.e + n.o) + 4 * n.c + 2 * (n.h₀ + n.h₁) + n.k₀ + n.k₁ ≤ 8 ∧
    3 < 2 * n.e + n.c +
      (2 * (n.e + n.o + n.h₀ + n.h₁) + n.c + n.k₀ + n.k₁) := by
  obtain ⟨htB, hpos⟩ := Finset.mem_filter.mp ht
  have ht2 := (Finset.mem_filter.mp htB).2
  have hwt := shortfall_count_weights s hb t ht2 w u he
  have hside := portal_budgets s t ht2 w u he
  have hunion := (interval_budget s t ht2).1
  have hforest := shortfall_combined_forest_count s hb t ht2 w u he
  have hc : ((s.common w u).filter (Clique G)).card = (shortfallCounts s w u).c := rfl
  rw [hc] at hside
  unfold Setup.net Setup.deficit at hpos
  dsimp only at hwt hforest ⊢
  omega

/-- Graph-level instantiation of the six positive-interval rows. All seven
counts come from the actual common and exclusive supports of the two portals. -/
theorem shortfall_positive_types (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (t : ℕ × ℕ)
    (ht : t ∈ s.positiveIntervals) (w u : V) (he : Ends (s.interval t) w u) :
    let n := shortfallCounts s w u
    n.o = 0 ∧ (
      (n.e = 1 ∧ n.c = 0 ∧ n.h₀ = 0 ∧ n.h₁ = 0 ∧ n.k₀ + n.k₁ = 1) ∨
      (n.e = 1 ∧ n.c = 0 ∧ n.h₀ = 0 ∧ n.h₁ = 0 ∧ n.k₀ = 0 ∧ n.k₁ = 0) ∨
      (n.e = 0 ∧ n.c = 2 ∧ n.h₀ = 0 ∧ n.h₁ = 0 ∧ n.k₀ = 0 ∧ n.k₁ = 0) ∨
      (n.e = 0 ∧ n.c = 1 ∧ n.h₀ + n.h₁ = 1 ∧ n.k₀ = 0 ∧ n.k₁ = 0) ∨
      (n.e = 0 ∧ n.c = 1 ∧ n.h₀ = 0 ∧ n.h₁ = 0 ∧
        ((n.k₀ = 2 ∧ n.k₁ = 0) ∨ (n.k₀ = 0 ∧ n.k₁ = 2))) ∨
      (n.e = 0 ∧ n.c = 1 ∧ n.h₀ = 0 ∧ n.h₁ = 0 ∧ n.k₀ = 1 ∧ n.k₁ = 1)) := by
  have h := shortfall_positive_count_budgets s hb t ht w u he
  exact ShortfallCases.positive_types _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- A portal hitting the residual component has forest value at most three:
the residual vertex is an extra leaf of its explicit root tree. -/
theorem shortfall_residual_hit_F (s : Setup G) (D : Finset V)
    (hD : s.ResidualComponent D) (t : ℕ × ℕ) (ht : t ∈ s.intervals)
    (x : V) (hx : x ∈ s.portals t) (hit : (mask G D x).Nonempty) : s.F x ≤ 3 := by
  obtain ⟨d, hd⟩ := hit
  obtain ⟨hdD, hxd⟩ := Finset.mem_filter.mp hd
  obtain ⟨T, hT, hc, _⟩ := shortfall_residual_root_tree s D hD x d
    (Finset.mem_biUnion.mpr ⟨t, ht, hx⟩) (shortfall_portal_outside s ht hx) hdD hxd
  have hh := (card_le_largestInducedTreeSize hT).trans s.bad.2.2.1
  omega

/-- Only the S₁ row of the positive table can hit the residual component.
The full-interval case uses Z₂; the alpha case would have forest value four
at the hitting portal and contradict its explicit leaf extension. -/
theorem shortfall_positive_hit_is_S₁ (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (D : Finset V)
    (hD : s.ResidualComponent D) (t : ℕ × ℕ) (ht : t ∈ s.positiveIntervals)
    (w u : V) (he : Ends (s.interval t) w u)
    (hit : ∃ x ∈ s.portals t, (mask G D x).Nonempty) :
    let n := shortfallCounts s w u
    n.e = 1 ∧ n.o = 0 ∧ n.c = 0 ∧ n.h₀ = 0 ∧ n.h₁ = 0 ∧
      n.k₀ = 0 ∧ n.k₁ = 0 ∧ s.deficit t = 1 ∧ s.net t = 1 := by
  have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hp : s.portals t = {w, u} := by simp [Setup.portals, he.1, he.2]
  have hhit : (mask G D w).Nonempty ∨ (mask G D u).Nonempty := by
    obtain ⟨x, hx, hm⟩ := hit
    rw [hp] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl hm
    · exact Or.inr (Finset.mem_singleton.mp hx ▸ hm)
  have hroot : s.F w ≤ 3 ∨ s.F u ≤ 3 := by
    rcases hhit with hw | hu
    · exact Or.inl (shortfall_residual_hit_F s D hD t ht2.1 w (by simp [hp]) hw)
    · exact Or.inr (shortfall_residual_hit_F s D hD t ht2.1 u (by simp [hp]) hu)
  have hfull : s.deficit t ≠ 0 ∨ (s.F w ≤ 2 ∧ s.F u ≤ 2) := by
    by_cases hd : s.deficit t = 0
    · exact Or.inr (full_residual_interval s D hD t ⟨ht2, hd⟩ w u he hhit).2.2
    · exact Or.inl hd
  have htypes := shortfall_positive_types s hb t ht w u he
  have hwt := shortfall_count_weights s hb t ht2 w u he
  have hside := portal_budgets s t ht2 w u he
  have hc : ((s.common w u).filter (Clique G)).card = (shortfallCounts s w u).c := rfl
  rw [hc] at hside
  have hd : s.deficit t = 3 - (s.wt (s.intervalSupport t) : ℤ) := rfl
  have hn : s.net t = (s.wt (s.commonAt t ∩ s.equalityComponents) : ℤ) - s.deficit t := rfl
  dsimp only at htypes hwt ⊢
  omega

/-- The positive-type residual capacity column: all rows except S₁ have
zero hits; an S₁ interval has at most its two portals. -/
theorem shortfall_positive_hit_capacity (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (D : Finset V)
    (hD : s.ResidualComponent D) (t : ℕ × ℕ) (ht : t ∈ s.positiveIntervals)
    (w u : V) (he : Ends (s.interval t) w u) :
    ((s.portals t).filter fun x => (mask G D x).Nonempty).card ≤
      if (shortfallCounts s w u).e = 1 ∧ s.deficit t = 1 then 2 else 0 := by
  by_cases hm : ∃ x ∈ s.portals t, (mask G D x).Nonempty
  · have h := shortfall_positive_hit_is_S₁ s hb D hD t ht w u he hm
    rw [if_pos ⟨h.1, h.2.2.2.2.2.2.2.1⟩]
    have hp : s.portals t = {w, u} := by simp [Setup.portals, he.1, he.2]
    apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
    rw [hp]
    by_cases heq : w = u <;> simp [heq]
  · have heq : (s.portals t).filter (fun x => (mask G D x).Nonempty) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hm ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    rw [heq]
    exact Nat.zero_le _

/-- The stronger declared cohesion consequence makes every Type-2 row
cost exactly six at a saturated singleton, including all equality credits. -/
theorem shortfall_saturated_row_cost (s : Setup G) (u : V) (hu : u ∈ s.saturated)
    (t : ℕ × ℕ) (ht : s.type2 t) : s.rowCost u t = 6 := by
  have hsub := saturated_contains_interval_support s u hu t ht
  have hcommon : s.commonAt t ⊆ s.intervalSupport t := by
    obtain ⟨w, v, R, hR⟩ := shortfall_shortest s t ht
    have hw : w ∈ s.portals t := by simp [Setup.portals, hR.1.1, hR.1.2]
    intro H hH
    exact Finset.mem_biUnion.mpr ⟨w, hw, (Finset.mem_filter.mp hH).2 w hw⟩
  have he : (s.commonAt t ∩ s.equalityComponents) \ s.support u = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr
      (Finset.inter_subset_left.trans (hcommon.trans hsub))
  have hi : s.support u ∩ s.intervalSupport t = s.intervalSupport t :=
    Finset.inter_eq_right.mpr hsub
  simp only [Setup.rowCost, he, hi, Setup.deficit, Setup.wt, Finset.sum_empty,
    Nat.cast_zero]
  ring

/-- A saturated singleton excludes deficit-two intervals under the declared
cohesion bounds. This is stronger than the row lower bounds used in the paper. -/
theorem shortfall_saturated_interval_weight (s : Setup G) (u : V)
    (hu : u ∈ s.saturated) (t : ℕ × ℕ) (ht : s.type2 t) :
    2 ≤ s.wt (s.intervalSupport t) := by
  obtain ⟨w, v, R, hR⟩ := shortfall_shortest s t ht
  have hout := shortfall_saturated_outside s u hu t ht
  have ha : u ∉ s.P ∪ R.toFinset := by
    intro hm
    apply hout
    rcases Finset.mem_union.mp hm with hm | hm
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (hR.2.2.2.1 hm)
  have hlo := interval_overlap_lower s t ht w v R hR u ha (Finset.mem_filter.mp hu).2.2
  have hupper : s.wt (s.support u ∩ s.intervalSupport t) ≤ s.wt (s.intervalSupport t) :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have hd := (interval_budget s t ht).2
  by_cases he : s.deficit t = 0
  · have hh := (hlo.1 he).trans hupper
    omega
  · have hh := hlo.2 (by omega)
    exact hh.trans hupper

/-- The no-shortfall hypothesis makes the saturated-root slack nonnegative. -/
theorem shortfall_Omega_nonneg (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (u : V) : 0 ≤ s.Omega u := by
  apply Finset.sum_nonneg
  intro H hH
  have hh := hb H (Finset.mem_filter.mp hH).1
  exact sub_nonneg.mpr (by exact_mod_cast hh)

/-- First saturated-root reduction: the exact Type-2 row cost leaves room
for at most two Type-2 intervals, with singleton deficits retained. -/
theorem shortfall_saturated_half_row (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (u : V) (hu : u ∈ s.saturated) :
    2 * ((s.saturated.card : ℤ) - 1) + 3 * (s.B₂.card : ℤ) +
      (∑ t ∈ s.B₁, s.lowDeficit t) ≤ 6 := by
  have hr := row_inequality s hb u hu
  have ho := shortfall_Omega_nonneg s hb u
  have hout (x : V) (hx : x ∈ s.saturated) : x ∉ s.P := by
    obtain ⟨_, ⟨t, ht, hxt⟩, _⟩ := Finset.mem_filter.mp hx
    exact shortfall_portal_outside s ht.1 hxt
  have hroots : 4 * ((s.saturated.erase u).card : ℤ) ≤
      ∑ v ∈ s.saturated.erase u, (2 * (s.wt (s.support u ∩ s.support v) : ℤ) - 2) := by
    have hh : (∑ _v ∈ s.saturated.erase u, (4 : ℤ)) ≤
        ∑ v ∈ s.saturated.erase u, (2 * (s.wt (s.support u ∩ s.support v) : ℤ) - 2) := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
      have hh := weight_four_overlap s u v (hout u hu) (hout v hv) hne.symm
        (Finset.mem_filter.mp hu).2.2 (Finset.mem_filter.mp hv).2.2
      omega
    simpa [mul_comm] using hh
  have hsingle : 2 * (∑ t ∈ s.B₁, s.lowDeficit t) ≤
      ∑ t ∈ s.B₁, (2 * (s.wt (s.support u ∩ s.intervalSupport t) : ℤ) +
        2 * s.lowDeficit t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    have hh : (0 : ℤ) ≤ s.wt (s.support u ∩ s.intervalSupport t) := by positivity
    omega
  have hpair : (∑ t ∈ s.B₂, s.rowCost u t) = 6 * (s.B₂.card : ℤ) := by
    have he : ∀ t ∈ s.B₂, s.rowCost u t = 6 := fun t ht =>
      shortfall_saturated_row_cost s u hu t (Finset.mem_filter.mp ht).2
    rw [Finset.sum_congr rfl he]
    simp [mul_comm]
  have hc : ((s.saturated.erase u).card : ℤ) + 1 = s.saturated.card := by
    exact_mod_cast Finset.card_erase_add_one hu
  rw [hpair] at hr
  omega

theorem shortfall_saturated_at_most_two_intervals (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (u : V) (hu : u ∈ s.saturated) :
    s.B₂.card ≤ 2 := by
  have hr := shortfall_saturated_half_row s hb u hu
  have hs : 0 ≤ ∑ t ∈ s.B₁, s.lowDeficit t := by
    apply Finset.sum_nonneg
    intro t ht
    have hh := (shortfall_low_singleton_weight s t ht).2
    unfold Setup.lowDeficit
    omega
  have hc := Finset.card_pos.mpr ⟨u, hu⟩
  omega

theorem shortfall_weight_four_forest (s : Setup G) (z : V) (hz : z ∉ s.P) (hwt : s.wt (s.support z) = 4) :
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

/-- A weight-four root and a distinct weight-three root overlap in weight
at least two. The singleton-intersection case is ruled out by the exact
forest value at the saturated root and the retained weight at the other root. -/
theorem shortfall_full_root_overlap (s : Setup G) (x y : V)
    (hx : x ∉ s.P) (hy : y ∉ s.P) (hne : x ≠ y)
    (hfx : s.wt (s.support x) = 4) (hfy : s.wt (s.support y) = 3) :
    2 ≤ s.wt (s.support x ∩ s.support y) := by
  obtain ⟨hFx, hxval⟩ := shortfall_weight_four_forest s x hx hfx
  have hFy := shortfall_support_le_F s y
  rw [hfy] at hFy
  have hco := support_overlap_roots s x y hx hy hne
  have hmeet := hco.1 (by omega)
  have hh := hco.2 hmeet
  rw [hFx] at hh
  have hnonneg : (0 : ℤ) ≤ if G.Adj x y then 0 else 1 := by split_ifs <;> omega
  by_contra hn
  have hwt : s.wt (s.support x ∩ s.support y) ≤ 1 := by omega
  by_cases hempty : s.support x ∩ s.support y = ∅
  · rw [hempty, Finset.sum_empty] at hh
    omega
  obtain ⟨K, hKset, hKwt⟩ := shortfall_support_weight_one s _
    (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
    (Finset.nonempty_iff_ne_empty.mpr hempty) hwt
  change s.support x ∩ s.support y = {K} at hKset
  have hKmem : K ∈ s.support x ∩ s.support y := by rw [hKset]; simp
  obtain ⟨hKx, hKy⟩ := Finset.mem_inter.mp hKmem
  have hKxval : attachment G K x = 1 := (hxval K hKx).trans hKwt
  rw [hKset, Finset.sum_singleton, hKxval] at hh
  have hsW := Finset.sum_erase_add (s.support y) (weight G) hKy
  have hsF := Finset.sum_erase_add (s.support y) (fun H => attachment G H y) hKy
  have hlo : (∑ H ∈ (s.support y).erase K, weight G H) ≤
      ∑ H ∈ (s.support y).erase K, attachment G H y := by
    apply Finset.sum_le_sum
    intro H hH
    obtain ⟨hHH, hm⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hH).2
    exact component_attachment H _ (Finset.mem_filter.mp hHH).2.2.1 hm
      (Finset.filter_subset _ _)
  have hsum : (∑ H ∈ s.support y, attachment G H y) ≤ s.F y :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  change (∑ H ∈ (s.support y).erase K, weight G H) + weight G K =
    s.wt (s.support y) at hsW
  rw [hfy, hKwt] at hsW
  omega

/-- Full B₁ singletons cost at least four in a saturated row. -/
theorem shortfall_full_singleton_row (s : Setup G) (u : V) (hu : u ∈ s.saturated)
    (t : ℕ × ℕ) (ht : t ∈ s.B₁) (hwt : s.wt (s.intervalSupport t) = 3) :
    4 ≤ 2 * (s.wt (s.support u ∩ s.intervalSupport t) : ℤ) + 2 * s.lowDeficit t := by
  obtain ⟨x, _, hp, hsup⟩ := shortfall_singleton s t (Finset.mem_filter.mp ht).2.1
  have hx : x ∈ s.portals t := by rw [hp]; simp
  obtain ⟨_, ⟨v, hv, huv⟩, hwu⟩ := Finset.mem_filter.mp hu
  have huP := shortfall_portal_outside s hv.1 huv
  have hxP := shortfall_portal_outside s (Finset.mem_filter.mp ht).1 hx
  have hne : u ≠ x := by
    intro he
    rw [hsup, ← he, hwu] at hwt
    omega
  have hh := shortfall_full_root_overlap s u x huP hxP hne hwu (hsup ▸ hwt)
  rw [hsup]
  unfold Setup.lowDeficit
  rw [hwt]
  omega

end K3
