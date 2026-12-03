/- Rotation and factor theorems; k3hand/sec1_foundations.tex.
Original implementation, no copied Lean proofs. -/
import K3.Defs
import K3.Imported
import K3.Factor
import K3.Forest
namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

-- One bridge from list paths to the library's final Walk statement.
theorem pathList_to_walk {q : List V} (hq : PathList G q) :
    ∃ a b, ∃ p : G.Walk a b, p.support = q ∧ p.IsPath := by
  have aux : ∀ (l : List V) (a : V), (a :: l).IsChain G.Adj →
      ∃ b, ∃ p : G.Walk a b, p.support = a :: l := by
    intro l
    induction l with
    | nil => intro a _; exact ⟨a, .nil, rfl⟩
    | cons c l ih =>
      intro a hc
      obtain ⟨b, p, hp⟩ := ih c (List.isChain_cons_cons.mp hc).2
      exact ⟨b, p.cons (List.isChain_cons_cons.mp hc).1, by simp [hp]⟩
  rcases q with _ | ⟨a, l⟩
  · exact (hq.1 rfl).elim
  · obtain ⟨b, p, hp⟩ := aux l a hq.2.2
    exact ⟨a, b, p, hp, by rw [SimpleGraph.Walk.isPath_def, hp]; exact hq.2.1⟩

theorem spanning_pathList_traceable {q : List V} (hq : PathList G q)
    (hs : ∀ v, v ∈ q) : Traceable G := by
  obtain ⟨a, b, p, hp, hpath⟩ := pathList_to_walk hq
  exact ⟨a, b, p, hpath.isHamiltonian_of_mem (by simpa [hp] using hs)⟩

theorem cycleList_to_cycle {q : List V} (hq : CycleList G q) :
    ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ ∀ x, x ∈ p.support ↔ x ∈ q := by
  obtain ⟨a, b, p, hp, hpath⟩ := pathList_to_walk hq.2.1
  have he : Ends q a b := by
    rw [← hp]
    exact ⟨by simp [List.head?_eq_some_head], by simp [List.getLast?_eq_some_getLast]⟩
  have hab := hq.2.2 a b he
  refine ⟨b, p.cons hab, (p.cons_isCycle_iff hab).mpr ⟨hpath, ?_⟩, ?_⟩
  · intro hedge
    have hlen := hpath.length_eq_one_of_mem_edges (by simpa [Sym2.eq_swap] using hedge)
    have hsupport := p.length_support
    rw [hp] at hsupport
    have := hq.1
    omega
  · intro x
    simp only [Walk.support_cons, hp, List.mem_cons]
    exact or_iff_right_of_imp (by rintro rfl; exact List.mem_of_mem_getLast? he.2)

theorem factor_of_cycle_partition (cs : List (List V))
    (hc : ∀ c ∈ cs, CycleList G c) (hd : cs.flatten.Nodup)
    (hspan : ∀ x, x ∈ cs.flatten) : Nonempty (TwoFactor G) := by
  classical
  have hw (i : Fin cs.length) := cycleList_to_cycle (hc cs[i] (by simp))
  choose v p hp hs using hw
  have unique (i j : Fin cs.length) {x : V} (hi : x ∈ cs[i]) (hj : x ∈ cs[j]) : i = j := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact ((List.nodup_flatten.mp hd).2.rel_get_of_lt hij) hi hj
    · exact ((List.nodup_flatten.mp hd).2.rel_get_of_lt hji) hj hi
  let H : SimpleGraph V := {
    Adj := fun x y => ∃ i, (p i).toSubgraph.Adj x y
    symm := ⟨by rintro x y ⟨i, h⟩; exact ⟨i, h.symm⟩⟩
    loopless := ⟨by rintro x ⟨i, h⟩; exact G.irrefl ((p i).toSubgraph.adj_sub h)⟩ }
  have hsub : H ≤ G := by
    rintro x y ⟨i, h⟩
    exact (p i).toSubgraph.adj_sub h
  have hreg : ∀ x, Nat.card {y // H.Adj x y} = 2 := by
    intro x
    obtain ⟨c, hc, hx⟩ := List.mem_flatten.mp (hspan x)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    let k : Fin cs.length := ⟨i, hi⟩
    have hxk : x ∈ (p k).support := (hs k x).mpr hx
    have heq : H.neighborSet x = (p k).toSubgraph.neighborSet x := by
      ext y
      change (∃ j, (p j).toSubgraph.Adj x y) ↔ (p k).toSubgraph.Adj x y
      constructor
      · rintro ⟨j, hj⟩
        have hxj := (hs j x).mp ((p j).mem_verts_toSubgraph.mp
          ((p j).toSubgraph.edge_vert hj))
        have hjk := unique j k hxj hx
        exact hjk ▸ hj
      · exact fun h => ⟨k, h⟩
    change (H.neighborSet x).ncard = 2
    rw [heq]
    exact (hp k).ncard_neighborSet_toSubgraph_eq_two hxk
  exact ⟨⟨H, hsub, hreg⟩⟩

theorem cycleList_path_from {q : List V} (hq : CycleList G q) {a : V} (ha : a ∈ q) :
    ∃ r : List V, PathList G r ∧ r.head? = some a ∧ r.Perm q := by
  classical
  obtain ⟨v, p, hp, hs⟩ := cycleList_to_cycle hq
  let c := p.rotate a ((hs a).mpr ha)
  have hc : c.IsCycle := hp.rotate _
  cases he : c with
  | nil => exact (by simpa [he] using hc.three_le_length : False).elim
  | @cons _ b _ e r =>
    have hr := ((r.cons_isCycle_iff e).mp (he ▸ hc)).1
    have hmem (x : V) : x ∈ r.reverse.support ↔ x ∈ q := by
      have hrot : x ∈ c.support ↔ x ∈ q := by
        exact (p.mem_support_rotate_iff _ _).trans (hs x)
      rw [he, Walk.support_cons, List.mem_cons] at hrot
      have hx : x = a → x ∈ r.support := by rintro rfl; exact r.end_mem_support
      simpa only [Walk.support_reverse, List.mem_reverse, or_iff_right_of_imp hx] using hrot
    refine ⟨r.reverse.support, ⟨r.reverse.support_ne_nil, hr.reverse.support_nodup,
      r.reverse.isChain_adj_support⟩, ?_, ?_⟩
    · simp [List.head?_eq_some_head]
    · exact (List.perm_ext_iff_of_nodup hr.reverse.support_nodup hq.2.1.2.1).mpr hmem

theorem cover_long_path [Nontrivial V] (hc : G.Connected) (C : Cover G) :
    ∃ C' : Cover G, 2 ≤ C'.path.length := by
  classical
  by_cases hl : 2 ≤ C.path.length
  · exact ⟨C, hl⟩
  have hp : ∃ v, C.path = [v] := by
    cases he : C.path with
    | nil => exact (C.path_valid.1 he).elim
    | cons v l =>
      have hlen : (v :: l).length < 2 := by rw [← he]; omega
      have : l.length = 0 := by simpa using hlen
      exact ⟨v, by simpa [List.length_eq_zero_iff.mp this] using he⟩
  obtain ⟨v, hv⟩ := hp
  have hvS : v ∈ G.support := by rw [hc.preconnected.support_eq_univ]; trivial
  obtain ⟨a, hva⟩ := hvS
  have ha : a ∈ C.cycles.flatten := by
    have := C.spanning a
    simpa [hv, hva.ne.symm] using this
  obtain ⟨c, hcC, hac⟩ := List.mem_flatten.mp ha
  obtain ⟨r, hr, hra, hrperm⟩ := cycleList_path_from (C.cycles_valid c hcC) hac
  have hperm : ((v :: r) ++ (C.cycles.erase c).flatten).Perm
      (C.path ++ C.cycles.flatten) := by
    rw [hv]
    have hh := (hrperm.append (List.Perm.refl (C.cycles.erase c).flatten)).trans
      (by simpa using (List.perm_cons_erase hcC).flatten.symm)
    simpa using hh.cons v
  have hnd := hperm.nodup_iff.mpr C.partition
  have hpath : PathList G (v :: r) := by
    refine ⟨by simp, (List.nodup_append.mp hnd).1, List.isChain_cons.mpr ⟨?_, hr.2.2⟩⟩
    intro y hy
    have : a = y := by simpa [hra] using hy
    exact this ▸ hva
  refine ⟨{
    path := v :: r
    cycles := C.cycles.erase c
    path_valid := hpath
    cycles_valid := fun c' hc' => C.cycles_valid c' (List.mem_of_mem_erase hc')
    partition := hnd
    spanning := fun x => hperm.mem_iff.mpr (C.spanning x) }, ?_⟩
  have := (C.cycles_valid c hcC).1
  have := hrperm.length_eq
  simp only [List.length_cons]
  omega

theorem pathList_plus_map {q : List V} (hq : PathList G q) :
    PathList (plus G) (q.map some) := by
  refine ⟨by simpa using hq.1, hq.2.1.map (fun _ _ h => Option.some.inj h), ?_⟩
  simpa only [List.isChain_map, plus] using hq.2.2

theorem cycleList_plus_map {q : List V} (hq : CycleList G q) :
    CycleList (plus G) (q.map some) := by
  refine ⟨by simpa using hq.1, pathList_plus_map hq.2.1, ?_⟩
  intro x y he
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp (List.head?_map .. ▸ he.1)
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp (List.getLast?_map .. ▸ he.2)
  exact hq.2.2 a b ⟨ha, hb⟩

theorem close_path_through_none {q : List V} (hq : PathList G q) (hl : 2 ≤ q.length) :
    CycleList (plus G) (none :: q.map some) := by
  have hmap := pathList_plus_map hq
  refine ⟨by simp only [List.length_cons, List.length_map]; omega, ?_, ?_⟩
  · refine ⟨by simp, by simpa using hmap.2.1, List.isChain_cons.mpr ⟨?_, hmap.2.2⟩⟩
    intro x hx
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp (List.head?_map .. ▸ hx)
    trivial
  · intro x y he
    have hx : x = none := by simpa using he.1.symm
    subst x
    have hy := he.2
    rw [List.getLast?_cons_of_ne_nil hmap.1, List.getLast?_map] at hy
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hy
    trivial

theorem factor_of_long_cover (C : Cover G) (hl : 2 ≤ C.path.length) :
    Nonempty (TwoFactor (plus G)) := by
  let cs := (none :: C.path.map some) :: C.cycles.map (List.map some)
  apply factor_of_cycle_partition cs
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact close_path_through_none C.path_valid hl
    · obtain ⟨c', hc', he⟩ := List.mem_map.mp hc
      rw [← he]
      exact cycleList_plus_map (C.cycles_valid c' hc')
  · have hnd := C.partition.map (f := @Option.some V) (fun _ _ h => Option.some.inj h)
    simpa [cs, List.map_append, List.map_flatten] using
      (List.nodup_cons.mpr ⟨by simp, hnd⟩ : (none :: (C.path ++ C.cycles.flatten).map some).Nodup)
  · intro x
    cases x with
    | none => simp [cs]
    | some x =>
      have := C.spanning x
      simpa [cs, List.mem_flatten] using this

-- thm:f-factor, sec1_foundations.tex:10–14, full stated scope.
theorem factor_exists (hc : G.Connected) (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ vertexConnectivity G + 2) :
    Nonempty (TwoFactor (plus G)) := by
  classical
  haveI : Nontrivial V := by
    by_contra hn
    haveI : Subsingleton V := not_nontrivial_iff_subsingleton.mp hn
    simp only [vertexConnectivity_of_subsingleton] at hk
    omega
  obtain ⟨C⟩ := Imported.path_cycles_cover G hc hk ht
  obtain ⟨C', hlong⟩ := cover_long_path hc C
  exact factor_of_long_cover C' hlong

-- In a degree-two factor, a listed cycle exhausts its component: no edge leaves it.
theorem factor_cycle_closed (F : TwoFactor G) {q : List V}
    (hq : CycleList F.graph q) {x y : V} (hx : x ∈ q)
    (hxy : F.graph.Adj x y) : y ∈ q := by
  classical
  obtain ⟨v, p, hp, hsupport⟩ := cycleList_to_cycle hq
  have hx' : x ∈ p.toSubgraph.verts := p.mem_verts_toSubgraph.mpr ((hsupport x).mpr hx)
  have he := (hp.adj_toSubgraph_iff_of_isCycles F.isCycles hx' y).mpr hxy
  exact (hsupport y).mp (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert he.symm))

theorem factor_cycle_reachable_iff (F : TwoFactor G) {q : List V}
    (hq : CycleList F.graph q) {x : V} (hx : x ∈ q) (y : V) :
    F.graph.Reachable x y ↔ y ∈ q := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact hx
    | @cons u v w he p ih =>
      exact ih (factor_cycle_closed F hq hx he)
  · intro hy
    obtain ⟨v, p, _, hs⟩ := cycleList_to_cycle hq
    exact (p.takeUntil x ((hs x).mpr hx)).reachable.symm.trans
      (p.takeUntil y ((hs y).mpr hy)).reachable

-- Basic list operations, sec1_foundations.tex:37–42.
theorem reverse_pathList {q : List V} (hq : PathList G q) : PathList G q.reverse := by
  refine ⟨by simpa using hq.1, by simpa using hq.2.1, ?_⟩
  exact List.isChain_reverse.mpr (hq.2.2.imp fun _ _ h => h.symm)

theorem rotate_pathList {q : List V} (hq : PathList G q) (i : ℕ)
    (hi : i + 2 < q.length) (he : G.Adj q[i] q[q.length - 1]) :
    PathList G (rotate q i) := by
  have hiq : i < q.length := by omega
  have hlast : q.length - 1 < q.length := by omega
  have hdrop : ¬ q.length ≤ i + 1 := by omega
  have hperm : (rotate q i).Perm q := by
    have hh := (List.Perm.refl (q.take (i + 1))).append (List.reverse_perm (q.drop (i + 1)))
    simpa [rotate] using hh
  refine ⟨?_, hperm.nodup_iff.mpr hq.2.1, ?_⟩
  · intro heq
    have hh := hperm.length_eq
    rw [heq] at hh
    have : q = [] := List.length_eq_zero_iff.mp hh.symm
    exact hq.1 this
  · apply List.isChain_append.mpr
    refine ⟨hq.2.2.take _, List.isChain_reverse.mpr ((hq.2.2.drop _).imp fun _ _ h => h.symm), ?_⟩
    intro x hx y hy
    have hx' : x = q[i] := by
      symm
      simpa [List.getLast?_take, List.getElem?_eq_getElem hiq] using hx
    have hy' : y = q[q.length - 1] := by
      rw [List.head?_reverse, List.getLast?_drop, if_neg hdrop,
        List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast] at hy
      exact (Option.mem_some_iff.mp hy).symm
    simpa [hx', hy'] using he

theorem rotate_length (q : List V) (i : ℕ) : (rotate q i).length = q.length := by
  simp only [rotate, List.length_append, List.length_take, List.length_reverse, List.length_drop]
  omega

theorem rotate_mem (q : List V) (i : ℕ) (v : V) : v ∈ rotate q i ↔ v ∈ q := by
  simp only [rotate, List.mem_append, List.mem_reverse]
  rw [← List.mem_append, List.take_append_drop]

theorem reverse_reverse (q : List V) : q.reverse.reverse = q := List.reverse_reverse q

theorem closure_pathList {q₀ q : List V} (h₀ : PathList G q₀)
    (h : Closure G q₀ q) : PathList G q := by
  induction h with
  | base => exact h₀
  | @step q r h hm ih =>
    cases hm with
    | reverse => exact reverse_pathList ih
    | rotation i hi he => exact rotate_pathList ih i hi he

theorem closure_vertices {q₀ q : List V} (h : Closure G q₀ q) : q.toFinset = q₀.toFinset := by
  induction h with
  | base => rfl
  | @step q r h hm ih =>
    cases hm with
    | reverse => simpa using ih
    | rotation i hi he =>
      have hh : (rotate q i).toFinset = q.toFinset := by
        ext v
        simpa using rotate_mem q i v
      exact hh.trans ih

theorem endSet_subset {q₀ : List V} : endSet G q₀ ⊆ q₀.toFinset := by
  intro x hx
  obtain ⟨q, hq, hx⟩ := (Finset.mem_filter.mp hx).2
  rw [← closure_vertices hq]
  apply List.mem_toFinset.mpr
  rcases hx with hx | hx
  · exact List.mem_of_mem_head? hx
  · exact List.mem_of_mem_getLast? hx

theorem endSet_ending {q₀ : List V} {v : V} (hv : v ∈ endSet G q₀) :
    ∃ q, Closure G q₀ q ∧ q.getLast? = some v := by
  obtain ⟨q, hq, hv⟩ := (Finset.mem_filter.mp hv).2
  rcases hv with hv | hv
  · exact ⟨q.reverse, .step hq (.reverse q), by simpa using hv⟩
  · exact ⟨q, hq, hv⟩

-- A legal rotation exposes precisely the successor of its pivot.
theorem rotate_getLast {q : List V} {i : ℕ} (hi : i + 1 < q.length) :
    (rotate q i).getLast? = some q[i + 1] := by
  simp [rotate, List.getLast?_append, List.getLast?_reverse,
    List.head?_drop, List.getElem?_eq_getElem hi]

theorem closure_endpoint_mem {q₀ q : List V} (hq : Closure G q₀ q) {x : V}
    (hx : q.head? = some x ∨ q.getLast? = some x) : x ∈ endSet G q₀ := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, hx⟩

theorem rotation_successor_mem {q₀ q : List V} (hq : Closure G q₀ q)
    {i : ℕ} (hi : i + 2 < q.length) (he : G.Adj q[i] q[q.length - 1]) :
    q[i + 1] ∈ endSet G q₀ := by
  exact closure_endpoint_mem (.step hq (.rotation q i hi he))
    (Or.inr (rotate_getLast (by omega)))

-- An infix avoiding all possible endpoints cannot cross a rotation cut.
theorem rotation_preserves_infix {q₀ q r : List V} (hq : Closure G q₀ q)
    (hr : r.IsInfix q) (havoid : ∀ x ∈ r, x ∉ endSet G q₀)
    {i : ℕ} (hi : i + 2 < q.length) (he : G.Adj q[i] q[q.length - 1]) :
    r.IsInfix (rotate q i) ∨ r.reverse.IsInfix (rotate q i) := by
  have hsplit : r.IsInfix (q.take (i + 1) ++ q.drop (i + 1)) := by simpa using hr
  rcases List.infix_append_iff_ne_nil.mp hsplit with h | h | ⟨a, b, ha, hb, hab, _, hpre⟩
  · exact Or.inl (List.infix_append_of_infix_left h)
  · exact Or.inr (List.infix_append_of_infix_right h.reverse)
  · obtain ⟨c, hc⟩ := hpre
    have hhead : b.head? = some q[i + 1] := by
      have hh := congrArg List.head? hc
      simpa [List.head?_append, hb, List.head?_drop,
        List.getElem?_eq_getElem (show i + 1 < q.length by omega)] using hh
    exact (havoid _ (hab ▸ List.mem_append_right a (List.mem_of_mem_head? hhead))
      (rotation_successor_mem hq hi he)).elim

theorem closure_preserves_infix {q₀ q r : List V} (hr : r.IsInfix q₀)
    (havoid : ∀ x ∈ r, x ∉ endSet G q₀) (hq : Closure G q₀ q) :
    r.IsInfix q ∨ r.reverse.IsInfix q := by
  induction hq with
  | base => exact Or.inl hr
  | @step q u hq hm ih =>
    cases hm with
    | reverse =>
      rcases ih with h | h
      · exact Or.inr h.reverse
      · exact Or.inl (by simpa using h.reverse)
    | rotation i hi he =>
      rcases ih with h | h
      · exact rotation_preserves_infix hq h havoid hi he
      · have hh := rotation_preserves_infix hq h
          (by simpa using havoid) hi he
        simpa only [List.reverse_reverse, or_comm] using hh

theorem interval_mem (s : Setup G) {t : ℕ × ℕ} (ht : t ∈ s.intervals)
    {x : V} (hx : x ∈ s.interval t) : x ∈ s.W \ s.P := by
  have hr : Setup.IsRun s.Q₀ (s.W \ s.P) t.1 t.2 := (Finset.mem_filter.mp ht).2
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have hk' : k < t.2 - t.1 ∧ k < s.Q₀.length - t.1 := by
    simpa [Setup.interval] using hk
  have hidx : t.1 + k < s.Q₀.length := by omega
  simpa [Setup.interval, List.getElem_take, List.getElem_drop] using
    hr.2.2.1 (t.1 + k) hidx (by omega) (by omega)

theorem interval_infix (s : Setup G) (t : ℕ × ℕ) : (s.interval t).IsInfix s.Q₀ := by
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem interval_infix_closure (s : Setup G) {t : ℕ × ℕ} (ht : t ∈ s.intervals)
    {q : List V} (hq : Closure G s.Q₀ q) :
    (s.interval t).IsInfix q ∨ (s.interval t).reverse.IsInfix q := by
  exact closure_preserves_infix (interval_infix s t)
    (fun _ hx => (Finset.mem_sdiff.mp (interval_mem s ht hx)).2) hq

-- Contacts with an endpoint can occur only at the last vertex of an avoiding infix.
theorem infix_contact_last {q₀ q r : List V} (hq : Closure G q₀ q)
    (hr : r.IsInfix q) (havoid : ∀ x ∈ r, x ∉ endSet G q₀)
    {p x : V} (hend : q.getLast? = some p) (hx : x ∈ r) (he : G.Adj x p) :
    r.getLast? = some x := by
  obtain ⟨a, b, rfl⟩ := hr
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  by_contra hn
  have hk1 : k + 1 < r.length := by
    by_contra hn1
    have hkl : k = r.length - 1 := by omega
    exact hn (by simp [List.getLast?_eq_getElem?, ← hkl, List.getElem?_eq_getElem hk])
  let i := a.length + k
  have hi : i + 1 < (a ++ r ++ b).length := by simp only [List.length_append]; omega
  have hxi : (a ++ r ++ b)[i] = r[k] := by
    simp [i, List.getElem_append, hk]
  have hyi : (a ++ r ++ b)[i + 1] = r[k + 1] := by
    simp [i, List.getElem_append, hk1, Nat.add_assoc]
  have hy : (a ++ r ++ b)[i + 1] ∉ endSet G q₀ := by
    rw [hyi]; exact havoid _ (List.getElem_mem hk1)
  have hlast : (a ++ r ++ b)[(a ++ r ++ b).length - 1] = p := by
    have hl : (a ++ r ++ b).length - 1 < (a ++ r ++ b).length := by omega
    simpa only [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl, Option.some.injEq] using hend
  have hlegal : i + 2 < (a ++ r ++ b).length := by
    by_contra h
    have hieq : i + 1 = (a ++ r ++ b).length - 1 := by omega
    apply hy
    have hh : (a ++ r ++ b)[i + 1] = p := by simpa only [hieq] using hlast
    rw [hh]
    exact closure_endpoint_mem hq (Or.inr hend)
  apply hy
  exact rotation_successor_mem hq hlegal (by simpa only [hxi, hlast] using he)

theorem interval_interior_no_contact (s : Setup G) {t : ℕ × ℕ}
    (ht : t ∈ s.intervals) {x : V}
    (hx : x ∈ (s.interval t).toFinset \ s.portals t) {p : V} (hp : p ∈ s.P) :
    ¬ G.Adj x p := by
  intro he
  obtain ⟨q, hq, hend⟩ := endSet_ending hp
  have havoid : ∀ y ∈ s.interval t, y ∉ endSet G s.Q₀ :=
    fun _ hy => (Finset.mem_sdiff.mp (interval_mem s ht hy)).2
  have hxm := List.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1
  have hxn := (Finset.mem_sdiff.mp hx).2
  apply hxn
  rcases interval_infix_closure s ht hq with hr | hr
  · have hh := infix_contact_last hq hr havoid hend hxm he
    simp [Setup.portals, hh]
  · have hh := infix_contact_last hq hr (by simpa using havoid) hend
      (by simpa using hxm) he
    simp only [List.getLast?_reverse] at hh
    simp [Setup.portals, hh]

theorem interval_portals_disjoint (s : Setup G) {t : ℕ × ℕ} (ht : s.type2 t)
    {w u : V} (hu : Ends (s.interval t) w u) :
    Disjoint (mask G s.P w) (mask G s.P u) := by
  apply Finset.disjoint_left.mpr
  intro p hpw hpu
  have hw := Finset.mem_filter.mp hpw
  have hu' := Finset.mem_filter.mp hpu
  obtain ⟨q, hq, hend⟩ := endSet_ending hw.1
  have havoid : ∀ y ∈ s.interval t, y ∉ endSet G s.Q₀ :=
    fun _ hy => (Finset.mem_sdiff.mp (interval_mem s ht.1 hy)).2
  have hwmem := List.mem_of_mem_head? hu.1
  have humem := List.mem_of_mem_getLast? hu.2
  have hwu : w ≠ u := by
    have hnd := (interval_infix s t).sublist.nodup s.cover.path_valid.2.1
    intro heq
    have h0 : 0 < (s.interval t).length := by have := ht.2; omega
    have hl : (s.interval t).length - 1 < (s.interval t).length := by omega
    have hh : (s.interval t)[0] = w := by
      simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] using hu.1
    have hh' : (s.interval t)[(s.interval t).length - 1] = u := by
      simpa [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl] using hu.2
    have := (List.Nodup.getElem_inj_iff hnd).mp (hh.trans (heq.trans hh'.symm))
    have := ht.2
    omega
  apply hwu
  rcases interval_infix_closure s ht.1 hq with hr | hr
  · have hh := infix_contact_last hq hr havoid hend hwmem hw.2
    exact Option.some.inj (hh.symm.trans hu.2)
  · have hh := infix_contact_last hq hr (by simpa using havoid) hend
      (by simpa using humem) hu'.2
    simp only [List.getLast?_reverse] at hh
    exact Option.some.inj (hu.1.symm.trans hh)

theorem interval_portal_contact (s : Setup G) {t : ℕ × ℕ} (ht : t ∈ s.intervals)
    {x : V} (hx : x ∈ s.portals t) : (mask G s.P x).Nonempty := by
  have hr : Setup.IsRun s.Q₀ (s.W \ s.P) t.1 t.2 := (Finset.mem_filter.mp ht).2
  have hij := hr.1
  have hjle := hr.2.1
  have hi : t.1 < s.Q₀.length := by have := hr.1; have := hr.2.1; omega
  have hj : t.2 - 1 < s.Q₀.length := by have := hr.1; have := hr.2.1; omega
  have hlen : (s.interval t).length = t.2 - t.1 := by
    simp [Setup.interval]; omega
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
    have he : t.1 = 0 := by omega
    have hh := (Finset.mem_sdiff.mp (hr.2.2.1 0 (by omega) (by omega) (by omega))).2
    exact hh hfirstP
  have hjl : t.2 < s.Q₀.length := by
    by_contra hn
    have he : t.2 = s.Q₀.length := by omega
    have hh := (Finset.mem_sdiff.mp (hr.2.2.1 (s.Q₀.length - 1) (by omega)
      (by omega) (by omega))).2
    exact hh hlastP
  have hprev : s.Q₀[t.1 - 1] ∈ s.P := by
    by_contra hn
    apply hr.2.2.2.1 (t.1 - 1) (by omega) (by omega)
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem (by omega)), hn⟩
  have hnext : s.Q₀[t.2] ∈ s.P := by
    by_contra hn
    apply hr.2.2.2.2 hjl
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hjl), hn⟩
  have hc := List.isChain_iff_getElem.mp s.cover.path_valid.2.2
  change ∀ i (h : i + 1 < s.Q₀.length), G.Adj s.Q₀[i] s.Q₀[i + 1] at hc
  have hx' : (s.interval t).head? = some x ∨ (s.interval t).getLast? = some x := by
    simpa [Setup.portals] using hx
  rcases hx' with hx' | hx'
  · have he : s.Q₀[t.1] = x := Option.some.inj (hhead.symm.trans hx')
    refine ⟨s.Q₀[t.1 - 1], Finset.mem_filter.mpr ⟨hprev, ?_⟩⟩
    have hh := hc (t.1 - 1) (by omega)
    have heq : t.1 - 1 + 1 = t.1 := by omega
    simpa only [heq, he] using hh.symm
  · have he : s.Q₀[t.2 - 1] = x := Option.some.inj (hlast.symm.trans hx')
    refine ⟨s.Q₀[t.2], Finset.mem_filter.mpr ⟨hnext, ?_⟩⟩
    have hh := hc (t.2 - 1) (by omega)
    have heq : t.2 - 1 + 1 = t.2 := by omega
    simpa only [heq, he] using hh

theorem run_eq_of_overlap {q : List V} {H : Finset V} {i j k l n : ℕ}
    (h₁ : Setup.IsRun q H i j) (h₂ : Setup.IsRun q H k l)
    (hin : i ≤ n) (hnj : n < j) (hkn : k ≤ n) (hnl : n < l) :
    i = k ∧ j = l := by
  have hij := h₁.1
  have hkl := h₂.1
  have hj := h₁.2.1
  have hl := h₂.2.1
  have hik : i = k := by
    rcases lt_trichotomy i k with h | h | h
    · exact (h₂.2.2.2.1 (k - 1) (by omega) (by omega)
        (h₁.2.2.1 _ (by omega) (by omega) (by omega))).elim
    · exact h
    · exact (h₁.2.2.2.1 (i - 1) (by omega) (by omega)
        (h₂.2.2.1 _ (by omega) (by omega) (by omega))).elim
  refine ⟨hik, ?_⟩
  rcases lt_trichotomy j l with h | h | h
  · exact (h₁.2.2.2.2 (by omega) (h₂.2.2.1 _ (by omega) (by omega) h)).elim
  · exact h
  · exact (h₂.2.2.2.2 (by omega) (h₁.2.2.1 _ (by omega) (by omega) h)).elim

theorem interval_index (s : Setup G) {t : ℕ × ℕ} (ht : t ∈ s.intervals)
    {x : V} (hx : x ∈ s.interval t) :
    ∃ k, ∃ hk : k < s.Q₀.length, t.1 ≤ k ∧ k < t.2 ∧ s.Q₀[k] = x := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have hk' : k < t.2 - t.1 ∧ k < s.Q₀.length - t.1 := by
    simpa [Setup.interval] using hk
  refine ⟨t.1 + k, by omega, by omega, by omega, ?_⟩
  simp [Setup.interval]

theorem intervals_disjoint (s : Setup G) {t u : ℕ × ℕ}
    (ht : t ∈ s.intervals) (hu : u ∈ s.intervals) (hne : t ≠ u) :
    Disjoint (s.interval t).toFinset (s.interval u).toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨k, hk, htk, hkt, hke⟩ := interval_index s ht (List.mem_toFinset.mp hx)
  obtain ⟨l, hl, hul, hlu, hle⟩ := interval_index s hu (List.mem_toFinset.mp hy)
  have hkl := (List.Nodup.getElem_inj_iff s.cover.path_valid.2.1).mp (hke.trans hle.symm)
  subst l
  have he := run_eq_of_overlap (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hu).2
    htk hkt hul hlu
  exact hne (Prod.ext he.1 he.2)

theorem portal_mem_interval (s : Setup G) {t : ℕ × ℕ} {x : V}
    (hx : x ∈ s.portals t) : x ∈ s.interval t := by
  have hh : (s.interval t).head? = some x ∨ (s.interval t).getLast? = some x := by
    simpa [Setup.portals] using hx
  exact hh.elim List.mem_of_mem_head? List.mem_of_mem_getLast?

-- A nonempty intersection with a list always supplies a maximal run.
theorem runs_nonempty {q : List V} {H : Finset V}
    (h : ∃ x ∈ q, x ∈ H) : (Setup.runs q H).Nonempty := by
  classical
  have hex : ∃ i, ∃ hi : i < q.length, q[i] ∈ H := by
    obtain ⟨x, hx, hxH⟩ := h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i, hi, hxH⟩
  let i := Nat.find hex
  obtain ⟨hi, hiH⟩ := Nat.find_spec hex
  have hiex : i < q.length := hi
  have hjex : ∃ j, i < j ∧ (∀ hj : j < q.length, q[j] ∉ H) :=
    ⟨q.length, hiex, by omega⟩
  let j := Nat.find hjex
  obtain ⟨hij, hjH⟩ := Nat.find_spec hjex
  have hjle : j ≤ q.length := Nat.find_min' hjex ⟨hiex, by omega⟩
  unfold Setup.runs
  refine ⟨(i, j), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩
  · refine ⟨hij, hjle, ?_, ?_, hjH⟩
    · intro k hk hik hkj
      by_cases hki : k = i
      · subst k; exact hiH
      · by_contra hkH
        have : j ≤ k := Nat.find_min' hjex ⟨by omega, fun _ => hkH⟩
        omega
    · intro k hk hki hkH
      have : i ≤ k := Nat.find_min' hex ⟨hk, hkH⟩
      omega

theorem component_block_pos (s : Setup G) {H : Finset V} (hH : H ∈ s.Hs) :
    0 < s.b H := by
  have hcomp : IsComponent G s.P H := (Finset.mem_filter.mp hH).2
  obtain ⟨x, hx⟩ := hcomp.2.1.nonempty
  apply Finset.card_pos.mpr
  exact runs_nonempty ⟨x, List.mem_toFinset.mp (endSet_subset (hcomp.1 hx)), hx⟩

-- lem:f-rigid, sec1_foundations.tex:197–203, all assertions.
theorem interval_rigidity (s : Setup G) :
    (∀ t ∈ s.intervals, ∀ q, Closure G s.Q₀ q →
      (s.interval t).IsInfix q ∨ (s.interval t).reverse.IsInfix q) ∧
    (∀ t ∈ s.intervals, ∀ x ∈ (s.interval t).toFinset \ s.portals t,
      ∀ p ∈ s.P, ¬ G.Adj x p) ∧
    (∀ t, s.type2 t → ∀ w u, Ends (s.interval t) w u →
      Disjoint (mask G s.P w) (mask G s.P u)) ∧
    (∀ x ∈ s.Sall, (mask G s.P x).Nonempty) := by
  refine ⟨fun t ht q hq => interval_infix_closure s ht hq,
    fun t ht x hx p hp => interval_interior_no_contact s ht hx hp,
    fun t ht w u hu => interval_portals_disjoint s ht hu, ?_⟩
  intro x hx
  obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp hx
  exact interval_portal_contact s ht hx

-- lem:f-merge, sec1_foundations.tex:263–270: deleted-edge paths are a and b.
theorem two_cycle_sequence (a b : List V) (p q d c : V)
    (ha : PathList G a) (hb : PathList G b) (hea : Ends a p q) (heb : Ends b d c)
    (hna : 3 ≤ a.length) (hnb : 3 ≤ b.length)
    (hd : Disjoint a.toFinset b.toFinset) (hqd : G.Adj q d) (hcp : G.Adj c p) :
    CycleList G (a ++ b) := by
  refine ⟨by simp only [List.length_append]; omega, ?_, ?_⟩
  · refine ⟨by simp [ha.1], ?_, ?_⟩
    · apply List.nodup_append.mpr
      refine ⟨ha.2.1, hb.2.1, ?_⟩
      intro x hx y hy heq
      subst y
      exact Finset.disjoint_left.mp hd (by simpa using hx) (by simpa using hy)
    · apply List.isChain_append.mpr
      refine ⟨ha.2.2, hb.2.2, ?_⟩
      intro x hx y hy
      have hx' : q = x := by simpa [hea.2] using hx
      have hy' : d = y := by simpa [heb.1] using hy
      simpa [← hx', ← hy'] using hqd
  · intro x y hxy
    have hx : p = x := by
      have hh := hxy.1
      simpa [List.head?_append, hea.1] using hh
    have hy : c = y := by
      have hh := hxy.2
      simpa [List.getLast?_append, heb.2] using hh
    simpa [← hx, ← hy] using hcp

theorem two_cycle_merge (F : TwoFactor G) (a b : List V) (p q d c : V)
    (ha : CycleList F.graph a) (hb : CycleList F.graph b)
    (hea : Ends a p q) (heb : Ends b d c)
    (hd : Disjoint a.toFinset b.toFinset) (hqd : G.Adj q d) (hcp : G.Adj c p) :
    ∃ F' : TwoFactor G, F'.count + 1 = F.count := by
  have haG : PathList G a := ⟨ha.2.1.1, ha.2.1.2.1,
    ha.2.1.2.2.imp (fun _ _ h => F.subgraph h)⟩
  have hbG : PathList G b := ⟨hb.2.1.1, hb.2.1.2.1,
    hb.2.1.2.2.imp (fun _ _ h => F.subgraph h)⟩
  obtain ⟨v, r, hr, hs⟩ := cycleList_to_cycle
    (two_cycle_sequence a b p q d c haG hbG hea heb ha.1 hb.1 hd hqd hcp)
  have hclosed : ∀ x ∈ r.support, ∀ y, F.graph.Adj x y → y ∈ r.support := by
    intro x hx y hxy
    apply (hs y).mpr
    rcases List.mem_append.mp ((hs x).mp hx) with hx | hx
    · exact List.mem_append_left _ (factor_cycle_closed F ha hx hxy)
    · exact List.mem_append_right _ (factor_cycle_closed F hb hx hxy)
  obtain ⟨F', he⟩ := F.replace_by_cycle r hr hclosed
  refine ⟨F', component_count_single_merge F.graph F'.graph p d ?_ ?_⟩
  · intro hpd
    have hpa := List.mem_of_mem_head? hea.1
    have hdb := List.mem_of_mem_head? heb.1
    have hda := (factor_cycle_reachable_iff F ha hpa d).mp hpd
    exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hda) (List.mem_toFinset.mpr hdb)
  · intro x y
    have ha' (z : V) : z ∈ a ↔ F.graph.Reachable z p :=
      (factor_cycle_reachable_iff F ha (List.mem_of_mem_head? hea.1) z).symm.trans
        ⟨Reachable.symm, Reachable.symm⟩
    have hb' (z : V) : z ∈ b ↔ F.graph.Reachable z d :=
      (factor_cycle_reachable_iff F hb (List.mem_of_mem_head? heb.1) z).symm.trans
        ⟨Reachable.symm, Reachable.symm⟩
    rw [cycle_replacement_reachable F F' r hclosed he]
    simp only [hs, List.mem_append, ha', hb']
    constructor
    · rintro (h | ⟨hx | hx, hy | hy⟩)
      · exact Or.inl h
      · exact Or.inl (hx.trans hy.symm)
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
      · exact Or.inr (Or.inr ⟨hx, hy⟩)
      · exact Or.inl (hx.trans hy.symm)
    · rintro (h | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl hx, Or.inr hy⟩
      · exact Or.inr ⟨Or.inr hx, Or.inl hy⟩

theorem listEdge_getElem (q : List V) (i : ℕ) (hi : i + 1 < q.length) :
    ListEdge q q[i] q[i + 1] := by
  apply Or.inl
  apply List.mem_iff_getElem.mpr
  refine ⟨i, by simp; omega, ?_⟩
  simp

theorem cycleEdge_mem {q : List V} {x y : V} (h : CycleEdge q x y) : x ∈ q ∧ y ∈ q := by
  rcases h with h | h | h
  · rcases h with h | h
    · obtain ⟨hx, hy⟩ := List.of_mem_zip h
      exact ⟨hx, List.mem_of_mem_tail hy⟩
    · obtain ⟨hy, hx⟩ := List.of_mem_zip h
      exact ⟨List.mem_of_mem_tail hx, hy⟩
  · exact ⟨List.mem_of_mem_head? h.1, List.mem_of_mem_getLast? h.2⟩
  · exact ⟨List.mem_of_mem_getLast? h.2, List.mem_of_mem_head? h.1⟩

theorem cycleList_of_edges {q : List V} (hl : 3 ≤ q.length) (hn : q.Nodup)
    (he : ∀ x y, CycleEdge q x y → G.Adj x y) : CycleList G q := by
  refine ⟨hl, ⟨?_, hn, ?_⟩, ?_⟩
  · intro h; simp [h] at hl
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    exact he _ _ (Or.inl (listEdge_getElem q i hi))
  · intro x y h
    exact he _ _ (Or.inr (Or.inr h))

theorem listEdge_walk {a b : V} (p : G.Walk a b) (x y : V) :
    ListEdge p.support x y ↔ s(x, y) ∈ p.edges := by
  induction p with
  | nil => simp [ListEdge]
  | @cons a c b he p ih =>
    cases p with
    | nil => simp [ListEdge, Sym2.eq_iff, or_comm, and_comm]
    | cons hf p =>
      simp only [Walk.support_cons, Walk.edges_cons, List.tail_cons,
        List.zip_cons_cons, List.mem_cons] at ih ⊢
      simp only [ListEdge, Walk.support_cons, List.tail_cons,
        List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at ih ⊢
      rw [← ih]
      simp [Sym2.eq_iff, ListEdge, or_assoc, or_left_comm, or_comm, and_comm]

theorem factor_cycle_edges (F : TwoFactor G) {q : List V} (hq : CycleList F.graph q)
    {x : V} (hx : x ∈ q) (y : V) : F.graph.Adj x y ↔ CycleEdge q x y := by
  obtain ⟨a, b, p, hp, hpath⟩ := pathList_to_walk hq.2.1
  have he : Ends q a b := by
    rw [← hp]
    exact ⟨by simp [List.head?_eq_some_head], by simp [List.getLast?_eq_some_getLast]⟩
  have hab := hq.2.2 a b he
  have hcycle : (p.cons hab).IsCycle := by
    apply (p.cons_isCycle_iff hab).mpr
    refine ⟨hpath, ?_⟩
    intro hedge
    have hlen := hpath.length_eq_one_of_mem_edges (by simpa [Sym2.eq_swap] using hedge)
    have hsupport := p.length_support
    rw [hp] at hsupport
    have := hq.1
    omega
  have hx' : x ∈ (p.cons hab).toSubgraph.verts := by
    rw [Walk.mem_verts_toSubgraph, Walk.support_cons, hp]
    exact List.mem_cons_of_mem _ hx
  rw [← hcycle.adj_toSubgraph_iff_of_isCycles F.isCycles hx' y,
    Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_cons, List.mem_cons,
    ← listEdge_walk, hp]
  simp only [CycleEdge, Ends, he.1, he.2, Option.some.injEq, Sym2.eq_iff]
  tauto

theorem setup_main_cycle (s : Setup G) :
    CycleList s.factor.graph (none :: s.Q₀.map some) := by
  have hh := close_path_through_none s.cover.path_valid s.path_long
  exact cycleList_of_edges hh.1 hh.2.1.2.1
    (fun x y he => (s.factor_edges x y).mpr (Or.inl he))

theorem setup_residual_cycle (s : Setup G) {c : List V} (hc : c ∈ s.cover.cycles) :
    CycleList s.factor.graph (c.map some) := by
  have hh := cycleList_plus_map (s.cover.cycles_valid c hc)
  exact cycleList_of_edges hh.1 hh.2.1.2.1
    (fun x y he => (s.factor_edges x y).mpr (Or.inr ⟨c, hc, he⟩))

-- Any cycle on precisely the union of two factor components performs the same surgery.
theorem two_cycle_replace (F : TwoFactor G) {a b r : List V}
    (ha : CycleList F.graph a) (hb : CycleList F.graph b)
    (hd : Disjoint a.toFinset b.toFinset) (hr : CycleList G r)
    (hmem : ∀ x, x ∈ r ↔ x ∈ a ∨ x ∈ b) :
    ∃ F' : TwoFactor G, F'.count + 1 = F.count := by
  obtain ⟨p, hp⟩ : ∃ p, p ∈ a := List.exists_mem_of_ne_nil a ha.2.1.1
  obtain ⟨d, hd'⟩ : ∃ d, d ∈ b := List.exists_mem_of_ne_nil b hb.2.1.1
  obtain ⟨v, w, hw, hs⟩ := cycleList_to_cycle hr
  have hs' (x : V) : x ∈ w.support ↔ x ∈ a ∨ x ∈ b := (hs x).trans (hmem x)
  have hclosed : ∀ x ∈ w.support, ∀ y, F.graph.Adj x y → y ∈ w.support := by
    intro x hx y hxy
    apply (hs' y).mpr
    rcases (hs' x).mp hx with hx | hx
    · exact Or.inl (factor_cycle_closed F ha hx hxy)
    · exact Or.inr (factor_cycle_closed F hb hx hxy)
  obtain ⟨F', he⟩ := F.replace_by_cycle w hw hclosed
  refine ⟨F', component_count_single_merge F.graph F'.graph p d ?_ ?_⟩
  · intro hpd
    exact Finset.disjoint_left.mp hd
      (List.mem_toFinset.mpr ((factor_cycle_reachable_iff F ha hp d).mp hpd))
      (List.mem_toFinset.mpr hd')
  · intro x y
    have ha' (z : V) : z ∈ a ↔ F.graph.Reachable z p :=
      (factor_cycle_reachable_iff F ha hp z).symm.trans ⟨Reachable.symm, Reachable.symm⟩
    have hb' (z : V) : z ∈ b ↔ F.graph.Reachable z d :=
      (factor_cycle_reachable_iff F hb hd' z).symm.trans ⟨Reachable.symm, Reachable.symm⟩
    rw [cycle_replacement_reachable F F' w hclosed he]
    simp only [hs', ha', hb']
    constructor
    · rintro (h | ⟨hx | hx, hy | hy⟩)
      · exact Or.inl h
      · exact Or.inl (hx.trans hy.symm)
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
      · exact Or.inr (Or.inr ⟨hx, hy⟩)
      · exact Or.inl (hx.trans hy.symm)
    · rintro (h | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl hx, Or.inr hy⟩
      · exact Or.inr ⟨Or.inr hx, Or.inl hy⟩

theorem setup_cycle_disjoint (s : Setup G) {c : List V} (hc : c ∈ s.cover.cycles) :
    Disjoint s.Q₀.toFinset c.toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (List.nodup_append.mp s.cover.partition).2.2
    x (List.mem_toFinset.mp hx) x (List.mem_flatten.mpr ⟨c, hc, List.mem_toFinset.mp hy⟩) rfl

theorem setup_forbids_spanning_two_cycles (s : Setup G) {c r : List V}
    (hc : c ∈ s.cover.cycles) (hr : PathList G r)
    (hm : ∀ x, x ∈ r ↔ x ∈ s.Q₀ ∨ x ∈ c) : False := by
  have hrl : 2 ≤ r.length := by
    have hsub : s.Q₀ ⊆ r := fun x hx => (hm x).mpr (Or.inl hx)
    have hle := s.cover.path_valid.2.1.length_le_of_subset hsub
    change s.Q₀.length ≤ r.length at hle
    have hl : 2 ≤ s.Q₀.length := s.path_long
    omega
  have hd : Disjoint (none :: s.Q₀.map some).toFinset (c.map some).toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hcy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    have hx' : y ∈ s.Q₀ := by simpa using hx
    exact Finset.disjoint_left.mp (setup_cycle_disjoint s hc)
      (List.mem_toFinset.mpr hx') (List.mem_toFinset.mpr hcy)
  obtain ⟨F', he⟩ := two_cycle_replace s.factor (setup_main_cycle s)
    (setup_residual_cycle s hc) hd (close_path_through_none hr hrl) (by
      intro x
      cases x with
      | none => simp
      | some x => simpa using hm x)
  have hmin := s.minimal F'
  omega

theorem pathList_append {a b : List V} (ha : PathList G a) (hb : PathList G b)
    (hd : Disjoint a.toFinset b.toFinset) {x y : V}
    (hx : a.getLast? = some x) (hy : b.head? = some y) (he : G.Adj x y) :
    PathList G (a ++ b) := by
  refine ⟨by simp [ha.1], ?_, ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨ha.2.1, hb.2.1, ?_⟩
    intro u hu v hv huv
    subst v
    exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr hv)
  · apply List.isChain_append.mpr
    refine ⟨ha.2.2, hb.2.2, ?_⟩
    intro u hu v hv
    have hu' : x = u := by simpa only [hx, Option.mem_some_iff] using hu
    have hv' : y = v := by simpa only [hy, Option.mem_some_iff] using hv
    simpa only [← hu', ← hv'] using he

theorem setup_no_endpoint_outside (s : Setup G) {q : List V}
    (hq : Closure G s.Q₀ q) {v y : V} (hend : q.getLast? = some v)
    (he : G.Adj v y) : y ∈ s.W := by
  by_contra hy
  have hyC : y ∈ s.cover.cycles.flatten := by
    have hh := s.cover.spanning y
    exact (List.mem_append.mp hh).resolve_left (by simpa [Setup.W, Setup.Q₀] using hy)
  obtain ⟨c, hc, hyc⟩ := List.mem_flatten.mp hyC
  obtain ⟨r, hr, hhead, hperm⟩ := cycleList_path_from (s.cover.cycles_valid c hc) hyc
  have hqmem (x : V) : x ∈ q ↔ x ∈ s.Q₀ := by
    have hh := congrArg (fun S : Finset V => x ∈ S) (closure_vertices hq)
    simpa using hh
  have hd : Disjoint q.toFinset r.toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp (setup_cycle_disjoint s hc)
      (List.mem_toFinset.mpr ((hqmem x).mp (List.mem_toFinset.mp hx)))
      (List.mem_toFinset.mpr (hperm.mem_iff.mp (List.mem_toFinset.mp hy)))
  exact setup_forbids_spanning_two_cycles s hc
    (pathList_append (closure_pathList s.cover.path_valid hq) hr hd hend hhead he)
    (fun x => by simp only [List.mem_append, hqmem, hperm.mem_iff])

theorem endpoint_neighbors_mem (s : Setup G) {x : V} (hx : x ∈ s.P)
    {y : V} (he : G.Adj x y) : y ∈ s.W := by
  obtain ⟨q, hq, hend⟩ := endSet_ending hx
  exact setup_no_endpoint_outside s hq hend he

theorem connected_crossing (hc : G.Connected) {S : Finset V}
    (hs : S.Nonempty) (ht : ∃ y, y ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  by_contra hn
  have hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := by
    intro x hx y he
    by_contra hy
    exact hn ⟨x, hx, y, hy, he⟩
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ht
  obtain ⟨w⟩ := hc.preconnected x y
  have hw : ∀ {a b}, G.Walk a b → a ∈ S → b ∈ S := by
    intro a b p
    induction p with
    | nil => exact id
    | cons he p ih => exact fun ha => ih (hclosed _ ha _ he)
  exact hy (hw w hx)

theorem setup_outside_nonempty (s : Setup G) : ∃ y, y ∉ s.W := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil s.cover.cycles s.residual
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil c (s.cover.cycles_valid c hc).2.1.1
  refine ⟨y, ?_⟩
  intro hh
  exact Finset.disjoint_left.mp (setup_cycle_disjoint s hc) hh (List.mem_toFinset.mpr hy)

theorem setup_path_length_three (s : Setup G) : 3 ≤ s.Q₀.length := by
  have hlong : 2 ≤ s.Q₀.length := s.path_long
  by_contra hn
  have hlen : s.Q₀.length = 2 := by omega
  obtain ⟨a, ha, b, hb, he⟩ := connected_crossing s.bad.1
    (by obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s.Q₀ s.cover.path_valid.1
        exact ⟨x, List.mem_toFinset.mpr hx⟩) (setup_outside_nonempty s)
  apply hb
  apply endpoint_neighbors_mem s ?_ he
  obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
  apply closure_endpoint_mem (Closure.base (G := G) (q₀ := s.Q₀))
  have hil : i = 0 ∨ i = 1 := by omega
  rcases hil with rfl | rfl
  · exact Or.inl (by simpa only [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] using congrArg some hia)
  · exact Or.inr (by simpa only [List.getLast?_eq_getElem?, hlen, Nat.reduceSub,
      List.getElem?_eq_getElem hi] using congrArg some hia)

theorem closure_nonclosed (s : Setup G) {q : List V} (hq : Closure G s.Q₀ q)
    {a b : V} (hend : Ends q a b) : ¬ G.Adj a b := by
  intro hab
  have hp := closure_pathList s.cover.path_valid hq
  have hqmem (x : V) : x ∈ q ↔ x ∈ s.Q₀ := by
    have hh := congrArg (fun S : Finset V => x ∈ S) (closure_vertices hq)
    simpa using hh
  have hlen : 3 ≤ q.length := by
    have he := (List.perm_ext_iff_of_nodup hp.2.1 s.cover.path_valid.2.1).mpr hqmem
    rw [he.length_eq]; exact setup_path_length_three s
  have hcycle : CycleList G q := by
    refine ⟨hlen, hp, ?_⟩
    intro x y hxy
    have hx := Option.some.inj (hend.1.symm.trans hxy.1)
    have hy := Option.some.inj (hend.2.symm.trans hxy.2)
    simpa only [← hx, ← hy] using hab.symm
  obtain ⟨x, hx, y, hy, he⟩ := connected_crossing s.bad.1
    (by obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil s.Q₀ s.cover.path_valid.1
        exact ⟨v, List.mem_toFinset.mpr hv⟩) (setup_outside_nonempty s)
  obtain ⟨r, hr, hhead, hperm⟩ := cycleList_path_from hcycle
    ((hqmem x).mpr (List.mem_toFinset.mp hx))
  have hyC : y ∈ s.cover.cycles.flatten :=
    (List.mem_append.mp (s.cover.spanning y)).resolve_left (by simpa [Setup.W, Setup.Q₀] using hy)
  obtain ⟨c, hc, hyc⟩ := List.mem_flatten.mp hyC
  obtain ⟨t, ht, hthead, htperm⟩ := cycleList_path_from (s.cover.cycles_valid c hc) hyc
  have hrmem (v : V) : v ∈ r.reverse ↔ v ∈ s.Q₀ := by
    simp only [List.mem_reverse, hperm.mem_iff, hqmem]
  have hd : Disjoint r.reverse.toFinset t.toFinset := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact Finset.disjoint_left.mp (setup_cycle_disjoint s hc)
      (List.mem_toFinset.mpr ((hrmem v).mp (List.mem_toFinset.mp hv)))
      (List.mem_toFinset.mpr (htperm.mem_iff.mp (List.mem_toFinset.mp hw)))
  exact setup_forbids_spanning_two_cycles s hc
    (pathList_append (reverse_pathList hr) ht hd (by simpa using hhead) hthead he)
    (fun v => by simp only [List.mem_append, hrmem, htperm.mem_iff])

theorem exists_run_index {q : List V} {H : Finset V} {k : ℕ}
    (hk : k < q.length) (hkH : q[k] ∈ H) :
    ∃ i j, Setup.IsRun q H i j ∧ i ≤ k ∧ k < j := by
  have hstart : ∃ i, i ≤ k ∧ ∀ n (hn : n < q.length), i ≤ n → n ≤ k → q[n] ∈ H := by
    refine ⟨k, le_rfl, ?_⟩
    intro n hn hkn hnk
    have he : n = k := by omega
    simpa only [he] using hkH
  let i := Nat.find hstart
  obtain ⟨hik, hiH⟩ := Nat.find_spec hstart
  have hfinish : ∃ j, k < j ∧ ∀ hj : j < q.length, q[j] ∉ H :=
    ⟨q.length, hk, by omega⟩
  let j := Nat.find hfinish
  obtain ⟨hkj, hjH⟩ := Nat.find_spec hfinish
  have hjle : j ≤ q.length := Nat.find_min' hfinish ⟨hk, by omega⟩
  refine ⟨i, j, ⟨by omega, hjle, ?_, ?_, hjH⟩, hik, hkj⟩
  · intro n hn hin hnj
    by_cases hnk : n ≤ k
    · exact hiH n hn hin hnk
    · by_contra hnH
      have hh : j ≤ n := Nat.find_min' hfinish ⟨by omega, fun _ => hnH⟩
      omega
  · intro n hn hni hnH
    have hh : i ≤ n := Nat.find_min' hstart ⟨by omega, by
      intro m hm hnm hmk
      by_cases hmn : m = n
      · simpa only [hmn] using hnH
      · exact hiH m hm (by omega) hmk⟩
    omega

theorem interval_cover (s : Setup G) {x : V} (hx : x ∈ s.W \ s.P) :
    ∃ t ∈ s.intervals, x ∈ s.interval t := by
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp
    (List.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1)
  obtain ⟨i, j, hr, hik, hkj⟩ := exists_run_index hk (hke ▸ hx)
  have hij := hr.1
  have hjle := hr.2.1
  refine ⟨(i, j), Finset.mem_filter.mpr ⟨?_, hr⟩, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · apply List.mem_iff_getElem.mpr
    refine ⟨k - i, by simp [Setup.interval]; omega, ?_⟩
    simpa [Setup.interval, Nat.add_sub_of_le hik] using hke

theorem boundary_mem_portals (s : Setup G) : boundary G s.P ⊆ s.Sall := by
  intro x hx
  obtain ⟨hxP, p, hp, hxp⟩ := (Finset.mem_filter.mp hx).2
  have hxW := endpoint_neighbors_mem s hp hxp.symm
  obtain ⟨t, ht, hxt⟩ := interval_cover s (Finset.mem_sdiff.mpr ⟨hxW, hxP⟩)
  have hxportal : x ∈ s.portals t := by
    by_contra hn
    exact interval_interior_no_contact s ht
      (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hxt, hn⟩) hp hxp
  exact Finset.mem_biUnion.mpr ⟨t, ht, hxportal⟩

-- lem:f-Pclosed, sec1_foundations.tex:224–228.
theorem endpoint_confinement (s : Setup G) :
    (∀ q, Closure G s.Q₀ q → ∀ a b, Ends q a b → ¬ G.Adj a b) ∧
    3 ≤ s.Q₀.length ∧
    (∀ x ∈ s.P, ∀ y, G.Adj x y → y ∈ s.W) ∧
    boundary G s.P ⊆ s.P ∪ s.Sall ∧
    (∀ c ∈ s.cover.cycles, Anticomplete G s.P c.toFinset) := by
  refine ⟨fun q hq a b hend => closure_nonclosed s hq hend,
    setup_path_length_three s, fun x hx y he => endpoint_neighbors_mem s hx he,
    fun x hx => Finset.mem_union_right _ (boundary_mem_portals s hx), ?_⟩
  intro c hc
  have hd := setup_cycle_disjoint s hc
  refine ⟨hd.mono_left endSet_subset, ?_⟩
  intro x hx y hy he
  exact Finset.disjoint_left.mp hd (endpoint_neighbors_mem s hx he) hy

theorem cycleList_mono {H : SimpleGraph V} (hGH : G ≤ H) {q : List V}
    (hq : CycleList G q) : CycleList H q := by
  exact ⟨hq.1, ⟨hq.2.1.1, hq.2.1.2.1, hq.2.1.2.2.imp (fun _ _ h => hGH h)⟩,
    fun x y h => hGH (hq.2.2 x y h)⟩

theorem factor_component_list (F : TwoFactor G) (C : F.graph.ConnectedComponent)
    (v : V) (hv : v ∈ C.supp) :
    ∃ q, CycleList F.graph q ∧ q.head? = some v ∧ ∀ x, x ∈ q ↔ x ∈ C.supp := by
  exact CoverProof.factor_component_cycle F.graph ⟨F.graph, le_rfl, F.regular⟩ C v hv

-- Serialize an arbitrary factor before selecting the minimum one.
theorem cover_with_factor_edges (F : TwoFactor (plus G)) :
    ∃ C : Cover G, 2 ≤ C.path.length ∧ ∀ x y, F.graph.Adj x y ↔
      CycleEdge (none :: C.path.map some) x y ∨
        ∃ c ∈ C.cycles, CycleEdge (c.map some) x y := by
  classical
  let C₀ := F.graph.connectedComponentMk none
  obtain ⟨l₀, hl₀, hhead, hmem₀⟩ := factor_component_list F C₀ none rfl
  have hform : l₀ = none :: l₀.tail := by
    cases l₀ with
    | nil => simp at hhead
    | cons a l => simp only [List.head?_cons, Option.some.injEq] at hhead; simp [hhead]
  have hn : none ∉ l₀.tail := by
    have h := hl₀.2.1.2.1
    rw [hform, List.nodup_cons] at h
    exact h.1
  obtain ⟨p, hp⟩ := CoverProof.list_eq_map_some l₀.tail hn
  have hform' : l₀ = none :: p.map some := by rw [hp]; exact hform
  have hpLong : 2 ≤ p.length := by
    have hh := hl₀.1
    rw [hform'] at hh
    simpa using hh
  have hpvalid : PathList G p := by
    apply CoverProof.pathList_of_map_some
    rw [hp]
    refine ⟨?_, hl₀.2.1.2.1.tail, ?_⟩
    · intro hh
      have := hl₀.1
      rw [hform, hh] at this
      simp at this
    · exact hl₀.2.1.2.2.tail.imp (fun _ _ h => F.subgraph h)
  have pmem (v : V) : v ∈ p ↔ some v ∈ C₀.supp := by
    simpa [hform'] using hmem₀ (some v)
  let T := {C : F.graph.ConnectedComponent // C ≠ C₀}
  have hex : ∀ C : T, ∃ q : List V, CycleList F.graph (q.map some) ∧
      ∀ v, v ∈ q ↔ some v ∈ C.val.supp := by
    intro C
    obtain ⟨v, hv⟩ := C.val.nonempty_supp
    obtain ⟨l, hl, _, hmem⟩ := factor_component_list F C.val v hv
    have hn : none ∉ l := by
      intro h
      exact C.property (ConnectedComponent.eq_of_common_vertex ((hmem none).mp h)
        (show none ∈ C₀.supp from rfl))
    obtain ⟨q, hq⟩ := CoverProof.list_eq_map_some l hn
    refine ⟨q, hq ▸ hl, ?_⟩
    intro v
    simpa [← hq] using hmem (some v)
  choose q hq hmem using hex
  let ts : List T := Finset.univ.toList
  let qs := ts.map q
  have hvalid : ∀ l ∈ qs, CycleList G l := by
    intro l hl
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hl
    exact CoverProof.cycleList_of_map_some G (q C) (cycleList_mono F.subgraph (hq C))
  have hnd : qs.flatten.Nodup := by
    apply List.nodup_flatten.mpr
    refine ⟨fun l hl => (hvalid l hl).2.1.2.1, ?_⟩
    apply List.pairwise_map.mpr
    apply (Finset.nodup_toList (Finset.univ : Finset T)).imp
    intro C D hne v hv hw
    exact hne (Subtype.ext (ConnectedComponent.eq_of_common_vertex
      ((hmem C v).mp hv) ((hmem D v).mp hw)))
  have hpart : (p ++ qs.flatten).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨hpvalid.2.1, hnd, ?_⟩
    intro v hv hw
    obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hw
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hl
    exact C.property (ConnectedComponent.eq_of_common_vertex ((hmem C v).mp hvl) ((pmem v).mp hv))
  have hspan : ∀ v, v ∈ p ++ qs.flatten := by
    intro v
    by_cases hv : F.graph.connectedComponentMk (some v) = C₀
    · exact List.mem_append_left _ ((pmem v).mpr hv)
    · apply List.mem_append_right
      apply List.mem_flatten.mpr
      let C : T := ⟨F.graph.connectedComponentMk (some v), hv⟩
      exact ⟨q C, List.mem_map.mpr ⟨C, by simp [ts], rfl⟩, (hmem C v).mpr rfl⟩
  refine ⟨⟨p, qs, hpvalid, hvalid, hpart, hspan⟩, hpLong, ?_⟩
  intro x y
  change F.graph.Adj x y ↔ CycleEdge (none :: p.map some) x y ∨
    ∃ c ∈ qs, CycleEdge (c.map some) x y
  constructor
  · intro hxy
    by_cases hx : x ∈ C₀.supp
    · exact Or.inl (hform' ▸ (factor_cycle_edges F hl₀ ((hmem₀ x).mpr hx) y).mp hxy)
    · have hxnone : x ≠ none := by intro he; subst x; exact hx rfl
      cases x with
      | none => exact (hxnone rfl).elim
      | some v =>
        let C : T := ⟨F.graph.connectedComponentMk (some v), hx⟩
        have hvc : some v ∈ (q C).map some := by
          exact List.mem_map.mpr ⟨v, (hmem C v).mpr rfl, rfl⟩
        exact Or.inr ⟨q C, List.mem_map.mpr ⟨C, by simp [ts], rfl⟩,
          (factor_cycle_edges F (hq C) hvc y).mp hxy⟩
  · rintro (h | ⟨c, hc, he⟩)
    · have h' : CycleEdge l₀ x y := hform'.symm ▸ h
      exact (factor_cycle_edges F hl₀ (cycleEdge_mem h').1 y).mpr h'
    · obtain ⟨C, _, rfl⟩ := List.mem_map.mp hc
      exact (factor_cycle_edges F (hq C) (cycleEdge_mem he).1 y).mpr he

-- Setup construction: sec1_foundations.tex:28–37.
theorem setup_exists (h : Counterexample G) : Nonempty (Setup G) := by
  obtain ⟨F, hF⟩ := TwoFactor.exists_minimum
    (factor_exists h.1 (by rw [h.2.1]) (by have := h.2.2.1; rw [h.2.1]; omega))
  obtain ⟨C, hlong, hedges⟩ := cover_with_factor_edges F
  have hres : C.cycles ≠ [] := by
    intro he
    apply h.2.2.2
    apply spanning_pathList_traceable C.path_valid
    intro v
    simpa [he] using C.spanning v
  exact ⟨⟨h, F, hF, C, hlong, hres, hedges⟩⟩

-- A rotation at a nonsuffix block end would expose another vertex of that component.
theorem nonsuffix_block_nonadjacent (s : Setup G) {H : Finset V} (hH : H ∈ s.Hs)
    {q : List V} (hq : Closure G s.Q₀ q) {v : V} (hv : v ∈ H)
    (hend : q.getLast? = some v) {i j : ℕ} (hr : Setup.IsRun q H i j)
    (hj : j < q.length) (hj' : j - 1 < q.length) : ¬ G.Adj q[j - 1] v := by
  intro he
  have hc : IsComponent G s.P H := (Finset.mem_filter.mp hH).2
  have hij := hr.1
  have hendP : v ∈ s.P := hc.1 hv
  have hlast : q[q.length - 1] = v := by
    simpa only [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show q.length - 1 < q.length by omega),
      Option.some.injEq] using hend
  have hlegal : (j - 1) + 2 < q.length := by
    by_contra hn
    have heq : j = q.length - 1 := by omega
    have heq' : q[j] = v := by simpa only [heq] using hlast
    exact hr.2.2.2.2 hj (heq' ▸ hv)
  have hsucc : q[j] ∈ s.P := by
    have hh := rotation_successor_mem hq hlegal (by simpa only [hlast] using he)
    have heq : j - 1 + 1 = j := by omega
    simpa only [heq, Setup.P] using hh
  have hright : q[j - 1] ∈ H := hr.2.2.1 _ hj' (by omega) (by omega)
  have hedge := List.isChain_iff_getElem.mp (closure_pathList s.cover.path_valid hq).2.2
    (j - 1) (by omega)
  have heq : j - 1 + 1 = j := by omega
  have hedge' : G.Adj q[j - 1] q[j] := by simpa only [heq] using hedge
  exact hr.2.2.2.2 hj (hc.2.2 _ hright _ hsucc hedge')

theorem run_reverse {q : List V} {H : Finset V} {i j : ℕ}
    (h : Setup.IsRun q H i j) :
    Setup.IsRun q.reverse H (q.length - j) (q.length - i) := by
  have hij := h.1
  have hj := h.2.1
  refine ⟨by omega, by simp, ?_, ?_, ?_⟩
  · intro k hk hleft hright
    have hk' : k < q.length := by simpa using hk
    simpa only [List.getElem_reverse] using
      h.2.2.1 (q.length - 1 - k) (by omega) (by omega) (by omega)
  · intro k hk hki
    have hk' : k < q.length := by simpa using hk
    have hj' : j < q.length := by omega
    have heq : q.length - 1 - k = j := by omega
    simpa only [List.getElem_reverse, heq] using h.2.2.2.2 hj'
  · intro hk
    have hi : 0 < i := by simp only [List.length_reverse] at hk; omega
    have hidx : i - 1 < q.length := by omega
    have heq : q.length - 1 - (q.length - i) = i - 1 := by omega
    simpa only [List.getElem_reverse, heq] using h.2.2.2.1 (i - 1) hidx (by omega)

theorem blocks_reverse (H : Finset V) (q : List V) :
    Setup.blocks H q.reverse = Setup.blocks H q := by
  classical
  symm
  unfold Setup.blocks
  apply Finset.card_bij (fun t _ => (q.length - t.2, q.length - t.1))
  · intro t ht
    have hr := run_reverse (Finset.mem_filter.mp ht).2
    apply Finset.mem_filter.mpr
    refine ⟨?_, hr⟩
    apply Finset.mem_product.mpr
    constructor <;> simp only [Finset.mem_range, List.length_reverse] <;> omega
  · intro t ht u hu he
    have ht' : Setup.IsRun q H t.1 t.2 := (Finset.mem_filter.mp ht).2
    have hu' : Setup.IsRun q H u.1 u.2 := (Finset.mem_filter.mp hu).2
    have ht₁ := ht'.1
    have ht₂ := ht'.2.1
    have hu₁ := hu'.1
    have hu₂ := hu'.2.1
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    apply Prod.ext <;> dsimp at h₁ h₂ ⊢ <;> omega
  · intro t ht
    have ht' : Setup.IsRun q.reverse H t.1 t.2 := (Finset.mem_filter.mp ht).2
    have ht₁ := ht'.1
    have ht₂ : t.2 ≤ q.length := by simpa using ht'.2.1
    have hr := run_reverse ht'
    refine ⟨(q.length - t.2, q.length - t.1), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨?_, by simpa using hr⟩
      apply Finset.mem_product.mpr
      constructor <;> simp only [Finset.mem_range] <;> omega
    · apply Prod.ext <;> dsimp <;> omega

-- Count maximal runs by their last index.  This avoids choosing an ordering of blocks.
private def inMask (H : Finset V) (o : Option V) : Prop :=
  ∃ x, o = some x ∧ x ∈ H

private noncomputable def runEnds (H : Finset V) (q : List V) : Finset ℕ :=
  (Finset.range q.length).filter fun i => inMask H q[i]? ∧ ¬ inMask H q[i + 1]?

private theorem blocks_eq_runEnds (H : Finset V) (q : List V) :
    Setup.blocks H q = (runEnds H q).card := by
  unfold Setup.blocks
  apply Finset.card_bij (fun t _ => t.2 - 1)
  · intro t ht
    have hr : Setup.IsRun q H t.1 t.2 := (Finset.mem_filter.mp ht).2
    have h₁ := hr.1
    have h₂ := hr.2.1
    have hk : t.2 - 1 < q.length := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hk, ?_, ?_⟩
    · exact ⟨q[t.2 - 1], List.getElem?_eq_getElem hk,
        hr.2.2.1 _ hk (by omega) (by omega)⟩
    · rintro ⟨x, hx, hxH⟩
      have heq : t.2 - 1 + 1 = t.2 := by omega
      rw [heq] at hx
      by_cases hj : t.2 < q.length
      · rw [List.getElem?_eq_getElem hj] at hx
        exact hr.2.2.2.2 hj (Option.some.inj hx ▸ hxH)
      · simp [List.getElem?_eq_none (by omega : q.length ≤ t.2)] at hx
  · intro t ht u hu he
    have ht' : Setup.IsRun q H t.1 t.2 := (Finset.mem_filter.mp ht).2
    have hu' : Setup.IsRun q H u.1 u.2 := (Finset.mem_filter.mp hu).2
    have h₁ := ht'.1
    have h₂ := hu'.1
    have hj : t.2 = u.2 := by omega
    have hh := run_eq_of_overlap ht' hu' (n := t.2 - 1)
      (by omega) (by omega) (by omega) (by omega)
    exact Prod.ext hh.1 hh.2
  · intro k hk
    obtain ⟨hk, hmem, hnext⟩ := Finset.mem_filter.mp hk
    have hk : k < q.length := Finset.mem_range.mp hk
    obtain ⟨x, hx, hxH⟩ := hmem
    rw [List.getElem?_eq_getElem hk] at hx
    have hkH : q[k] ∈ H := Option.some.inj hx ▸ hxH
    obtain ⟨i, j, hr, hik, hkj⟩ := exists_run_index hk hkH
    have hj : j = k + 1 := by
      by_contra hn
      have hbound : k + 1 < q.length := by have := hr.2.1; omega
      exact hnext ⟨q[k + 1], List.getElem?_eq_getElem hbound,
        hr.2.2.1 _ hbound (by omega) (by omega)⟩
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨?_, hr⟩, by dsimp; omega⟩
    have h₁ := hr.1
    have h₂ := hr.2.1
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩

private noncomputable def endCount (H : Finset V) (q : List V) : ℕ :=
  ∑ i ∈ Finset.range q.length, if inMask H q[i]? ∧ ¬ inMask H q[i + 1]? then 1 else 0

private theorem blocks_eq_endCount (H : Finset V) (q : List V) :
    Setup.blocks H q = endCount H q := by
  rw [blocks_eq_runEnds]
  simp only [runEnds, endCount, Finset.card_filter]

private theorem endCount_nil (H : Finset V) : endCount H [] = 0 := by
  simp [endCount]

private theorem endCount_cons (H : Finset V) (a : V) (q : List V) :
    endCount H (a :: q) = endCount H q +
      if a ∈ H ∧ ¬ inMask H q.head? then 1 else 0 := by
  simp only [endCount, List.length_cons, Finset.sum_range_succ',
    List.getElem?_cons_zero, List.getElem?_cons_succ, ← List.head?_eq_getElem?]
  have hs : inMask H (some a) ↔ a ∈ H := by simp [inMask]
  simp only [List.head?_cons, hs, Nat.add_comm]

private theorem endCount_append (H : Finset V) (a b : List V) :
    endCount H (a ++ b) +
      (if inMask H a.getLast? ∧ inMask H b.head? then 1 else 0) =
      endCount H a + endCount H b := by
  induction a with
  | nil => simp [endCount_nil, inMask]
  | cons x a ih =>
    cases a with
    | nil =>
      simp only [List.singleton_append, endCount_cons, endCount_nil,
        List.getLast?_singleton, List.head?_nil]
      have hs : inMask H (some x) ↔ x ∈ H := by simp [inMask]
      have hn : ¬ inMask H none := by simp [inMask]
      simp only [hs, hn, not_false_eq_true, and_true, zero_add]
      by_cases hx : x ∈ H <;> by_cases hb : inMask H b.head? <;> simp_all <;> omega
    | cons y a =>
      rw [List.cons_append, endCount_cons, endCount_cons]
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons] at ih ⊢
      simp_all [inMask]
      omega

private theorem blocks_append (H : Finset V) (a b : List V) :
    Setup.blocks H (a ++ b) +
      (if inMask H a.getLast? ∧ inMask H b.head? then 1 else 0) =
      Setup.blocks H a + Setup.blocks H b := by
  simpa only [blocks_eq_endCount] using endCount_append H a b

theorem blocks_rotation (s : Setup G) {H : Finset V} (hH : H ∈ s.Hs)
    {q : List V} (hq : Closure G s.Q₀ q) (i : ℕ) (hi : i + 2 < q.length)
    (he : G.Adj q[i] q[q.length - 1]) :
    Setup.blocks H (rotate q i) = Setup.blocks H q := by
  have hc : IsComponent G s.P H := (Finset.mem_filter.mp hH).2
  have hs : q[i + 1] ∈ s.P := rotation_successor_mem hq hi he
  have hv : q[q.length - 1] ∈ s.P := closure_endpoint_mem hq
    (Or.inr (by simp [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show q.length - 1 < q.length by omega)]))
  have ha := blocks_append H (q.take (i + 1)) (q.drop (i + 1))
  have hb := blocks_append H (q.take (i + 1)) (q.drop (i + 1)).reverse
  have hpivot : (q.take (i + 1)).getLast? = some q[i] := by
    simp [List.getLast?_take, List.getElem?_eq_getElem (show i < q.length by omega)]
  have hsucc : (q.drop (i + 1)).head? = some q[i + 1] := by
    simp [List.getElem?_eq_getElem (show i + 1 < q.length by omega)]
  have hlast : (q.drop (i + 1)).reverse.head? = some q[q.length - 1] := by
    rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega),
      List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  rw [List.take_append_drop, hpivot, hsucc] at ha
  rw [blocks_reverse, hpivot, hlast] at hb
  have hsame : (inMask H (some q[i]) ∧ inMask H (some q[i + 1])) ↔
      (inMask H (some q[i]) ∧ inMask H (some q[q.length - 1])) := by
    simp only [inMask, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨hp, _⟩
      exact ⟨hp, hc.2.2 _ hp _ hv he⟩
    · rintro ⟨hp, _⟩
      have hedge := List.isChain_iff_getElem.mp (closure_pathList s.cover.path_valid hq).2.2
        i (by omega)
      exact ⟨hp, hc.2.2 _ hp _ hs hedge⟩
  simp only [hsame] at ha
  change Setup.blocks H (q.take (i + 1) ++ (q.drop (i + 1)).reverse) = _
  omega

private theorem component_end_sum (S : Finset V) (x : V) (o : Option V)
    (he : ∀ y, o = some y → G.Adj x y) :
    (∑ H ∈ components G S, if x ∈ H ∧ ¬ inMask H o then 1 else 0) =
      if x ∈ S ∧ ¬ inMask S o then 1 else 0 := by
  by_cases hx : x ∈ S
  · obtain ⟨H, hH, hxH⟩ := CoverProof.component_cover S x hx
    have hc : IsComponent G S H := (Finset.mem_filter.mp hH).2
    have ho : inMask H o ↔ inMask S o := by
      constructor
      · rintro ⟨y, hy, hyH⟩; exact ⟨y, hy, hc.1 hyH⟩
      · rintro ⟨y, hy, hyS⟩; exact ⟨y, hy, hc.2.2 x hxH y hyS (he y hy)⟩
    rw [Finset.sum_eq_single H]
    · simp only [hxH, hx, true_and, ho]
    · intro K hK hne
      have hn : x ∉ K := fun hxK =>
        Finset.disjoint_left.mp ((CoverProof.components_partition G S).2 hK hH hne) hxK hxH
      simp [hn]
    · exact fun hn => (hn hH).elim
  · rw [if_neg (by tauto)]
    apply Finset.sum_eq_zero
    intro H hH
    have hn : x ∉ H := fun h => hx ((Finset.mem_filter.mp hH).2.1 h)
    simp [hn]

-- Consecutive P-vertices lie in the same component, so component ends partition P-ends.
theorem blocks_components (S : Finset V) {q : List V} (hq : q.IsChain G.Adj) :
    (∑ H ∈ components G S, Setup.blocks H q) = Setup.blocks S q := by
  simp only [blocks_eq_endCount, endCount]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hi : i < q.length := Finset.mem_range.mp hi
  have hs (H : Finset V) : inMask H q[i]? ↔ q[i] ∈ H := by
    simp [List.getElem?_eq_getElem hi, inMask]
  simp only [hs]
  apply component_end_sum S q[i] q[i + 1]?
  intro y hy
  have hj : i + 1 < q.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hy
    contradiction
  rw [List.getElem?_eq_getElem hj] at hy
  simpa only [← Option.some.inj hy] using List.isChain_iff_getElem.mp hq i hj

private theorem endCount_complement (W H : Finset V) (q : List V)
    (hq : ∀ x ∈ q, x ∈ W) :
    endCount H q + (if inMask (W \ H) q.head? then 1 else 0) =
      endCount (W \ H) q + (if inMask H q.getLast? then 1 else 0) := by
  induction q with
  | nil => simp [endCount_nil, inMask]
  | cons a q ih =>
    have ha : a ∈ W := hq a (by simp)
    have ih := ih (fun x hx => hq x (by simp [hx]))
    cases q with
    | nil =>
      simp [endCount_cons, endCount_nil, inMask, ha, Nat.add_comm]
    | cons b q =>
      have hb : b ∈ W := hq b (by simp)
      rw [endCount_cons H a, endCount_cons (W \ H) a]
      simp only [List.head?_cons, List.getLast?_cons_cons] at ih ⊢
      simp only [inMask, Option.some.injEq, exists_eq_left', Finset.mem_sdiff, ha, hb,
        true_and] at ih ⊢
      by_cases haH : a ∈ H <;> by_cases hbH : b ∈ H <;> simp_all <;> omega

theorem interval_block_count (s : Setup G) :
    s.intervals.card + 1 = ∑ H ∈ s.Hs, s.b H := by
  have h := endCount_complement s.W s.P s.Q₀ (fun x hx => List.mem_toFinset.mpr hx)
  have hn := s.cover.path_valid.1
  let a := s.Q₀.head hn
  have ha : s.Q₀.head? = some a := List.head?_eq_some_head hn
  have hhead : inMask s.P s.Q₀.head? := by
    exact ⟨a, ha, closure_endpoint_mem Closure.base (Or.inl ha)⟩
  have hlast : inMask s.P s.Q₀.getLast? := by
    exact ⟨s.Q₀.getLast hn, List.getLast?_eq_some_getLast hn,
      closure_endpoint_mem Closure.base (Or.inr (List.getLast?_eq_some_getLast hn))⟩
  have hnot : ¬ inMask (s.W \ s.P) s.Q₀.head? := by
    rintro ⟨b, hb, hbW⟩
    have heq := Option.some.inj (ha.symm.trans hb)
    exact (Finset.mem_sdiff.mp hbW).2 (heq ▸ (closure_endpoint_mem Closure.base (Or.inl ha)))
  simp only [hnot, hlast, if_false, if_true, Nat.add_zero] at h
  have hc := blocks_components s.P (q := s.Q₀) s.cover.path_valid.2.2
  change _ = ∑ H ∈ components G s.P, Setup.blocks H s.Q₀
  rw [hc]
  change Setup.blocks (s.W \ s.P) s.Q₀ + 1 = _
  simpa only [blocks_eq_endCount] using h.symm

-- lem:f-inv, sec1_foundations.tex:277–282.
theorem block_invariance (s : Setup G) :
    (∀ H ∈ s.Hs, ∀ q, Closure G s.Q₀ q → Setup.blocks H q = s.b H) ∧
    (∀ H ∈ s.Hs, ∀ q, Closure G s.Q₀ q → ∀ v ∈ H,
      q.getLast? = some v → ∀ i j, Setup.IsRun q H i j → j < q.length →
        ∀ hj : j - 1 < q.length, ¬ G.Adj q[j - 1] v) ∧
    s.intervals.card + 1 = ∑ H ∈ s.Hs, s.b H := by
  refine ⟨?_, ?_, ?_⟩
  · intro H hH q hq
    induction hq with
    | base => rfl
    | @step q r hq hm ih =>
      cases hm with
      | reverse => simpa only [blocks_reverse] using ih
      | rotation i hi he => exact (blocks_rotation s hH hq i hi he).trans ih
  · intro H hH q hq v hv hend i j hr hj hj'
    exact nonsuffix_block_nonadjacent s hH hq hv hend hr hj hj'
  · exact interval_block_count s

-- A suffix is unique; two or more blocks therefore supply a nonsuffix block.
theorem exists_nonsuffix_run {H : Finset V} {q : List V}
    (hb : 2 ≤ Setup.blocks H q) :
    ∃ i j, Setup.IsRun q H i j ∧ j < q.length := by
  by_contra hn
  have hend : ∀ t ∈ Setup.runs q H, t.2 = q.length := by
    intro t ht
    have hr : Setup.IsRun q H t.1 t.2 := (Finset.mem_filter.mp ht).2
    have := hr.2.1
    have : ¬ t.2 < q.length := fun hj => hn ⟨t.1, t.2, hr, hj⟩
    omega
  have hcard : (Setup.runs q H).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t ht u hu
    have ht' : Setup.IsRun q H t.1 t.2 := (Finset.mem_filter.mp ht).2
    have hu' : Setup.IsRun q H u.1 u.2 := (Finset.mem_filter.mp hu).2
    have htend := hend t ht
    have huend := hend u hu
    have htlt := ht'.1
    have hult := hu'.1
    have he := run_eq_of_overlap ht' hu' (n := q.length - 1)
      (by omega) (by omega) (by omega) (by omega)
    exact Prod.ext he.1 he.2
  change 2 ≤ (Setup.runs q H).card at hb
  omega

theorem clique_one_block (s : Setup G) (H : Finset V) (hH : H ∈ s.Hs)
    (hc : Clique G H) : s.b H = 1 := by
  have hpos := component_block_pos s hH
  by_contra hn
  have hb : 2 ≤ s.b H := by omega
  have hcomp : IsComponent G s.P H := (Finset.mem_filter.mp hH).2
  obtain ⟨v, hv⟩ := CoverProof.component_nonempty hH
  obtain ⟨q, hq, hend⟩ := endSet_ending (hcomp.1 hv)
  have hbq : 2 ≤ Setup.blocks H q := by rw [(block_invariance s).1 H hH q hq]; exact hb
  obtain ⟨i, j, hr, hj⟩ := exists_nonsuffix_run hbq
  have hij := hr.1
  have hidx : j - 1 < q.length := by omega
  have hx : q[j - 1] ∈ H := hr.2.2.1 _ hidx (by omega) (by omega)
  have hne : q[j - 1] ≠ v := by
    intro heq
    have hl : q[q.length - 1] = v := by
      simpa only [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (show q.length - 1 < q.length by omega), Option.some.injEq] using hend
    have he := (List.Nodup.getElem_inj_iff (closure_pathList s.cover.path_valid hq).2.1).mp
      (heq.trans hl.symm)
    omega
  exact nonsuffix_block_nonadjacent s hH hq hv hend hr hj hidx (hc _ hx _ hv hne)

theorem connectedOn_crossing {H A : Finset V} (hc : ConnectedOn G H)
    (hAH : A ⊆ H) (ha : A.Nonempty) (hb : (H \ A).Nonempty) :
    ∃ a ∈ A, ∃ b ∈ H \ A, G.Adj a b := by
  by_contra hn
  have hclosed : ∀ a ∈ A, ∀ b ∈ H, G.Adj a b → b ∈ A := by
    intro a ha b hb he
    by_contra hn'
    exact hn ⟨a, ha, b, Finset.mem_sdiff.mpr ⟨hb, hn'⟩, he⟩
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have hw : ∀ {u v : ↥(H : Set V)}, (G.induce (H : Set V)).Walk u v → u.val ∈ A → v.val ∈ A := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u v w he p ih => exact fun hu => ih (hclosed _ hu _ v.property he)
  obtain ⟨p⟩ := hc.preconnected ⟨a, hAH ha⟩ ⟨b, (Finset.mem_sdiff.mp hb).1⟩
  exact (Finset.mem_sdiff.mp hb).2 (hw p ha)

theorem join_complement_disconnected {H : Finset V} (hj : IsJoin G H) :
    ¬ ConnectedOn Gᶜ H := by
  rintro hc
  obtain ⟨A, B, ha, hb, hd, hab, he⟩ := hj
  have hAH : A ⊆ H := by rw [← hab]; exact Finset.subset_union_left
  have hB : (H \ A).Nonempty := by
    obtain ⟨b, hb⟩ := hb
    exact ⟨b, Finset.mem_sdiff.mpr ⟨hab ▸ Finset.mem_union_right A hb,
      fun ha => Finset.disjoint_left.mp hd ha hb⟩⟩
  obtain ⟨a, ha, b, hb, hedge⟩ := connectedOn_crossing hc hAH ha hB
  have hbB : b ∈ B := by
    have hh := (Finset.mem_sdiff.mp hb).1
    rw [← hab, Finset.mem_union] at hh
    exact hh.resolve_left (Finset.mem_sdiff.mp hb).2
  exact hedge.2 (he a ha b hbB)

-- Between distinct complement components all original graph edges are present.
theorem complement_component_complete {S C : Finset V} (hC : C ∈ components Gᶜ S) :
    CompleteTo G C (S \ C) := by
  have hc : IsComponent Gᶜ S C := (Finset.mem_filter.mp hC).2
  intro a ha b hb
  by_contra hn
  have hne : a ≠ b := fun he => (Finset.mem_sdiff.mp hb).2 (he ▸ ha)
  exact (Finset.mem_sdiff.mp hb).2 (hc.2.2 a ha b (Finset.mem_sdiff.mp hb).1 ⟨hne, hn⟩)

-- The paper's mixed-complement-component construction of (v,a,c,b).
-- Maximizing the intermediate join makes the induction's extension step explicit.
theorem connected_nonjoin_path_four {H : Finset V} (hc : ConnectedOn G H)
    (hcard : 2 ≤ H.card) (hnj : ¬ IsJoin G H) :
    ∃ q : List V, InducedPath G q ∧ q.length = 4 ∧ q.toFinset ⊆ H := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < H.card by omega)
  have hsingle : ({a} : Finset V) ⊆ H := by simpa
  have hother : (H \ {a}).Nonempty := ⟨b, by simp [hb, Ne.symm hab]⟩
  obtain ⟨a', ha', b', hb', hedge⟩ := connectedOn_crossing hc hsingle (by simp) hother
  have hpair : IsJoin G {a', b'} := by
    refine ⟨{a'}, {b'}, by simp, by simp, ?_, by simp, ?_⟩
    · simpa using hedge.ne
    · simpa [CompleteTo] using hedge
  let J := H.powerset.filter (IsJoin G)
  have hJ : J.Nonempty := by
    refine ⟨{a', b'}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hpair⟩⟩
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro (hsingle ha') (Finset.mem_sdiff.mp hb').1
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image J Finset.card hJ
  obtain ⟨hSH, hjoin⟩ := Finset.mem_filter.mp hS
  have hSH : S ⊆ H := Finset.mem_powerset.mp hSH
  have hSne : S.Nonempty := by
    obtain ⟨A, B, ha, _, _, hab, _⟩ := hjoin
    exact ha.mono (by rw [← hab]; exact Finset.subset_union_left)
  have hproper : S ≠ H := fun he => hnj (he ▸ hjoin)
  have hout : (H \ S).Nonempty := Finset.sdiff_nonempty.mpr
    (fun hh => hproper (Finset.Subset.antisymm hSH hh))
  obtain ⟨u, hu, v, hv, huv⟩ := connectedOn_crossing hc hSH hSne hout
  have hvS := (Finset.mem_sdiff.mp hv).2
  have hnoinsert : ¬ IsJoin G (insert v S) := by
    intro hh
    have hmem : insert v S ∈ J := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset (Finset.mem_sdiff.mp hv).1 hSH), hh⟩
    have hle := hmax _ hmem
    rw [Finset.card_insert_of_notMem hvS] at hle
    omega
  have hmiss : ∀ C ∈ components Gᶜ S, ∃ c ∈ C, ¬ G.Adj v c := by
    intro C hC
    by_contra hn
    have hall : ∀ c ∈ C, G.Adj v c := by simpa only [not_exists, not_and, not_not] using hn
    have hCS := (Finset.mem_filter.mp hC).2.1
    apply hnoinsert
    refine ⟨C, insert v S \ C, CoverProof.component_nonempty hC, ?_, ?_, ?_, ?_⟩
    · exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun hh => hvS (hCS hh)⟩⟩
    · exact Finset.disjoint_left.mpr (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 h₁)
    · exact Finset.union_sdiff_of_subset (hCS.trans (Finset.subset_insert _ _))
    · intro c hc d hd
      rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hd).1 with rfl | hdS
      · exact (hall c hc).symm
      · exact complement_component_complete hC c hc d
          (Finset.mem_sdiff.mpr ⟨hdS, (Finset.mem_sdiff.mp hd).2⟩)
  obtain ⟨C, hC, huC⟩ := CoverProof.component_cover (G := Gᶜ) S u hu
  have hCS := (Finset.mem_filter.mp hC).2.1
  have hCconn := (Finset.mem_filter.mp hC).2.2.1
  obtain ⟨w, hwC, hvw⟩ := hmiss C hC
  let A := mask G C v
  have hA : A ⊆ C := Finset.filter_subset _ _
  have hAnon : A.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨huC, huv.symm⟩⟩
  have hCA : (C \ A).Nonempty := ⟨w, Finset.mem_sdiff.mpr ⟨hwC, by simp [A, mask, hvw]⟩⟩
  obtain ⟨a, haA, b, hbCA, habC⟩ := connectedOn_crossing hCconn hA hAnon hCA
  have haC : a ∈ C := hA haA
  have hbC := (Finset.mem_sdiff.mp hbCA).1
  have hva : G.Adj v a := (Finset.mem_filter.mp haA).2
  have hvb : ¬ G.Adj v b := by
    intro he
    exact (Finset.mem_sdiff.mp hbCA).2 (Finset.mem_filter.mpr ⟨hbC, he⟩)
  have hCproper : C ≠ S := fun he => join_complement_disconnected hjoin (he ▸ hCconn)
  obtain ⟨d, hd⟩ := Finset.sdiff_nonempty.mpr
    (fun hh => hCproper (Finset.Subset.antisymm hCS hh))
  have hdS := (Finset.mem_sdiff.mp hd).1
  have hdC := (Finset.mem_sdiff.mp hd).2
  obtain ⟨D, hD, hdD⟩ := CoverProof.component_cover (G := Gᶜ) S d hdS
  have hne : C ≠ D := fun he => hdC (he ▸ hdD)
  obtain ⟨c, hcD, hvc⟩ := hmiss D hD
  have hcS := (Finset.mem_filter.mp hD).2.1 hcD
  have hcC : c ∉ C := fun hh =>
    Finset.disjoint_left.mp ((CoverProof.components_partition Gᶜ S).2 hC hD hne) hh hcD
  have hac := complement_component_complete hC a haC c (Finset.mem_sdiff.mpr ⟨hcS, hcC⟩)
  have hbc := complement_component_complete hC b hbC c (Finset.mem_sdiff.mpr ⟨hcS, hcC⟩)
  have hvne (z : V) (hz : z ∈ S) : v ≠ z := fun he => hvS (he ▸ hz)
  refine ⟨[v, a, c, b], ⟨⟨by simp, ?_, ?_⟩, ?_⟩, rfl, ?_⟩
  · simp [List.nodup_cons, hva.ne, hvne c hcS, hvne b (hCS hbC), hac.ne, habC.1, hbc.ne.symm]
  · simp [List.isChain_cons_cons, hva, hac, hbc.symm]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.adj_comm]
  · simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro (Finset.mem_sdiff.mp hv).1
      (And.intro (hSH (hCS haC)) (And.intro (hSH hcS) (hSH (hCS hbC))))

-- Index formulas used when transporting whole blocks through a rotation.
theorem rotate_getElem_prefix {q : List V} {i k : ℕ}
    (hi : i + 2 < q.length) (hk : k ≤ i) :
    (rotate q i)[k]'(by rw [rotate_length]; omega) = q[k]'(by omega) := by
  simp [rotate, List.getElem_append, List.length_take, show i + 1 ≤ q.length by omega,
    show k < i + 1 by omega]

theorem rotate_getElem_suffix {q : List V} {i k : ℕ}
    (hi : i + 2 < q.length) (hk : i < k) (hkl : k < q.length) :
    (rotate q i)[k]'(by rw [rotate_length]; omega) =
      q[q.length + i - k]'(by omega) := by
  simp only [rotate, List.getElem_append, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ q.length)]
  rw [dif_neg (by omega)]
  simp only [List.getElem_reverse, List.getElem_drop, List.length_drop]
  congr 1 <;> omega

-- A run strictly before the pivot, including its external successor, survives.
theorem run_rotate_prefix {q : List V} {H : Finset V} {i a b : ℕ}
    (hi : i + 2 < q.length) (hr : Setup.IsRun q H a b) (hb : b ≤ i) :
    Setup.IsRun (rotate q i) H a b := by
  have hab := hr.1
  have hbl := hr.2.1
  refine ⟨hab, by rw [rotate_length]; omega, ?_, ?_, ?_⟩
  · intro k hk hka hkb
    rw [rotate_getElem_prefix hi (by omega)]
    exact hr.2.2.1 k (by omega) hka hkb
  · intro k hk hka
    rw [rotate_getElem_prefix hi (by omega)]
    exact hr.2.2.2.1 k (by omega) hka
  · intro hk
    rw [rotate_getElem_prefix hi hb]
    exact hr.2.2.2.2 (by omega)

-- A run separated from the pivot and the old endpoint is simply reversed.
theorem run_rotate_suffix {q : List V} {H : Finset V} {i a b : ℕ}
    (hi : i + 2 < q.length) (hr : Setup.IsRun q H a b)
    (ha : i + 1 < a) (hb : b < q.length) :
    Setup.IsRun (rotate q i) H (q.length + i + 1 - b) (q.length + i + 1 - a) := by
  have hab := hr.1
  have hbl := hr.2.1
  refine ⟨by omega, by rw [rotate_length]; omega, ?_, ?_, ?_⟩
  · intro k hk hka hkb
    have hkl : k < q.length := by simpa only [rotate_length] using hk
    rw [rotate_getElem_suffix hi (by omega) hkl]
    exact hr.2.2.1 _ (by omega) (by omega) (by omega)
  · intro k hk hka
    have hkl : k < q.length := by simpa only [rotate_length] using hk
    rw [rotate_getElem_suffix hi (by omega) hkl]
    have he : q.length + i - k = b := by omega
    simpa only [he] using hr.2.2.2.2 hb
  · intro hk
    have hkl : q.length + i + 1 - a < q.length := by omega
    rw [rotate_getElem_suffix hi (by omega) hkl]
    apply hr.2.2.2.1
    omega

-- The independent triple in the middle-block rotation argument.
theorem independent_triple_bound {H : Finset V} {a b c : V}
    (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : ¬ G.Adj a b) (hac' : ¬ G.Adj a c) (hbc' : ¬ G.Adj b c) :
    3 ≤ independenceNumber G H := by
  have hind : Independent G {a, b, c} := by
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact G.irrefl | assumption | exact fun h => hab' h.symm |
      exact fun h => hac' h.symm | exact fun h => hbc' h.symm
  have hsub : ({a, b, c} : Finset V) ⊆ H := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using ⟨ha, hb, hc⟩
  have hle := Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hind⟩)
  have hcard : ({a, b, c} : Finset V).card = 3 := by simp [hab, hac, hbc]
  exact hcard ▸ hle

-- A contact in a nonsuffix block with an earlier block gives the paper's triple.
theorem middle_block_contact_triple (s : Setup G) {H : Finset V} (hH : H ∈ s.Hs)
    {q : List V} (hq : Closure G s.Q₀ q) {v : V} (hv : v ∈ H)
    (hend : q.getLast? = some v) {a b c d : ℕ}
    (hearly : Setup.IsRun q H a b) (hmiddle : Setup.IsRun q H c d)
    (hbc : b ≤ c) (hd : d < q.length)
    {k : ℕ} (hk : k < q.length) (hck : c ≤ k) (hkd : k < d)
    (hcontact : G.Adj q[k] v) : 3 ≤ independenceNumber G H := by
  let N := (Finset.range d).filter fun j => c ≤ j ∧ ∃ hj : j < q.length, G.Adj q[j] v
  have hkN : k ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkd, hck, hk, hcontact⟩
  let x := N.max' ⟨k, hkN⟩
  have hxN : x ∈ N := Finset.max'_mem _ _
  have hxd : x < d := Finset.mem_range.mp (Finset.mem_filter.mp hxN).1
  obtain ⟨hcx, hxl, hxv⟩ := (Finset.mem_filter.mp hxN).2
  have hab := hearly.1
  have hcd := hmiddle.1
  have hxb : x ≠ d - 1 := by
    intro he
    exact nonsuffix_block_nonadjacent s hH hq hv hend hmiddle hd (by omega)
      (by simpa only [he] using hxv)
  have hxnext : x + 1 < d := by omega
  have hnextH : q[x + 1] ∈ H := hmiddle.2.2.1 _ (by omega) (by omega) hxnext
  have hnextv : ¬ G.Adj q[x + 1] v := by
    intro he
    have hnextN : x + 1 ∈ N := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hxnext, by omega, by omega, he⟩
    have := Finset.le_max' N (x + 1) hnextN
    change x + 1 ≤ x at this
    omega
  have hlegal : x + 2 < q.length := by omega
  have hlast : q[q.length - 1] = v := by
    simpa only [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show q.length - 1 < q.length by omega), Option.some.injEq] using hend
  have hrot := Closure.step hq (Move.rotation q x hlegal (by simpa only [hlast] using hxv))
  have herot := run_rotate_prefix hlegal hearly (by omega)
  have hfirstH : q[b - 1] ∈ H := hearly.2.2.1 _ (by omega) (by omega) (by omega)
  have hfirstv := nonsuffix_block_nonadjacent s hH hq hv hend hearly (by omega) (by omega)
  have hfirstnext := nonsuffix_block_nonadjacent s hH hrot hnextH
    (rotate_getLast (by omega)) herot (by rw [rotate_length]; omega) (by rw [rotate_length]; omega)
  rw [rotate_getElem_prefix hlegal (by omega)] at hfirstnext
  have hnd := (closure_pathList s.cover.path_valid hq).2.1
  apply independent_triple_bound hfirstH hv hnextH
  · intro he
    have := (List.Nodup.getElem_inj_iff hnd).mp (he.trans hlast.symm)
    omega
  · intro he
    have := (List.Nodup.getElem_inj_iff hnd).mp he
    omega
  · intro he
    have := (List.Nodup.getElem_inj_iff hnd).mp (hlast.trans he)
    omega
  · exact hfirstv
  · exact hfirstnext
  · exact fun he => hnextv he.symm

theorem run_before_of_index {q : List V} {H : Finset V} {a b c d k : ℕ}
    (hr : Setup.IsRun q H a b) (hs : Setup.IsRun q H c d)
    (hak : a ≤ k) (hkb : k < b) (hkc : k < c) : b ≤ c := by
  by_contra hn
  have he := run_eq_of_overlap hr hs (n := c) (by omega) (by omega) le_rfl hs.1
  omega

-- After rotating in the first block, the selected middle block is still middle.
theorem first_block_contact_triple (s : Setup G) {H : Finset V} (hH : H ∈ s.Hs)
    {q : List V} (hq : Closure G s.Q₀ q) {v : V} (hv : v ∈ H)
    (hend : q.getLast? = some v) {a b c d : ℕ}
    (hfirst : Setup.IsRun q H a b) (hmiddle : Setup.IsRun q H c d)
    (hbc : b ≤ c) (hd : d < q.length)
    {k : ℕ} (hk : k < q.length) (hak : a ≤ k) (hkb : k < b)
    (hcontact : G.Adj q[k] v) : 3 ≤ independenceNumber G H := by
  by_contra hsmall
  have hno : ∀ j (hj : j < q.length), c ≤ j → j < d → ¬ G.Adj q[j] v := by
    intro j hj hcj hjd he
    exact hsmall (middle_block_contact_triple s hH hq hv hend hfirst hmiddle hbc hd hj hcj hjd he)
  let N := (Finset.range b).filter fun j => a ≤ j ∧ ∃ hj : j < q.length, G.Adj q[j] v
  have hkN : k ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hak, hk, hcontact⟩
  let x := N.max' ⟨k, hkN⟩
  have hxN : x ∈ N := Finset.max'_mem _ _
  have hxb : x < b := Finset.mem_range.mp (Finset.mem_filter.mp hxN).1
  obtain ⟨hax, hxl, hxv⟩ := (Finset.mem_filter.mp hxN).2
  have hab := hfirst.1
  have hcd := hmiddle.1
  have hxne : x ≠ b - 1 := by
    intro he
    exact nonsuffix_block_nonadjacent s hH hq hv hend hfirst (by omega) (by omega)
      (by simpa only [he] using hxv)
  have hxnext : x + 1 < b := by omega
  have hnextH : q[x + 1] ∈ H := hfirst.2.2.1 _ (by omega) (by omega) hxnext
  have hnextv : ¬ G.Adj q[x + 1] v := by
    intro he
    have hnextN : x + 1 ∈ N := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hxnext, by omega, by omega, he⟩
    have := Finset.le_max' N (x + 1) hnextN
    change x + 1 ≤ x at this
    omega
  have hlegal : x + 2 < q.length := by omega
  have hlast : q[q.length - 1] = v := by
    simpa only [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show q.length - 1 < q.length by omega), Option.some.injEq] using hend
  have hrot := Closure.step hq (Move.rotation q x hlegal (by simpa only [hlast] using hxv))
  have hmrot := run_rotate_suffix hlegal hmiddle (by omega) hd
  have hvrot : (rotate q x)[x + 1]'(by rw [rotate_length]; omega) = v := by
    rw [rotate_getElem_suffix hlegal (by omega) (by omega)]
    convert hlast using 1 <;> congr 1 <;> omega
  obtain ⟨e, f, hef, hex, hxf⟩ := exists_run_index
    (show x + 1 < (rotate q x).length by rw [rotate_length]; omega) (hvrot ▸ hv)
  have hf : f ≤ q.length + x + 1 - d := run_before_of_index hef hmrot hex hxf (by omega)
  let z := q.length + x - c
  have hz : z < (rotate q x).length := by dsimp [z]; rw [rotate_length]; omega
  have hzval : (rotate q x)[z] = q[c] := by
    rw [rotate_getElem_suffix hlegal (by dsimp [z]; omega) (by dsimp [z]; omega)]
    congr 1 <;> dsimp [z] <;> omega
  have hzc : q.length + x + 1 - d ≤ z := by dsimp [z]; omega
  have hzd : z < q.length + x + 1 - c := by dsimp [z]; omega
  have hcn : ¬ G.Adj q[c] q[x + 1] := by
    intro he
    apply hsmall
    exact middle_block_contact_triple s hH hrot hnextH (rotate_getLast (by omega)) hef hmrot hf
      (by rw [rotate_length]; omega) hz hzc hzd (by simpa only [hzval] using he)
  have hcH : q[c] ∈ H := hmiddle.2.2.1 _ (by omega) le_rfl hcd
  have hnd := (closure_pathList s.cover.path_valid hq).2.1
  apply hsmall
  apply independent_triple_bound hv hnextH hcH
  · intro he
    have := (List.Nodup.getElem_inj_iff hnd).mp (hlast.trans he)
    omega
  · intro he
    have := (List.Nodup.getElem_inj_iff hnd).mp (hlast.trans he)
    omega
  · intro he
    have := (List.Nodup.getElem_inj_iff hnd).mp he
    omega
  · exact fun he => hnextv he.symm
  · exact fun he => hno c (by omega) le_rfl hcd he.symm
  · exact fun he => hcn he.symm

theorem runs_ordered {q : List V} {H : Finset V} {a b c d : ℕ}
    (hr : Setup.IsRun q H a b) (hs : Setup.IsRun q H c d)
    (hne : (a, b) ≠ (c, d)) : b ≤ c ∨ d ≤ a := by
  by_contra hn
  have hab := hr.1
  have hcd := hs.1
  have he := run_eq_of_overlap hr hs (n := max a c) (by omega) (by omega) (by omega) (by omega)
  exact hne (Prod.ext he.1 he.2)

theorem exists_other_nonsuffix {q : List V} {H : Finset V}
    (hb : 3 ≤ Setup.blocks H q) (t : ℕ × ℕ) :
    ∃ u ∈ Setup.runs q H, u ≠ t ∧ u.2 < q.length := by
  by_contra hn
  have hall : ∀ u ∈ Setup.runs q H, u ≠ t → u.2 = q.length := by
    intro u hu hut
    have hr : Setup.IsRun q H u.1 u.2 := (Finset.mem_filter.mp hu).2
    have := hr.2.1
    have : ¬ u.2 < q.length := fun hh => hn ⟨u, hu, hut, hh⟩
    omega
  have hcard : ((Setup.runs q H).erase t).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨hut, hu⟩ := Finset.mem_erase.mp hu
    obtain ⟨hvt, hv⟩ := Finset.mem_erase.mp hv
    have hur : Setup.IsRun q H u.1 u.2 := (Finset.mem_filter.mp hu).2
    have hvr : Setup.IsRun q H v.1 v.2 := (Finset.mem_filter.mp hv).2
    have hue := hall u hu hut
    have hve := hall v hv hvt
    have hul := hur.1
    have hvl := hvr.1
    have he := run_eq_of_overlap hur hvr (n := q.length - 1) (by omega) (by omega) (by omega) (by omega)
    exact Prod.ext he.1 he.2
  have hbound : (Setup.runs q H).card ≤ ((Setup.runs q H).erase t).card + 1 := by
    by_cases ht : t ∈ Setup.runs q H
    · rw [Finset.card_erase_of_mem ht]; have := Finset.card_pos.mpr ⟨t, ht⟩; omega
    · simp [Finset.erase_eq_of_notMem ht]
  change 3 ≤ (Setup.runs q H).card at hb
  omega

-- Under the contrary independence bound, every contact is in the suffix block.
theorem endpoint_contact_suffix (s : Setup G) {H : Finset V} (hH : H ∈ s.Hs)
    (hb : 3 ≤ s.b H) (hsmall : ¬ 3 ≤ independenceNumber G H)
    {q : List V} (hq : Closure G s.Q₀ q) {v : V} (hv : v ∈ H)
    (hend : q.getLast? = some v) {a b k : ℕ} (hr : Setup.IsRun q H a b)
    (hk : k < q.length) (hak : a ≤ k) (hkb : k < b) (he : G.Adj q[k] v) :
    b = q.length := by
  by_contra hn
  have hbl := hr.2.1
  have hbn : b < q.length := by omega
  have hbq : 3 ≤ Setup.blocks H q := by rw [(block_invariance s).1 H hH q hq]; exact hb
  obtain ⟨u, hu, hune, hul⟩ := exists_other_nonsuffix hbq (a, b)
  have hur : Setup.IsRun q H u.1 u.2 := (Finset.mem_filter.mp hu).2
  rcases runs_ordered hur hr hune with hbefore | hafter
  · exact hsmall (middle_block_contact_triple s hH hq hv hend hur hr hbefore hbn hk hak hkb he)
  · exact hsmall (first_block_contact_triple s hH hq hv hend hr hur hafter hul hk hak hkb he)

-- A coloring constant along H-edges of a path is constant throughout each H-run.
theorem run_color_constant {q : List V} {H X : Finset V} {a b : ℕ}
    (hr : Setup.IsRun q H a b)
    (hcolor : ∀ k (hk : k + 1 < q.length), q[k] ∈ H → q[k + 1] ∈ H →
      (q[k] ∈ X ↔ q[k + 1] ∈ X))
    {i j : ℕ} (hi : i < q.length) (hj : j < q.length)
    (hai : a ≤ i) (hib : i < b) (haj : a ≤ j) (hjb : j < b) :
    q[i] ∈ X ↔ q[j] ∈ X := by
  suffices hall : ∀ k (hk : k < q.length), a ≤ k → k < b → (q[a] ∈ X ↔ q[k] ∈ X) by
    exact (hall i hi hai hib).symm.trans (hall j hj haj hjb)
  intro k hk hak hkb
  induction k, hak using Nat.le_induction with
  | base => rfl
  | succ k hak ih =>
    have he := hcolor k hk (hr.2.2.1 k (by omega) hak (by omega))
      (hr.2.2.1 (k + 1) hk (by omega) hkb)
    exact (ih (by omega) (by omega)).trans he

private def blockColorGraph (G : SimpleGraph V) (H X : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a ∈ H → b ∈ H → (a ∈ X ↔ b ∈ X))
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hb ha => (h.2 ha hb).symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem closure_block_color (s : Setup G) {H X : Finset V} (hH : H ∈ s.Hs)
    (hb : 3 ≤ s.b H) (hsmall : ¬ 3 ≤ independenceNumber G H)
    (hbase : PathList (blockColorGraph G H X) s.Q₀)
    {q : List V} (hq : Closure G s.Q₀ q) : PathList (blockColorGraph G H X) q := by
  induction hq with
  | base => exact hbase
  | @step q r hq hm ih =>
    cases hm with
    | reverse => exact reverse_pathList ih
    | rotation i hi he =>
      apply rotate_pathList ih i hi
      refine ⟨he, ?_⟩
      intro hiH hvH
      obtain ⟨a, b, hr, hai, hib⟩ := exists_run_index (show i < q.length by omega) hiH
      have hend : q.getLast? = some q[q.length - 1] := by
        simp only [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show q.length - 1 < q.length by omega)]
      have hbe := endpoint_contact_suffix s hH hb hsmall hq hvH hend hr (by omega) hai hib he
      exact run_color_constant hr (fun k hk => (List.isChain_iff_getElem.mp ih.2.2 k hk).2)
        (by omega) (by omega) hai hib (by have := hr.1; omega) (by omega)

-- The boundary constraint used in the shortest A-ending to B-ending transition.
theorem join_right_boundary (s : Setup G) {H A B : Finset V} (hH : H ∈ s.Hs)
    (hparts : A ∪ B = H) (hcomplete : CompleteTo G A B)
    {q : List V} (hq : Closure G s.Q₀ q) {v : V} (hv : v ∈ A)
    (hend : q.getLast? = some v) {i j : ℕ} (hr : Setup.IsRun q H i j)
    (hj : j - 1 < q.length) : q[j - 1] ∈ A := by
  have hvH : v ∈ H := hparts ▸ Finset.mem_union_left B hv
  by_cases he : j = q.length
  · have hl : q[q.length - 1] = v := by
      simpa only [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (show q.length - 1 < q.length by omega), Option.some.injEq] using hend
    simpa only [he, hl] using hv
  · have hij := hr.1
    have hjle := hr.2.1
    have hx := hr.2.2.1 (j - 1) hj (by omega) (by omega)
    rw [← hparts, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hx
    · exact (nonsuffix_block_nonadjacent s hH hq hvH hend hr (by omega) hj
        (hcomplete v hv _ hx).symm).elim

theorem join_boundary_index (s : Setup G) {H A B : Finset V} (hH : H ∈ s.Hs)
    (hparts : A ∪ B = H) (hcomplete : CompleteTo G A B)
    {q : List V} (hq : Closure G s.Q₀ q) {v : V} (hv : v ∈ A)
    (hend : q.getLast? = some v) {k : ℕ} (hk : k + 1 < q.length)
    (hkH : q[k] ∈ H) (hnext : q[k + 1] ∉ H) : q[k] ∈ A := by
  obtain ⟨a, b, hr, hak, hkb⟩ := exists_run_index (show k < q.length by omega) hkH
  have hbe : b = k + 1 := by
    by_contra hn
    exact hnext (hr.2.2.1 _ hk (by omega) (by omega))
  have hh := join_right_boundary s hH hparts hcomplete hq hv hend hr (show b - 1 < q.length by omega)
  simpa only [hbe, Nat.add_sub_cancel] using hh

-- A single rotation cannot switch join sides when there are at least two blocks.
theorem join_rotation_no_switch (s : Setup G) {H A B : Finset V} (hH : H ∈ s.Hs)
    (hparts : A ∪ B = H) (hdis : Disjoint A B) (hcomplete : CompleteTo G A B)
    {q : List V} (hq : Closure G s.Q₀ q) {v : V} (hv : v ∈ A)
    (hend : q.getLast? = some v) (hbq : 2 ≤ Setup.blocks H q)
    {i : ℕ} (hi : i + 2 < q.length) (hedge : G.Adj q[i] q[q.length - 1])
    (hw : q[i + 1] ∈ B) : False := by
  have hvH : v ∈ H := hparts ▸ Finset.mem_union_left B hv
  have hwH : q[i + 1] ∈ H := hparts ▸ Finset.mem_union_right A hw
  have hlast : q[q.length - 1] = v := by
    simpa only [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show q.length - 1 < q.length by omega), Option.some.injEq] using hend
  obtain ⟨a, b, hr, hbn⟩ := exists_nonsuffix_run hbq
  have hab := hr.1
  have hrA := join_right_boundary s hH hparts hcomplete hq hv hend hr (show b - 1 < q.length by omega)
  have hrot := Closure.step hq (Move.rotation q i hi hedge)
  have hswap : CompleteTo G B A := fun x hx y hy => (hcomplete y hy x hx).symm
  have hswapParts : B ∪ A = H := by simpa only [Finset.union_comm] using hparts
  have hib : i + 1 < b := by
    by_contra hn
    by_cases hbi : b ≤ i
    · have hrrot := run_rotate_prefix hi hr hbi
      have hh := join_right_boundary s hH hswapParts hswap hrot hw (rotate_getLast (by omega))
        hrrot (show b - 1 < (rotate q i).length by rw [rotate_length]; omega)
      rw [rotate_getElem_prefix hi (by omega)] at hh
      exact Finset.disjoint_left.mp hdis hrA hh
    · have hbe : b = i + 1 := by omega
      exact hr.2.2.2.2 hbn (by simpa only [hbe] using hwH)
  obtain ⟨c, n, hs, hcl, hln⟩ := exists_run_index
    (show q.length - 1 < q.length by omega) (hlast ▸ hvH)
  have hnl := hs.2.1
  have hn : n = q.length := by omega
  subst n
  have hne : (a, b) ≠ (c, q.length) := by intro he; have := congrArg Prod.snd he; simp only at this; omega
  have hbc : b < c := by
    rcases runs_ordered hr hs hne with h | h
    · have hne' : b ≠ c := by
        intro he
        exact hr.2.2.2.2 hbn (hs.2.2.1 b hbn (by omega) (by omega))
      omega
    · omega
  let j := q.length + i - c
  have hj : j + 1 < (rotate q i).length := by dsimp [j]; rw [rotate_length]; omega
  have hjval : (rotate q i)[j] = q[c] := by
    rw [rotate_getElem_suffix hi (by dsimp [j]; omega) (by dsimp [j]; omega)]
    congr 1 <;> dsimp [j] <;> omega
  have hjnext : (rotate q i)[j + 1] = q[c - 1] := by
    rw [rotate_getElem_suffix hi (by dsimp [j]; omega) (by dsimp [j]; omega)]
    congr 1 <;> dsimp [j] <;> omega
  have hjH : (rotate q i)[j] ∈ H := by rw [hjval]; exact hs.2.2.1 _ (by omega) le_rfl (by omega)
  have hjout : (rotate q i)[j + 1] ∉ H := by
    rw [hjnext]; exact hs.2.2.2.1 _ (by omega) (by omega)
  have hjB := join_boundary_index s hH hswapParts hswap hrot hw (rotate_getLast (by omega)) hj hjH hjout
  have hvrot : (rotate q i)[i + 1]'(by rw [rotate_length]; omega) = v := by
    rw [rotate_getElem_suffix hi (by omega) (by omega)]
    convert hlast using 1 <;> congr 1 <;> omega
  let N := (Finset.range (j + 1)).filter fun k => i + 1 ≤ k ∧
    ∃ hk : k < (rotate q i).length, (rotate q i)[k] ∈ A
  have hinit : i + 1 ∈ N := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by dsimp [j]; omega), le_rfl, by rw [rotate_length]; omega, hvrot ▸ hv⟩
  let d := N.max' ⟨i + 1, hinit⟩
  have hdN : d ∈ N := Finset.max'_mem _ _
  have hdj : d ≤ j := by have := Finset.mem_range.mp (Finset.mem_filter.mp hdN).1; omega
  obtain ⟨hid, hdl, hdA⟩ := (Finset.mem_filter.mp hdN).2
  have hdne : d ≠ j := by
    intro he
    exact Finset.disjoint_left.mp hdis (by simpa only [he] using hdA) hjB
  have hdnext : d + 1 < (rotate q i).length := by omega
  have hdnextH : (rotate q i)[d + 1] ∈ H := by
    rw [rotate_getElem_suffix hi (by omega) (by simpa only [rotate_length] using hdnext)]
    exact hs.2.2.1 _ (by dsimp [j] at hdj; omega) (by dsimp [j] at hdj; omega) (by omega)
  have hdnextB : (rotate q i)[d + 1] ∈ B := by
    have hh := hdnextH
    rw [← hparts, Finset.mem_union] at hh
    apply hh.resolve_left
    intro ha
    have hmem : d + 1 ∈ N := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, hdnext, ha⟩
    have hh := Finset.le_max' N (d + 1) hmem
    change d + 1 ≤ d at hh
    omega
  have hdlegal : d + 2 < (rotate q i).length := by omega
  have hrotlast : (rotate q i)[(rotate q i).length - 1] = q[i + 1] := by
    simpa only [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show (rotate q i).length - 1 < (rotate q i).length by rw [rotate_length]; omega),
      Option.some.injEq] using rotate_getLast (q := q) (i := i) (by omega)
  have hrot2 := Closure.step hrot (Move.rotation (rotate q i) d hdlegal
    (by rw [hrotlast]; exact hcomplete _ hdA _ hw))
  let f := q.length + i + 1 - b
  let e := q.length + d - f
  have hef : d < f - 1 := by dsimp [f, j] at *; omega
  have hfl : f < q.length := by dsimp [f]; omega
  have he : e + 1 < (rotate (rotate q i) d).length := by
    dsimp [e]; rw [rotate_length, rotate_length]; omega
  have heval : (rotate (rotate q i) d)[e] = q[b - 1] := by
    rw [rotate_getElem_suffix hdlegal (by dsimp [e]; omega) (by dsimp [e]; rw [rotate_length]; omega)]
    have heidx : (rotate q i).length + d - e = f := by dsimp [e]; rw [rotate_length]; omega
    simp only [heidx]
    rw [rotate_getElem_suffix hi (by dsimp [f]; omega) hfl]
    congr 1 <;> dsimp [f] <;> omega
  have henext : (rotate (rotate q i) d)[e + 1] = q[b] := by
    rw [rotate_getElem_suffix hdlegal (by dsimp [e]; omega) (by dsimp [e]; rw [rotate_length]; omega)]
    have heidx : (rotate q i).length + d - (e + 1) = f - 1 := by dsimp [e]; rw [rotate_length]; omega
    simp only [heidx]
    rw [rotate_getElem_suffix hi (by dsimp [f]; omega) (by omega)]
    congr 1 <;> dsimp [f] <;> omega
  have heH : (rotate (rotate q i) d)[e] ∈ H := by
    rw [heval]; exact hr.2.2.1 _ (by omega) (by omega) (by omega)
  have heout : (rotate (rotate q i) d)[e + 1] ∉ H := by rw [henext]; exact hr.2.2.2.2 hbn
  have hh := join_boundary_index s hH hswapParts hswap hrot2 hdnextB (rotate_getLast (by omega)) he heH heout
  rw [heval] at hh
  exact Finset.disjoint_left.mp hdis hrA hh

-- Whole blocks survive a rotation whose pivot is outside H, including end blocks.
theorem run_rotate_suffix_full {q : List V} {H : Finset V} {i a b : ℕ}
    (hi : i + 2 < q.length) (hr : Setup.IsRun q H a b)
    (ha : i < a) (hp : q[i] ∉ H) :
    Setup.IsRun (rotate q i) H (q.length + i + 1 - b) (q.length + i + 1 - a) := by
  have hab := hr.1
  have hbl := hr.2.1
  refine ⟨by omega, by rw [rotate_length]; omega, ?_, ?_, ?_⟩
  · intro k hk hka hkb
    have hkl : k < q.length := by simpa only [rotate_length] using hk
    rw [rotate_getElem_suffix hi (by omega) hkl]
    exact hr.2.2.1 _ (by omega) (by omega) (by omega)
  · intro k hk hka
    by_cases he : b = q.length
    · have hki : k = i := by omega
      subst k
      rw [rotate_getElem_prefix hi le_rfl]
      exact hp
    · have hkl : k < q.length := by simpa only [rotate_length] using hk
      rw [rotate_getElem_suffix hi (by omega) hkl]
      have heq : q.length + i - k = b := by omega
      simpa only [heq] using hr.2.2.2.2 (show b < q.length by omega)
  · intro hk
    have hkl : q.length + i + 1 - a < q.length := by simpa only [rotate_length] using hk
    rw [rotate_getElem_suffix hi (by omega) hkl]
    apply hr.2.2.2.1
    omega

private def GoodJoinBlock (q : List V) (H A : Finset V) : Prop :=
  ∃ a b, ∃ ha : a < q.length, ∃ hb : b - 1 < q.length,
    Setup.IsRun q H a b ∧ q[a] ∈ A ∧ q[b - 1] ∈ A

theorem good_join_block_endpoint (s : Setup G) {H A B : Finset V} (hH : H ∈ s.Hs)
    (hparts : A ∪ B = H) (hdis : Disjoint A B) (hcomplete : CompleteTo G A B)
    {q : List V} (hq : Closure G s.Q₀ q) (hg : GoodJoinBlock q H A)
    {v : V} (hv : v ∈ H) (hend : q.getLast? = some v) : v ∈ A := by
  rw [← hparts, Finset.mem_union] at hv
  rcases hv with hv | hv
  · exact hv
  · obtain ⟨a, b, ha, hb, hr, _, hrA⟩ := hg
    have hh := join_right_boundary s hH (by simpa only [Finset.union_comm] using hparts)
      (fun x hx y hy => (hcomplete y hy x hx).symm) hq hv hend hr hb
    exact (Finset.disjoint_left.mp hdis hrA hh).elim

-- If all left boundaries were in B, rotating at one exposes the last B boundary.
theorem ending_good_join_block (s : Setup G) {H A B : Finset V} (hH : H ∈ s.Hs)
    (hparts : A ∪ B = H) (hdis : Disjoint A B) (hcomplete : CompleteTo G A B)
    {q : List V} (hq : Closure G s.Q₀ q) {v : V} (hv : v ∈ A)
    (hend : q.getLast? = some v) (hbq : 2 ≤ Setup.blocks H q) : GoodJoinBlock q H A := by
  by_contra hn
  have hleftB : ∀ a b (hr : Setup.IsRun q H a b) (ha : a < q.length), q[a] ∈ B := by
    intro a b hr ha
    have hab := hr.1
    have hbl := hr.2.1
    have hh := hr.2.2.1 a ha le_rfl hab
    rw [← hparts, Finset.mem_union] at hh
    apply hh.resolve_left
    intro hA
    exact hn ⟨a, b, ha, by omega, hr, hA,
      join_right_boundary s hH hparts hcomplete hq hv hend hr (by omega)⟩
  have hvH : v ∈ H := hparts ▸ Finset.mem_union_left B hv
  have hc : IsComponent G s.P H := (Finset.mem_filter.mp hH).2
  have hp := closure_pathList s.cover.path_valid hq
  have hlen : 0 < q.length := List.length_pos_iff.mpr hp.1
  have hlast : q[q.length - 1] = v := by
    simpa only [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show q.length - 1 < q.length by omega), Option.some.injEq] using hend
  obtain ⟨a, b, hr, hbn⟩ := exists_nonsuffix_run hbq
  have hab := hr.1
  have haB := hleftB a b hr (by omega)
  have haH := hr.2.2.1 a (by omega) le_rfl hab
  have halegal : a + 2 < q.length := by
    by_contra hn
    have hbe : b = q.length - 1 := by omega
    exact hr.2.2.2.2 hbn (by simpa only [hbe, hlast] using hvH)
  have he : G.Adj q[a] q[q.length - 1] := by rw [hlast]; exact (hcomplete v hv _ haB).symm
  have hnextP := rotation_successor_mem hq halegal he
  have hnextH : q[a + 1] ∈ H := hc.2.2 _ haH _ hnextP
    (List.isChain_iff_getElem.mp (closure_pathList s.cover.path_valid hq).2.2 a (by omega))
  have hnextA : q[a + 1] ∈ A := by
    have hh := hnextH
    rw [← hparts, Finset.mem_union] at hh
    exact hh.resolve_right (fun hB => join_rotation_no_switch s hH hparts hdis hcomplete hq hv hend hbq halegal he hB)
  have hab' : a + 1 < b := by
    by_contra hn
    have heq : a + 1 = b := by omega
    exact hr.2.2.2.2 hbn (by simpa only [heq] using hnextH)
  obtain ⟨c, n, hs, hcl, hln⟩ := exists_run_index
    (show q.length - 1 < q.length by omega) (hlast ▸ hvH)
  have hnl := hs.2.1
  have hn : n = q.length := by omega
  subst n
  have hne : (a, b) ≠ (c, q.length) := by intro he; have := congrArg Prod.snd he; simp only at this; omega
  have hbc : b < c := by
    rcases runs_ordered hr hs hne with h | h
    · have hne' : b ≠ c := by
        intro he
        exact hr.2.2.2.2 hbn (hs.2.2.1 b hbn (by omega) (by omega))
      omega
    · omega
  have hcB := hleftB c q.length hs (by omega)
  have hrot := Closure.step hq (Move.rotation q a halegal he)
  let j := q.length + a - c
  have hj : j + 1 < (rotate q a).length := by dsimp [j]; rw [rotate_length]; omega
  have hjval : (rotate q a)[j] = q[c] := by
    rw [rotate_getElem_suffix halegal (by dsimp [j]; omega) (by dsimp [j]; omega)]
    congr 1 <;> dsimp [j] <;> omega
  have hjnext : (rotate q a)[j + 1] = q[c - 1] := by
    rw [rotate_getElem_suffix halegal (by dsimp [j]; omega) (by dsimp [j]; omega)]
    congr 1 <;> dsimp [j] <;> omega
  have hjH : (rotate q a)[j] ∈ H := by rw [hjval]; exact hs.2.2.1 _ (by omega) le_rfl (by omega)
  have hjout : (rotate q a)[j + 1] ∉ H := by
    rw [hjnext]; exact hs.2.2.2.1 _ (by omega) (by omega)
  have hjA := join_boundary_index s hH hparts hcomplete hrot hnextA (rotate_getLast (by omega)) hj hjH hjout
  rw [hjval] at hjA
  exact Finset.disjoint_left.mp hdis hjA hcB

theorem good_join_block_reverse {q : List V} {H A : Finset V}
    (hg : GoodJoinBlock q H A) : GoodJoinBlock q.reverse H A := by
  obtain ⟨a, b, ha, hb, hr, hA, hB⟩ := hg
  have hab := hr.1
  have hbl := hr.2.1
  refine ⟨q.length - b, q.length - a, by simp; omega, by simp; omega, run_reverse hr, ?_, ?_⟩
  · simp only [List.getElem_reverse]
    convert hB using 1 <;> congr 1 <;> omega
  · simp only [List.getElem_reverse]
    convert hA using 1 <;> congr 1 <;> omega

theorem good_join_block_rotation {q : List V} {H A : Finset V}
    (hg : GoodJoinBlock q H A) {i : ℕ} (hi : i + 2 < q.length) (hp : q[i] ∉ H) :
    GoodJoinBlock (rotate q i) H A := by
  obtain ⟨a, b, ha, hb, hr, hA, hB⟩ := hg
  have hab := hr.1
  have hbl := hr.2.1
  by_cases hbi : b ≤ i
  · refine ⟨a, b, by rw [rotate_length]; omega, by rw [rotate_length]; omega,
      run_rotate_prefix hi hr hbi, ?_, ?_⟩
    · rw [rotate_getElem_prefix hi (by omega)]; exact hA
    · rw [rotate_getElem_prefix hi (by omega)]; exact hB
  · have hia : i < a := by
      by_contra hn
      exact hp (hr.2.2.1 i (by omega) (by omega) (by omega))
    refine ⟨q.length + i + 1 - b, q.length + i + 1 - a,
      by rw [rotate_length]; omega, by rw [rotate_length]; omega,
      run_rotate_suffix_full hi hr hia hp, ?_, ?_⟩
    · rw [rotate_getElem_suffix hi (by omega) (by omega)]
      convert hB using 1 <;> congr 1 <;> omega
    · rw [rotate_getElem_suffix hi (by omega) (by omega)]
      convert hA using 1 <;> congr 1 <;> omega

-- lem:f-alpha, sec1_foundations.tex:368–370.
theorem three_blocks_independent (s : Setup G) (H : Finset V) (hH : H ∈ s.Hs)
    (hb : 3 ≤ s.b H) : 3 ≤ independenceNumber G H := by
  by_contra hsmall
  obtain ⟨a, b, hr, hbl⟩ := exists_nonsuffix_run (show 2 ≤ Setup.blocks H s.Q₀ by change 2 ≤ s.b H; omega)
  have hab := hr.1
  have hnd := s.cover.path_valid.2.1
  let X : Finset V := Finset.univ.filter fun x =>
    ∃ k, ∃ hk : k < s.Q₀.length, a ≤ k ∧ k < b ∧ s.Q₀[k] = x
  have hxiff : ∀ k (hk : k < s.Q₀.length), s.Q₀[k] ∈ X ↔ a ≤ k ∧ k < b := by
    intro k hk
    constructor
    · intro hx
      obtain ⟨j, hj, haj, hjb, he⟩ := (Finset.mem_filter.mp hx).2
      have hje := (List.Nodup.getElem_inj_iff hnd).mp he
      simpa only [hje] using And.intro haj hjb
    · intro hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, hh.1, hh.2, rfl⟩
  have hXH : X ⊆ H := by
    intro x hx
    obtain ⟨k, hk, hak, hkb, rfl⟩ := (Finset.mem_filter.mp hx).2
    exact hr.2.2.1 k hk hak hkb
  have hX : X.Nonempty := ⟨s.Q₀[a], (hxiff a (by omega)).mpr ⟨le_rfl, hab⟩⟩
  obtain ⟨t, ht, htne, htl⟩ := exists_other_nonsuffix hb (a, b)
  have htr : Setup.IsRun s.Q₀ H t.1 t.2 := (Finset.mem_filter.mp ht).2
  have htlt := htr.1
  have hother : (H \ X).Nonempty := by
    refine ⟨s.Q₀[t.1], Finset.mem_sdiff.mpr ⟨htr.2.2.1 _ (by omega) le_rfl htlt, ?_⟩⟩
    intro hx
    have hh := (hxiff t.1 (by omega)).mp hx
    have he := run_eq_of_overlap htr hr (n := t.1) le_rfl htlt hh.1 hh.2
    exact htne (Prod.ext he.1 he.2)
  have hbase : PathList (blockColorGraph G H X) s.Q₀ := by
    refine ⟨s.cover.path_valid.1, hnd, List.isChain_iff_getElem.mpr ?_⟩
    intro k hk
    refine ⟨List.isChain_iff_getElem.mp s.cover.path_valid.2.2 k hk, ?_⟩
    intro hkH hnextH
    rw [hxiff k (by omega), hxiff (k + 1) hk]
    constructor
    · intro hh
      have hne : k + 1 ≠ b := by
        intro he
        exact hr.2.2.2.2 hbl (by simpa only [he] using hnextH)
      omega
    · intro hh
      have hne : k + 1 ≠ a := fun he => hr.2.2.2.1 k (by omega) he hkH
      omega
  obtain ⟨x, hx, y, hy, hedge⟩ := connectedOn_crossing (Finset.mem_filter.mp hH).2.2.1 hXH hX hother
  have hxH := hXH hx
  have hyH := (Finset.mem_sdiff.mp hy).1
  obtain ⟨q, hq, hend⟩ := endSet_ending ((Finset.mem_filter.mp hH).2.1 hxH)
  have hyq : y ∈ q := by
    apply List.mem_toFinset.mp
    rw [closure_vertices hq]
    exact endSet_subset ((Finset.mem_filter.mp hH).2.1 hyH)
  obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hyq
  obtain ⟨c, d, hrun, hck, hkd⟩ := exists_run_index hk (hky ▸ hyH)
  have hde := endpoint_contact_suffix s hH hb hsmall hq hxH hend hrun hk hck hkd
    (by simpa only [hky] using hedge.symm)
  have hlast : q[q.length - 1] = x := by
    simpa only [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show q.length - 1 < q.length by omega), Option.some.injEq] using hend
  have hcol := closure_block_color s hH hb hsmall hbase hq
  have heq := run_color_constant hrun (fun j hj => (List.isChain_iff_getElem.mp hcol.2.2 j hj).2)
    hk (show q.length - 1 < q.length by omega) hck hkd (by have := hrun.1; omega) (by omega)
  rw [hky, hlast] at heq
  exact (Finset.mem_sdiff.mp hy).2 (heq.mpr hx)

-- Restrict only the two path edges incident with x; all other graph edges remain available.
private def neighborRestriction (G : SimpleGraph V) (x : V) (A : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a = x → b ∈ A) ∧ (b = x → a ∈ A)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

private theorem restricted_path (hq : PathList G q) (x : V) (A : Finset V)
    (h : ∀ i (hi : i + 1 < q.length),
      (q[i] = x → q[i + 1] ∈ A) ∧ (q[i + 1] = x → q[i] ∈ A)) :
    PathList (neighborRestriction G x A) q := by
  refine ⟨hq.1, hq.2.1, List.isChain_iff_getElem.mpr ?_⟩
  intro i hi
  exact ⟨List.isChain_iff_getElem.mp hq.2.2 i hi, h i hi⟩

private theorem closure_trans {q₀ q r : List V} (h : Closure G q₀ q)
    (h' : Closure G q r) : Closure G q₀ r := by
  induction h' with
  | base => exact h
  | step _ hm ih => exact .step ih hm

private theorem rotate_involutive (q : List V) (i : ℕ) :
    rotate (rotate q i) i = q := by
  by_cases hi : i + 1 ≤ q.length
  · have ht : (q.take (i + 1)).length = i + 1 := by simp [List.length_take, hi]
    simp only [rotate]
    have htake := List.take_left (l₁ := q.take (i + 1)) (l₂ := (q.drop (i + 1)).reverse)
    have hdrop := List.drop_left (l₁ := q.take (i + 1)) (l₂ := (q.drop (i + 1)).reverse)
    rw [ht] at htake hdrop
    rw [htake, hdrop, List.reverse_reverse, List.take_append_drop]
  · have ht : q.take (i + 1) = q := List.take_of_length_le (by omega)
    have hd : q.drop (i + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
    simp [rotate, ht, hd]

private theorem closure_symm {q₀ q : List V} (h₀ : PathList G q₀)
    (h : Closure G q₀ q) : Closure G q q₀ := by
  induction h with
  | base => exact .base
  | @step q r h hm ih =>
    apply closure_trans (q := q) ?_ ih
    cases hm with
    | reverse => simpa using (Closure.step (Closure.base (G := G) (q₀ := q.reverse)) (Move.reverse q.reverse))
    | rotation i hi he =>
      have hi' : i + 2 < (rotate q i).length := by simpa only [rotate_length] using hi
      have hp : (rotate q i)[i] = q[i] := by
        simp [rotate, List.getElem_append, List.length_take, show i < q.length by omega]
      have hl : (rotate q i)[(rotate q i).length - 1] = q[i + 1] := by
        simpa only [List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (show (rotate q i).length - 1 < (rotate q i).length by omega),
          Option.some.injEq] using rotate_getLast (q := q) (i := i) (by omega)
      have hedge : G.Adj (rotate q i)[i] (rotate q i)[(rotate q i).length - 1] := by
        rw [hp, hl]
        exact List.isChain_iff_getElem.mp (closure_pathList h₀ h).2.2 i (by omega)
      simpa only [rotate_involutive] using
        (Closure.step (Closure.base (G := G) (q₀ := rotate q i)) (Move.rotation _ i hi' hedge))

private theorem outside_endpoint_index (s : Setup G) {q : List V} (hq : Closure G s.Q₀ q)
    {x : V} (hx : x ∉ s.P) {i : ℕ} (hi : i < q.length) (he : q[i] = x) :
    0 < i ∧ i + 1 < q.length := by
  have hzero : i ≠ 0 := by
    intro hz
    apply hx
    apply closure_endpoint_mem hq
    left
    simpa only [List.head?_eq_getElem?, ← hz, List.getElem?_eq_getElem hi, he]
  have hlast : i ≠ q.length - 1 := by
    intro hz
    apply hx
    apply closure_endpoint_mem hq
    right
    simpa only [List.getLast?_eq_getElem?, ← hz, List.getElem?_eq_getElem hi, he]
  omega

private theorem predecessor_misses_endpoint (s : Setup G) {q : List V}
    (hq : Closure G s.Q₀ q) {x : V} (hx : x ∉ s.P)
    {i : ℕ} (hi : i < q.length) (he : q[i] = x) :
    ¬ G.Adj q[i - 1] q[q.length - 1] := by
  have hb := outside_endpoint_index s hq hx hi he
  intro hedge
  have hs := rotation_successor_mem hq (i := i - 1) (by omega) hedge
  have heq : i - 1 + 1 = i := by omega
  exact hx (by simpa only [heq, he, Setup.P] using hs)

-- A fixed join side containing both neighbours of x is preserved by every move.
private theorem closure_restrict_join (s : Setup G) {x : V} (hx : x ∉ s.P)
    {A B : Finset V} (hab : A ∪ B = mask G s.P x) (hcomplete : CompleteTo G A B)
    {q r : List V} (hq : Closure G s.Q₀ q)
    (hbound : PathList (neighborRestriction G x A) q) (hr : Closure G q r) :
    PathList (neighborRestriction G x A) r := by
  induction hr with
  | base => exact hbound
  | @step r t hr hm ih =>
    have hr₀ := closure_trans hq hr
    cases hm with
    | reverse => exact reverse_pathList ih
    | rotation i hi he =>
      apply rotate_pathList ih i hi
      refine ⟨he, ?_, ?_⟩
      · intro hp
        have hind := outside_endpoint_index s hr₀ hx (by omega) hp
        have hpred : r[i - 1] ∈ A := by
          have hh := (List.isChain_iff_getElem.mp ih.2.2 (i - 1) (by omega)).2.2
          have heq : i - 1 + 1 = i := by omega
          exact hh (by simpa only [heq] using hp)
        have hvP : r[r.length - 1] ∈ s.P := closure_endpoint_mem hr₀ (Or.inr
          (by simp [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show r.length - 1 < r.length by omega)]))
        have hvMask : r[r.length - 1] ∈ mask G s.P x :=
          Finset.mem_filter.mpr ⟨hvP, by simpa only [hp] using he⟩
        rw [← hab, Finset.mem_union] at hvMask
        rcases hvMask with hv | hv
        · exact hv
        · exact (predecessor_misses_endpoint s hr₀ hx (by omega) hp
            (hcomplete _ hpred _ hv)).elim
      · intro hv
        apply (hx ?_).elim
        apply closure_endpoint_mem hr₀
        right
        simp [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show r.length - 1 < r.length by omega), hv]

private theorem singleton_restricted (s : Setup G) {t : ℕ × ℕ} (ht : s.type1 t)
    {x : V} (hx : x ∈ s.portals t) {q : List V} (hq : Closure G s.Q₀ q) :
    PathList (neighborRestriction G x s.P) q := by
  have hxI := portal_mem_interval s hx
  have hxP : x ∉ s.P := (Finset.mem_sdiff.mp (interval_mem s ht.1 hxI)).2
  have hbase : PathList (neighborRestriction G x s.P) s.Q₀ := by
    obtain ⟨k, hk, htk, hkt, hkx⟩ := interval_index s ht.1 hxI
    have hr : Setup.IsRun s.Q₀ (s.W \ s.P) t.1 t.2 := (Finset.mem_filter.mp ht.1).2
    have hij := hr.1
    have hj := hr.2.1
    have hlen : t.2 - t.1 = 1 := by
      have hh := ht.2
      simp only [Setup.interval, List.length_take, List.length_drop] at hh
      omega
    have hkstart : k = t.1 := by omega
    have hkend : k + 1 = t.2 := by omega
    apply restricted_path s.cover.path_valid
    intro i hi
    constructor
    · intro he
      have hik := (List.Nodup.getElem_inj_iff s.cover.path_valid.2.1).mp (he.trans hkx.symm)
      have hie : i + 1 = t.2 := by omega
      by_contra hn
      apply hr.2.2.2.2 (by change t.2 < s.cover.path.length; omega)
      have hm : s.Q₀[i + 1] ∈ s.W \ s.P := Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr (List.getElem_mem hi), hn⟩
      simpa only [hie] using hm
    · intro he
      have hik := (List.Nodup.getElem_inj_iff s.cover.path_valid.2.1).mp (he.trans hkx.symm)
      by_contra hn
      exact hr.2.2.2.1 i (by omega) (by omega) (Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr (List.getElem_mem (by omega)), hn⟩)
  induction hq with
  | base => exact hbase
  | @step q r hq hm ih =>
    cases hm with
    | reverse => exact reverse_pathList ih
    | rotation i hi he =>
      apply rotate_pathList ih i hi
      refine ⟨he, ?_, ?_⟩
      · intro _
        exact closure_endpoint_mem hq (Or.inr (by simp [List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (show q.length - 1 < q.length by omega)]))
      · intro hv
        exact (hxP (closure_endpoint_mem hq (Or.inr (by simp [List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (show q.length - 1 < q.length by omega), hv])))).elim

private theorem singleton_ending_join (s : Setup G) {t : ℕ × ℕ} (ht : s.type1 t)
    {x : V} (hx : x ∈ s.portals t) {A B : Finset V}
    (hab : A ∪ B = mask G s.P x) (hcomplete : CompleteTo G A B)
    {q : List V} (hq : Closure G s.Q₀ q) {v : V} (hv : v ∈ A)
    (hend : q.getLast? = some v) : PathList (neighborRestriction G x A) q := by
  have hp := closure_pathList s.cover.path_valid hq
  have hP := singleton_restricted s ht hx hq
  have hxI := portal_mem_interval s hx
  have hxP : x ∉ s.P := (Finset.mem_sdiff.mp (interval_mem s ht.1 hxI)).2
  have hxq : x ∈ q := by
    apply List.mem_toFinset.mp
    rw [closure_vertices hq]
    exact List.mem_toFinset.mpr ((interval_infix s t).subset hxI)
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hxq
  have hib := outside_endpoint_index s hq hxP hi hix
  have hlast : q[q.length - 1] = v := by
    simpa only [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show q.length - 1 < q.length by omega), Option.some.injEq] using hend
  have hprevP : q[i - 1] ∈ s.P := by
    have hh := (List.isChain_iff_getElem.mp hP.2.2 (i - 1) (by omega)).2.2
    exact hh (by simpa only [show i - 1 + 1 = i by omega] using hix)
  have hnextP : q[i + 1] ∈ s.P := (List.isChain_iff_getElem.mp hP.2.2 i hib.2).2.1 hix
  have hprevMask : q[i - 1] ∈ mask G s.P x := by
    refine Finset.mem_filter.mpr ⟨hprevP, ?_⟩
    have he := (List.isChain_iff_getElem.mp hp.2.2 (i - 1) (by omega)).symm
    simpa only [show i - 1 + 1 = i by omega, hix] using he
  have hnextMask : q[i + 1] ∈ mask G s.P x := by
    refine Finset.mem_filter.mpr ⟨hnextP, ?_⟩
    simpa only [hix] using List.isChain_iff_getElem.mp hp.2.2 i hib.2
  have hprevA : q[i - 1] ∈ A := by
    rw [← hab, Finset.mem_union] at hprevMask
    rcases hprevMask with ha | hb
    · exact ha
    · apply (predecessor_misses_endpoint s hq hxP hi hix ?_).elim
      simpa only [hlast] using (hcomplete v hv _ hb).symm
  have hnextA : q[i + 1] ∈ A := by
    by_cases he : i + 1 = q.length - 1
    · simpa only [he, hlast] using hv
    have hlegal : i + 2 < q.length := by omega
    have hvMask : v ∈ mask G s.P x := hab ▸ Finset.mem_union_left B hv
    have hedge : G.Adj q[i] q[q.length - 1] := by
      simpa only [hix, hlast] using (Finset.mem_filter.mp hvMask).2
    have hr := Closure.step hq (Move.rotation q i hlegal hedge)
    have hi' : i < (rotate q i).length := by simpa only [rotate_length] using hi
    have hix' : (rotate q i)[i] = x := by
      simpa [rotate, List.getElem_append, List.length_take, show i < q.length by omega] using hix
    have hprev' : (rotate q i)[i - 1] = q[i - 1] := by
      simp [rotate, List.getElem_append, List.length_take, show i - 1 < q.length by omega]
    have hlast' : (rotate q i)[(rotate q i).length - 1] = q[i + 1] := by
      simpa only [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (show (rotate q i).length - 1 < (rotate q i).length by rw [rotate_length]; omega),
        Option.some.injEq] using rotate_getLast (q := q) (i := i) (by omega)
    rw [← hab, Finset.mem_union] at hnextMask
    rcases hnextMask with ha | hb
    · exact ha
    · apply (predecessor_misses_endpoint s hr hxP hi' hix' ?_).elim
      simpa only [hprev', hlast'] using hcomplete _ hprevA _ hb
  apply restricted_path hp
  intro j hj
  constructor
  · intro hjx
    have he := (List.Nodup.getElem_inj_iff hp.2.1).mp (hjx.trans hix.symm)
    simpa only [he] using hnextA
  · intro hjx
    have he := (List.Nodup.getElem_inj_iff hp.2.1).mp (hjx.trans hix.symm)
    have he' : j = i - 1 := by omega
    simpa only [he'] using hprevA

theorem singleton_mask_not_join (s : Setup G) {t : ℕ × ℕ} (ht : s.type1 t)
    {x : V} (hx : x ∈ s.portals t) : ¬ IsJoin G (mask G s.P x) := by
  rintro ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, hd, hab, hcomplete⟩
  have haP := (Finset.mem_filter.mp (hab ▸ Finset.mem_union_left B ha)).1
  have hbP := (Finset.mem_filter.mp (hab ▸ Finset.mem_union_right A hb)).1
  obtain ⟨q, hq, hqa⟩ := endSet_ending haP
  obtain ⟨r, hr, hrb⟩ := endSet_ending hbP
  have hbound := singleton_ending_join s ht hx hab hcomplete hq ha hqa
  have hxP : x ∉ s.P := (Finset.mem_sdiff.mp (interval_mem s ht.1 (portal_mem_interval s hx))).2
  have hAr := closure_restrict_join s hxP hab hcomplete hq hbound
    (closure_trans (closure_symm s.cover.path_valid hq) hr)
  have hBr := singleton_ending_join s ht hx (by simpa only [Finset.union_comm] using hab)
    (fun y hy z hz => (hcomplete z hz y hy).symm) hr hb hrb
  have hxq : x ∈ r := by
    apply List.mem_toFinset.mp
    rw [closure_vertices hr]
    exact List.mem_toFinset.mpr ((interval_infix s t).subset (portal_mem_interval s hx))
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hxq
  have hib := outside_endpoint_index s hr hxP hi hix
  exact Finset.disjoint_left.mp hd
    ((List.isChain_iff_getElem.mp hAr.2.2 i hib.2).2.1 hix)
    ((List.isChain_iff_getElem.mp hBr.2.2 i hib.2).2.1 hix)

-- Two disjoint nonempty collars give the join inside a proper value-two mask.
theorem proper_value_two_mask_join {H A : Finset V} (hc : ConnectedOn G H)
    (ha : A.Nonempty) (hAH : A ⊆ H) (hproper : A ≠ H)
    (hnj : ¬ IsJoin G H) (hf : forestNumber G H A = 2) : IsJoin G A := by
  have hs := value_two_structure H A hc ha hAH hf
  have htwo := hs.2.2.2.2 hproper hnj
  obtain ⟨K, hK, L, hL, hne⟩ := Finset.one_lt_card.mp (show 1 < (components G (H \ A)).card by omega)
  let B := boundary G K ∩ A
  refine ⟨B, A \ B, (hs.2.2.1 K hK).1, ?_, (Finset.disjoint_left.mpr (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 h₁)), ?_,
    (hs.2.2.1 K hK).2⟩
  · obtain ⟨x, hx⟩ := (hs.2.2.1 L hL).1
    refine ⟨x, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, ?_⟩⟩
    intro hxB
    exact Finset.disjoint_left.mp (hs.2.2.2.1 K hK L hL hne) hxB hx
  · exact Finset.union_sdiff_of_subset Finset.inter_subset_right

theorem mask_of_single_support (s : Setup G) {x : V} {H : Finset V}
    (hH : H ∈ s.Hs) (hs : s.support x = {H}) : mask G s.P x = mask G H x := by
  ext y
  constructor
  · intro hy
    have hh := Finset.mem_filter.mp hy
    obtain ⟨K, hK, hyK⟩ := CoverProof.component_cover s.P y hh.1
    have hKsup : K ∈ s.support x := Finset.mem_filter.mpr
      ⟨hK, ⟨y, Finset.mem_filter.mpr ⟨hyK, hh.2⟩⟩⟩
    have heq : K = H := by simpa only [hs, Finset.mem_singleton] using hKsup
    exact Finset.mem_filter.mpr ⟨heq ▸ hyK, hh.2⟩
  · intro hy
    have hh := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hH).2.1 hh.1, hh.2⟩

-- lem:f-join, sec1_foundations.tex:300–303.
theorem split_not_join (s : Setup G) (H : Finset V) (hH : H ∈ s.Hs)
    (hb : 2 ≤ s.b H) : ¬ IsJoin G H ∧
    ∃ q : List V, InducedPath G q ∧ q.length = 4 ∧ q.toFinset ⊆ H := by
  have hnj : ¬ IsJoin G H := by
    rintro ⟨A, B, ⟨u, hu⟩, ⟨v, hv⟩, hdis, hparts, hcomplete⟩
    have hc : IsComponent G s.P H := (Finset.mem_filter.mp hH).2
    have huH : u ∈ H := hparts ▸ Finset.mem_union_left B hu
    have hvH : v ∈ H := hparts ▸ Finset.mem_union_right A hv
    obtain ⟨p, hp, hpend⟩ := endSet_ending (hc.1 huH)
    obtain ⟨q, hq, hqend⟩ := endSet_ending (hc.1 hvH)
    have hblocks : ∀ r, Closure G s.Q₀ r → 2 ≤ Setup.blocks H r := by
      intro r hr
      rw [(block_invariance s).1 H hH r hr]
      exact hb
    have hgood : GoodJoinBlock p H A := ending_good_join_block s hH hparts hdis hcomplete hp hu hpend (hblocks p hp)
    have hpq : Closure G p q := closure_trans (closure_symm s.cover.path_valid hp) hq
    have hpreserve : ∀ r, Closure G p r → GoodJoinBlock r H A := by
      intro r hr
      induction hr with
      | base => exact hgood
      | @step r t hr hm ih =>
        have hroot := closure_trans hp hr
        cases hm with
        | reverse => exact good_join_block_reverse ih
        | rotation i hi he =>
          by_cases hip : r[i] ∈ H
          · have hend : r.getLast? = some r[r.length - 1] := by
              simp only [List.getLast?_eq_getElem?,
                List.getElem?_eq_getElem (show r.length - 1 < r.length by omega)]
            have hvP := closure_endpoint_mem hroot (Or.inr hend)
            have hvH := hc.2.2 _ hip _ hvP he
            have hvA := good_join_block_endpoint s hH hparts hdis hcomplete hroot ih hvH hend
            have hsucc := rotation_successor_mem hroot hi he
            have hsH : r[i + 1] ∈ H := hc.2.2 _ hip _ hsucc
              (List.isChain_iff_getElem.mp (closure_pathList s.cover.path_valid hroot).2.2 i (by omega))
            have hsA : r[i + 1] ∈ A := by
              rw [← hparts, Finset.mem_union] at hsH
              exact hsH.resolve_right (fun hsB => join_rotation_no_switch s hH hparts hdis hcomplete
                hroot hvA hend (hblocks r hroot) hi he hsB)
            have htroot := Closure.step hroot (Move.rotation r i hi he)
            exact ending_good_join_block s hH hparts hdis hcomplete htroot hsA
              (rotate_getLast (by omega)) (hblocks _ htroot)
          · exact good_join_block_rotation ih hi hip
    exact Finset.disjoint_left.mp hdis
      (good_join_block_endpoint s hH hparts hdis hcomplete hq (hpreserve q hpq) hvH hqend) hv
  refine ⟨hnj, connected_nonjoin_path_four (Finset.mem_filter.mp hH).2.2.1 ?_ hnj⟩
  by_contra hn
  have hsmall : H.card ≤ 1 := by omega
  have hclique : Clique G H := by
    intro x hx y hy hne
    exact (hne (Finset.card_le_one.mp hsmall x hx y hy)).elim
  have := clique_one_block s H hH hclique
  omega

-- lem:f-portalmask(a), sec1_foundations.tex:861–868.
theorem singleton_portal_masks (s : Setup G) (t : ℕ × ℕ) (ht : s.type1 t)
    (x : V) (hx : x ∈ s.portals t) :
    ¬ IsJoin G (mask G s.P x) ∧
    (∀ H ∈ s.Hs, 2 ≤ s.b H → s.support x = {H} →
      mask G H x ≠ H → attachment G H x ≠ 2) ∧
    (∀ H ∈ s.Hs, 3 ≤ s.b H → attachment G H x = 2 → mask G H x ≠ H) := by
  have hn := singleton_mask_not_join s ht hx
  refine ⟨hn, ?_, ?_⟩
  · intro H hH hb hs hproper hf
    have hmask := mask_of_single_support s hH hs
    have hnonempty : (mask G H x).Nonempty := by
      have hHs : H ∈ s.support x := by simp [hs]
      exact (Finset.mem_filter.mp hHs).2
    apply hn
    rw [hmask]
    exact proper_value_two_mask_join (Finset.mem_filter.mp hH).2.2.1 hnonempty
      (Finset.filter_subset _ _) hproper (split_not_join s H hH hb).1 hf
  · intro H hH hb hf heq
    have hα := three_blocks_independent s H hH hb
    change forestNumber G H (mask G H x) = 2 at hf
    rw [heq, full_mask_independence] at hf
    omega

-- The two-rotation contradiction, expressed using the reversed interval infix.
theorem contact_interval_precedes {q₀ q r : List V} (h₀ : PathList G q₀)
    (hq : Closure G q₀ q) (hr : r.IsInfix q)
    (havoid : ∀ x ∈ r, x ∉ endSet G q₀) (hlen : 2 ≤ r.length)
    {x y v : V} (hy : r.getLast? = some y) (hx : x ∈ q) (hxr : x ∉ r)
    (hend : q.getLast? = some v) (hxv : G.Adj x v)
    (hm : mask G (endSet G q₀) x ⊆ mask G (endSet G q₀) y) :
    q.idxOf y ≤ q.idxOf x := by
  obtain ⟨a, b, rfl⟩ := hr
  have hpath := closure_pathList h₀ hq
  let i := (a ++ r ++ b).idxOf x
  have hi : i < (a ++ r ++ b).length := List.idxOf_lt_length_of_mem hx
  have hxi : (a ++ r ++ b)[i] = x := List.getElem_idxOf hi
  have hry : r[r.length - 1] = y := by
    simpa only [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show r.length - 1 < r.length by omega),
      Option.some.injEq] using hy
  have hiy : (a ++ r ++ b).idxOf y = a.length + (r.length - 1) := by
    have hbound : a.length + (r.length - 1) < (a ++ r ++ b).length := by
      simp only [List.length_append]; omega
    have hget : (a ++ r ++ b)[a.length + (r.length - 1)] = y := by
      simpa [List.getElem_append, show r.length - 1 < r.length by omega] using hry
    rw [← hget]
    exact hpath.2.1.idxOf_getElem _ _
  by_contra hn
  have hilt : i < a.length + (r.length - 1) := by change ¬ _ ≤ i at hn; omega
  have hia : i < a.length := by
    by_contra h
    have hik : i - a.length < r.length := by omega
    have hget : (a ++ r ++ b)[i] = r[i - a.length] := by
      simp [List.getElem_append, show ¬ i < a.length by omega,
        show i < a.length + r.length by omega, hik]
    exact hxr (hxi ▸ hget.symm ▸ List.getElem_mem hik)
  have hlegal : i + 2 < (a ++ r ++ b).length := by simp only [List.length_append]; omega
  have hvlast : (a ++ r ++ b)[(a ++ r ++ b).length - 1] = v := by
    simpa only [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show (a ++ r ++ b).length - 1 < (a ++ r ++ b).length by omega),
      Option.some.injEq] using hend
  have hedge : G.Adj (a ++ r ++ b)[i] (a ++ r ++ b)[(a ++ r ++ b).length - 1] := by
    simpa only [hxi, hvlast] using hxv
  have hnew := Closure.step hq (Move.rotation _ i hlegal hedge)
  have hsucc := rotation_successor_mem hq hlegal hedge
  have hxs : G.Adj x (a ++ r ++ b)[i + 1] := by
    have hh := List.isChain_iff_getElem.mp hpath.2.2 i (by omega)
    simpa only [hxi] using hh
  have hys := (Finset.mem_filter.mp (hm (Finset.mem_filter.mpr ⟨hsucc, hxs⟩))).2
  have hdrop : r.IsInfix ((a ++ r ++ b).drop (i + 1)) := by
    rw [List.append_assoc, List.drop_append_of_le_length (by omega)]
    exact List.infix_append' _ _ _
  have hrev : r.reverse.IsInfix (rotate (a ++ r ++ b) i) :=
    List.infix_append_of_infix_right hdrop.reverse
  have hyrev := infix_contact_last hnew hrev (by simpa using havoid)
    (rotate_getLast (by omega)) (by simpa using List.mem_of_mem_getLast? hy) hys
  have hyhead : r.head? = some y := by simpa only [List.getLast?_reverse] using hyrev
  have h0 : r[0] = y := by
    simpa only [List.head?_eq_getElem?,
      List.getElem?_eq_getElem (show 0 < r.length by omega), Option.some.injEq] using hyhead
  have hnd : r.Nodup := (List.infix_append a r b).sublist.nodup hpath.2.1
  have heq := (List.Nodup.getElem_inj_iff hnd).mp (h0.trans hry.symm)
  omega

-- lem:f-portalmask(b), sec1_foundations.tex:869–873; indices express strict order.
theorem portal_order (s : Setup G) (t₁ t₂ : ℕ × ℕ) (ht₁ : t₁ ∈ s.intervals)
    (ht₂ : s.type2 t₂) (ht : t₁ ≠ t₂) (x₁ x₂ : V)
    (hx₁ : x₁ ∈ s.portals t₁) (hx₂ : x₂ ∈ s.portals t₂)
    (hm : mask G s.P x₁ ⊆ mask G s.P x₂)
    (q : List V) (hq : Closure G s.Q₀ q) (v : V)
    (hv : v ∈ mask G s.P x₁) (hend : q.getLast? = some v) :
    q.idxOf x₂ < q.idxOf x₁ ∧ q.idxOf x₁ < q.idxOf v := by
  have h₁ := portal_mem_interval s hx₁
  have h₂ := portal_mem_interval s hx₂
  have havoid₁ := (Finset.mem_sdiff.mp (interval_mem s ht₁ h₁)).2
  have havoid₂ : ∀ y ∈ s.interval t₂, y ∉ endSet G s.Q₀ :=
    fun _ hy => (Finset.mem_sdiff.mp (interval_mem s ht₂.1 hy)).2
  have hdis := intervals_disjoint s ht₁ ht₂.1 ht
  have hnot : x₁ ∉ s.interval t₂ := fun hh => Finset.disjoint_left.mp hdis
    (List.mem_toFinset.mpr h₁) (List.mem_toFinset.mpr hh)
  have hmem₁ : x₁ ∈ q := by
    apply List.mem_toFinset.mp
    rw [closure_vertices hq]
    exact (interval_infix s t₁).subset h₁ |> List.mem_toFinset.mpr
  have hmem₂ : x₂ ∈ q := by
    apply List.mem_toFinset.mp
    rw [closure_vertices hq]
    exact (interval_infix s t₂).subset h₂ |> List.mem_toFinset.mpr
  have hv₁ := Finset.mem_filter.mp hv
  have hv₂ := Finset.mem_filter.mp (hm hv)
  have hle : q.idxOf x₂ ≤ q.idxOf x₁ := by
    rcases interval_infix_closure s ht₂.1 hq with hr | hr
    · have hh := infix_contact_last hq hr havoid₂ hend h₂ hv₂.2
      exact contact_interval_precedes (q₀ := s.Q₀) s.cover.path_valid hq hr havoid₂ ht₂.2 hh hmem₁
        hnot hend hv₁.2 hm
    · have hh := infix_contact_last hq hr (by simpa only [List.mem_reverse] using havoid₂) hend
        (by simpa using h₂) hv₂.2
      exact contact_interval_precedes (q₀ := s.Q₀) s.cover.path_valid hq hr (by simpa only [List.mem_reverse] using havoid₂)
        (by simpa using ht₂.2) hh hmem₁ (by simpa using hnot) hend hv₁.2 hm
  have hidx₁ := List.idxOf_lt_length_of_mem hmem₁
  have hidx₂ := List.idxOf_lt_length_of_mem hmem₂
  have hne : q.idxOf x₂ ≠ q.idxOf x₁ := by
    intro hh
    have he : x₁ = x₂ := by
      have ha := List.getElem_idxOf hidx₁
      have hb := List.getElem_idxOf hidx₂
      simpa only [hh, ha] using hb
    exact hnot (he ▸ h₂)
  have hpath := closure_pathList s.cover.path_valid hq
  have hvlast : q[q.length - 1] = v := by
    simpa only [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show q.length - 1 < q.length by omega),
      Option.some.injEq] using hend
  have hiv : q.idxOf v = q.length - 1 := by
    rw [← hvlast]; exact hpath.2.1.idxOf_getElem _ _
  have hnlast : q.idxOf x₁ ≠ q.length - 1 := by
    intro hh
    have he : x₁ = v := by
      have ha := List.getElem_idxOf hidx₁
      simpa only [hh, hvlast] using ha.symm
    exact havoid₁ (he ▸ hv₁.1)
  exact ⟨by omega, by omega⟩

-- lem:f-portalmask(c), sec1_foundations.tex:874–876.
theorem distinct_portal_masks (s : Setup G) (t₁ t₂ : ℕ × ℕ)
    (ht₁ : s.type2 t₁) (ht₂ : s.type2 t₂) (x₁ x₂ : V)
    (hx₁ : x₁ ∈ s.portals t₁) (hx₂ : x₂ ∈ s.portals t₂) (hne : x₁ ≠ x₂) :
    mask G s.P x₁ ≠ mask G s.P x₂ := by
  intro heq
  have hxS : x₁ ∈ s.Sall := Finset.mem_biUnion.mpr ⟨t₁, ht₁.1, hx₁⟩
  obtain ⟨v, hv⟩ := (interval_rigidity s).2.2.2 x₁ hxS
  have hv₂ : v ∈ mask G s.P x₂ := heq ▸ hv
  by_cases ht : t₁ = t₂
  · subst t₂
    have h₁ : (s.interval t₁).head? = some x₁ ∨
        (s.interval t₁).getLast? = some x₁ := by
      simpa [Setup.portals] using hx₁
    have h₂ : (s.interval t₁).head? = some x₂ ∨
        (s.interval t₁).getLast? = some x₂ := by
      simpa [Setup.portals] using hx₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact hne (Option.some.inj (h₁.symm.trans h₂))
    · exact Finset.disjoint_left.mp ((interval_rigidity s).2.2.1 t₁ ht₁ x₁ x₂
        ⟨h₁, h₂⟩) hv hv₂
    · exact Finset.disjoint_left.mp ((interval_rigidity s).2.2.1 t₁ ht₁ x₂ x₁
        ⟨h₂, h₁⟩) hv₂ hv
    · exact hne (Option.some.inj (h₁.symm.trans h₂))
  · have hvP : v ∈ s.P := (Finset.mem_filter.mp hv).1
    obtain ⟨q, hq, hend⟩ := endSet_ending hvP
    have h₁ := (portal_order s t₁ t₂ ht₁.1 ht₂ ht x₁ x₂ hx₁ hx₂
      (Finset.subset_of_eq heq) q hq v hv hend).1
    have h₂ := (portal_order s t₂ t₁ ht₂.1 ht₁ (Ne.symm ht) x₂ x₁ hx₂ hx₁
      (Finset.subset_of_eq heq.symm) q hq v hv₂ hend).1
    omega
end K3

-- Package axiom audit.
#print axioms K3.pathList_to_walk
#print axioms K3.spanning_pathList_traceable
#print axioms K3.cycleList_to_cycle
#print axioms K3.factor_of_cycle_partition
#print axioms K3.cycleList_path_from
#print axioms K3.cover_long_path
#print axioms K3.pathList_plus_map
#print axioms K3.cycleList_plus_map
#print axioms K3.close_path_through_none
#print axioms K3.factor_of_long_cover
#print axioms K3.factor_exists
#print axioms K3.factor_cycle_closed
#print axioms K3.factor_cycle_reachable_iff
#print axioms K3.reverse_pathList
#print axioms K3.rotate_pathList
#print axioms K3.rotate_length
#print axioms K3.rotate_mem
#print axioms K3.reverse_reverse
#print axioms K3.closure_pathList
#print axioms K3.closure_vertices
#print axioms K3.endSet_subset
#print axioms K3.endSet_ending
#print axioms K3.rotate_getLast
#print axioms K3.closure_endpoint_mem
#print axioms K3.rotation_successor_mem
#print axioms K3.rotation_preserves_infix
#print axioms K3.closure_preserves_infix
#print axioms K3.interval_mem
#print axioms K3.interval_infix
#print axioms K3.interval_infix_closure
#print axioms K3.infix_contact_last
#print axioms K3.interval_interior_no_contact
#print axioms K3.interval_portals_disjoint
#print axioms K3.interval_portal_contact
#print axioms K3.run_eq_of_overlap
#print axioms K3.interval_index
#print axioms K3.intervals_disjoint
#print axioms K3.portal_mem_interval
#print axioms K3.runs_nonempty
#print axioms K3.component_block_pos
#print axioms K3.interval_rigidity
#print axioms K3.two_cycle_sequence
#print axioms K3.two_cycle_merge
#print axioms K3.listEdge_getElem
#print axioms K3.cycleEdge_mem
#print axioms K3.cycleList_of_edges
#print axioms K3.listEdge_walk
#print axioms K3.factor_cycle_edges
#print axioms K3.setup_main_cycle
#print axioms K3.setup_residual_cycle
#print axioms K3.two_cycle_replace
#print axioms K3.setup_cycle_disjoint
#print axioms K3.setup_forbids_spanning_two_cycles
#print axioms K3.pathList_append
#print axioms K3.setup_no_endpoint_outside
#print axioms K3.endpoint_neighbors_mem
#print axioms K3.connected_crossing
#print axioms K3.setup_outside_nonempty
#print axioms K3.setup_path_length_three
#print axioms K3.closure_nonclosed
#print axioms K3.exists_run_index
#print axioms K3.interval_cover
#print axioms K3.boundary_mem_portals
#print axioms K3.endpoint_confinement
#print axioms K3.cycleList_mono
#print axioms K3.factor_component_list
#print axioms K3.cover_with_factor_edges
#print axioms K3.setup_exists
#print axioms K3.nonsuffix_block_nonadjacent
#print axioms K3.run_reverse
#print axioms K3.blocks_reverse
#print axioms K3.block_invariance
#print axioms K3.split_not_join
#print axioms K3.clique_one_block
#print axioms K3.three_blocks_independent
#print axioms K3.singleton_portal_masks
#print axioms K3.contact_interval_precedes
#print axioms K3.portal_order
#print axioms K3.distinct_portal_masks

-- Round 3 helpers, including the private counting and neighbor invariants.
#print axioms K3.blocks_eq_runEnds
#print axioms K3.blocks_eq_endCount
#print axioms K3.endCount_nil
#print axioms K3.endCount_cons
#print axioms K3.endCount_append
#print axioms K3.blocks_append
#print axioms K3.blocks_rotation
#print axioms K3.component_end_sum
#print axioms K3.blocks_components
#print axioms K3.endCount_complement
#print axioms K3.interval_block_count
#print axioms K3.exists_nonsuffix_run
#print axioms K3.connectedOn_crossing
#print axioms K3.join_complement_disconnected
#print axioms K3.complement_component_complete
#print axioms K3.connected_nonjoin_path_four
#print axioms K3.join_right_boundary
#print axioms K3.restricted_path
#print axioms K3.closure_trans
#print axioms K3.rotate_involutive
#print axioms K3.closure_symm
#print axioms K3.outside_endpoint_index
#print axioms K3.predecessor_misses_endpoint
#print axioms K3.closure_restrict_join
#print axioms K3.singleton_restricted
#print axioms K3.singleton_ending_join
#print axioms K3.singleton_mask_not_join
#print axioms K3.proper_value_two_mask_join
#print axioms K3.mask_of_single_support

-- Round 4 rotation geometry and partition invariants.
#print axioms K3.rotate_getElem_prefix
#print axioms K3.rotate_getElem_suffix
#print axioms K3.run_rotate_prefix
#print axioms K3.run_rotate_suffix
#print axioms K3.independent_triple_bound
#print axioms K3.middle_block_contact_triple
#print axioms K3.run_before_of_index
#print axioms K3.first_block_contact_triple
#print axioms K3.runs_ordered
#print axioms K3.exists_other_nonsuffix
#print axioms K3.endpoint_contact_suffix
#print axioms K3.run_color_constant
#print axioms K3.closure_block_color
#print axioms K3.join_boundary_index
#print axioms K3.join_rotation_no_switch
#print axioms K3.run_rotate_suffix_full
#print axioms K3.good_join_block_endpoint
#print axioms K3.ending_good_join_block
#print axioms K3.good_join_block_reverse
#print axioms K3.good_join_block_rotation
