/- Independent two-factor infrastructure. No import of Imported/Forest/Closure.
The matching gadget uses two slots at each vertex and two ports per edge.
Unused edges match their ports together; used edges match both ports to slots.
Arbitrary Tutte cuts are normalized by local restorations and a minimum-cardinality choice. -/
import K3.Defs
import Mathlib.Combinatorics.SimpleGraph.Tutte

namespace K3.CoverProof
open SimpleGraph
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges between sets, counted as ordered pairs. For disjoint sets each edge
has exactly one orientation in this product. -/
def crossEdges (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter fun e => G.Adj e.1 e.2).card

def residualComponents (G : SimpleGraph V) (S T : Finset V) : Finset (Finset V) :=
  components G (Finset.univ \ (S ∪ T))

def oddCount (G : SimpleGraph V) (S T : Finset V) : ℕ :=
  ((residualComponents G S T).filter fun C => Odd (crossEdges G C T)).card

def zeroCount (G : SimpleGraph V) (S T : Finset V) : ℕ :=
  ((residualComponents G S T).filter fun C => crossEdges G C T = 0).card

def degreeOutside (G : SimpleGraph V) (S : Finset V) (t : V) : ℕ :=
  ((Finset.univ \ S).filter (G.Adj t)).card

/-- Signed Tutte deficiency, not natural subtraction. -/
def delta (G : SimpleGraph V) (S T : Finset V) : ℤ :=
  2 * (S.card : ℤ) - 2 * T.card + (∑ t ∈ T, (degreeOutside G S t : ℤ)) - oddCount G S T

def deltaStar (G : SimpleGraph V) (S T : Finset V) : ℤ :=
  delta G S T - 2 * zeroCount G S T

theorem deltaStar_le_delta (G : SimpleGraph V) (S T : Finset V) :
    deltaStar G S T ≤ delta G S T := by
  unfold deltaStar
  have : 0 ≤ (zeroCount G S T : ℤ) := Int.natCast_nonneg _
  omega

/-- Ports are oriented edges; the two copies of an edge are distinct. -/
abbrev Port (G : SimpleGraph V) := {e : V × V // G.Adj e.1 e.2}
abbrev GadgetVertex (G : SimpleGraph V) := (V × Fin 2) ⊕ Port G

def matchingGadget (G : SimpleGraph V) : SimpleGraph (GadgetVertex G) where
  Adj a b := match a, b with
    | .inl s, .inr e => s.1 = e.val.1
    | .inr e, .inl s => s.1 = e.val.1
    | .inr e, .inr f => e.val.1 = f.val.2 ∧ e.val.2 = f.val.1
    | .inl _, .inl _ => False
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> simp_all [eq_comm]⟩
  loopless := ⟨by
    intro a
    cases a with
    | inl s => exact id
    | inr e => exact fun h => e.property.ne h.1⟩

/-- A fixed-point-free adjacency-preserving pairing gives a perfect matching. -/
theorem matching_of_involution {W : Type*} (H : SimpleGraph W) (f : W → W)
    (hf : Function.Involutive f) (ha : ∀ x, H.Adj x (f x)) :
    ∃ M : H.Subgraph, M.IsPerfectMatching := by
  let M : H.Subgraph := {
    verts := Set.univ
    Adj := fun x y => f x = y
    adj_sub := fun {x y} h => h ▸ ha x
    symm := ⟨fun x y h => by rw [← h, hf]⟩
    edge_vert := fun _ => Set.mem_univ _ }
  refine ⟨M, ?_, fun _ => Set.mem_univ _⟩
  intro x _
  exact ⟨f x, rfl, fun y hy => Eq.symm hy⟩

/-- Encode the factor by pairing each slot with its enumerated incident edge.
The ports of every unused edge are paired together. -/
theorem gadget_matching_of_factor (G : SimpleGraph V) (F : TwoFactor G) :
    ∃ M : (matchingGadget G).Subgraph, M.IsPerfectMatching := by
  let e (v : V) : Fin 2 ≃ {w // F.graph.Adj v w} :=
    (Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card] using F.regular v)).symm
  let f : GadgetVertex G → GadgetVertex G := fun a => match a with
    | .inl s => .inr ⟨(s.1, (e s.1 s.2).val), F.subgraph (e s.1 s.2).property⟩
    | .inr p => if h : F.graph.Adj p.val.1 p.val.2 then
        .inl (p.val.1, (e p.val.1).symm ⟨p.val.2, h⟩)
      else .inr ⟨(p.val.2, p.val.1), p.property.symm⟩
  apply matching_of_involution (matchingGadget G) f
  · intro a
    cases a with
    | inl s =>
      simp only [f, dif_pos (e s.1 s.2).property]
      have h : (⟨(e s.1 s.2).val, (e s.1 s.2).property⟩ : {w // F.graph.Adj s.1 w}) = e s.1 s.2 := rfl
      rw [h, Equiv.symm_apply_apply]
    | inr p =>
      by_cases h : F.graph.Adj p.val.1 p.val.2
      · simp only [f, dif_pos h, Equiv.apply_symm_apply]
      · have h' : ¬ F.graph.Adj p.val.2 p.val.1 := fun hh => h hh.symm
        simp only [f, dif_neg h, dif_neg h']
  · intro a
    cases a with
    | inl s => rfl
    | inr p =>
      by_cases h : F.graph.Adj p.val.1 p.val.2
      · simp only [f, dif_pos h, matchingGadget]
      · simp only [f, dif_neg h, matchingGadget]
        exact ⟨trivial, trivial⟩

/-- Every slot must be paired to a port based at the same vertex. -/
theorem slot_partner (G : SimpleGraph V) (M : (matchingGadget G).Subgraph)
    (hM : M.IsPerfectMatching) (v : V) (i : Fin 2) :
    ∃ w, ∃ h : G.Adj v w, M.Adj (.inl (v, i)) (.inr ⟨(v, w), h⟩) := by
  obtain ⟨z, hz, _⟩ := hM.1 (hM.2 (.inl (v, i)))
  cases z with
  | inl s => exact (M.adj_sub hz).elim
  | inr p =>
    have hp : v = p.val.1 := M.adj_sub hz
    rcases p with ⟨⟨a, b⟩, hab⟩
    dsimp at hp
    subst a
    exact ⟨b, hab, hz⟩

/-- Decode precisely the edges whose two ports are not paired together. -/
theorem factor_of_gadget_matching (G : SimpleGraph V) (M : (matchingGadget G).Subgraph)
    (hM : M.IsPerfectMatching) : Nonempty (TwoFactor G) := by
  let H : SimpleGraph V := {
    Adj := fun v w => ∃ h : G.Adj v w,
      ¬ M.Adj (.inr ⟨(v, w), h⟩) (.inr ⟨(w, v), h.symm⟩)
    symm := ⟨fun v w ⟨h, hn⟩ => ⟨h.symm, fun hh => hn hh.symm⟩⟩
    loopless := ⟨fun v ⟨h, _⟩ => G.irrefl h⟩ }
  refine ⟨⟨H, fun {v w} h => h.choose, ?_⟩⟩
  intro v
  have existsSlot : ∀ w, H.Adj v w → ∃ i : Fin 2,
      ∃ h : G.Adj v w, M.Adj (.inl (v, i)) (.inr ⟨(v, w), h⟩) := by
    rintro w ⟨h, hn⟩
    obtain ⟨z, hz, _⟩ := hM.1 (hM.2 (.inr ⟨(v, w), h⟩))
    cases z with
    | inl s =>
      have hs : s.1 = v := M.adj_sub hz
      rcases s with ⟨a, i⟩
      dsimp at hs
      subst a
      exact ⟨i, h, hz.symm⟩
    | inr p =>
      have hp : v = p.val.2 ∧ w = p.val.1 := M.adj_sub hz
      have he : p = ⟨(w, v), h.symm⟩ := Subtype.ext (Prod.ext hp.2.symm hp.1.symm)
      exact (hn (he ▸ hz)).elim
  choose n hn hm using slot_partner G M hM v
  have hnH : ∀ i, H.Adj v (n i) := by
    intro i
    refine ⟨hn i, ?_⟩
    intro hbad
    have he := hM.1.eq_of_adj_left (hm i).symm hbad
    cases he
  let f : Fin 2 → {w // H.Adj v w} := fun i => ⟨n i, hnH i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have he : n i = n j := congrArg Subtype.val hij
      have hp : (⟨(v, n i), hn i⟩ : Port G) = ⟨(v, n j), hn j⟩ :=
        Subtype.ext (Prod.ext rfl he)
      have hh := hM.1.eq_of_adj_right (hm i) (hp.symm ▸ hm j)
      exact congrArg Prod.snd (Sum.inl.inj hh)
    · intro w
      obtain ⟨i, h, hi⟩ := existsSlot w w.property
      have hh := hM.1.eq_of_adj_left (hm i) hi
      refine ⟨i, Subtype.ext ?_⟩
      exact congrArg (fun p : Port G => p.val.2) (Sum.inr.inj hh)
  have hc := Fintype.card_congr (Equiv.ofBijective f hf)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hc.symm

/-- Encoding/decoding slots as the two incident factor edges. -/
theorem factor_iff_gadget_matching (G : SimpleGraph V) :
    Nonempty (TwoFactor G) ↔ ∃ M : (matchingGadget G).Subgraph, M.IsPerfectMatching := by
  constructor
  · rintro ⟨F⟩
    exact gadget_matching_of_factor G F
  · rintro ⟨M, hM⟩
    exact factor_of_gadget_matching G M hM

variable {G : SimpleGraph V}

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


/-- The represented components partition their ambient vertex set. -/
theorem components_partition (G : SimpleGraph V) (S : Finset V) :
    (components G S).biUnion id = S ∧
      (↑(components G S) : Set (Finset V)).PairwiseDisjoint id := by
  constructor
  · ext x
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨C, hC, hx⟩
      exact (Finset.mem_filter.mp hC).2.1 hx
    · exact component_cover S x
  · intro C hC D hD hne
    apply Finset.disjoint_left.mpr
    intro x hxC hxD
    obtain ⟨hCS, hcC, hclosedC⟩ := (Finset.mem_filter.mp hC).2
    obtain ⟨hDS, hcD, hclosedD⟩ := (Finset.mem_filter.mp hD).2
    apply hne
    apply Finset.Subset.antisymm
    · exact connected_subset_closed hcC ⟨x, Finset.mem_inter.mpr ⟨hxC, hxD⟩⟩
        (fun a ha b hb => hclosedD a ha b (hCS hb))
    · exact connected_subset_closed hcD ⟨x, Finset.mem_inter.mpr ⟨hxD, hxC⟩⟩
        (fun a ha b hb => hclosedC a ha b (hDS hb))

/-- Induced connectedness is preserved by an injective graph embedding. -/
theorem connectedOn_image_iff (G : SimpleGraph V) {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (f : G ↪g H) (C : Finset V) :
    ConnectedOn H (C.image f) ↔ ConnectedOn G C := by
  let e : (G.induce (C : Set V)) ≃g H.induce (C.image f : Set W) := {
    toEquiv := (Equiv.Set.image f C f.injective).trans
      (Equiv.setCongr (Finset.coe_image.symm))
    map_rel_iff' := f.map_rel_iff }
  exact ⟨fun hc => hc.map e.symm.toHom e.symm.surjective,
    fun hc => hc.map e.toHom e.surjective⟩

/-- Component transport only needs an embedding on the ambient vertex set. -/
theorem components_image (G : SimpleGraph V) {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (f : G ↪g H) (U : Finset V) :
    components H (U.image f) = (components G U).image (fun C => C.image f) := by
  have forward : ∀ C ∈ components G U, C.image f ∈ components H (U.image f) := by
    intro C hC
    obtain ⟨hCU, hc, hcl⟩ := (Finset.mem_filter.mp hC).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Finset.image_subset_image hCU,
      (connectedOn_image_iff G f C).mpr hc, ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨b, hcl a ha b hb (f.map_rel_iff.mp hxy), rfl⟩
  apply Finset.Subset.antisymm
  · intro D hD
    obtain ⟨hDU, hc, hcl⟩ := (Finset.mem_filter.mp hD).2
    let C := U.filter fun x => f x ∈ D
    have he : C.image f = D := by
      ext y
      simp only [C, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hDU hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    refine Finset.mem_image.mpr ⟨C, ?_, he⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Finset.filter_subset _ _,
      (connectedOn_image_iff G f C).mp (he.symm ▸ hc), ?_⟩
    intro x hx y hy hxy
    exact Finset.mem_filter.mpr ⟨hy, hcl (f x) (Finset.mem_filter.mp hx).2
      (f y) (Finset.mem_image.mpr ⟨y, hy, rfl⟩) (f.map_rel_iff.mpr hxy)⟩
  · exact Finset.image_subset_iff.mpr forward


/-- The finite-set component representation agrees with quotient supports. -/
theorem isComponent_univ_iff (G : SimpleGraph V) (C : Finset V) :
    IsComponent G Finset.univ C ↔
      ∃ c : G.ConnectedComponent, c.supp = (C : Set V) := by
  constructor
  · intro h
    obtain ⟨x⟩ := h.2.1.nonempty
    refine ⟨G.connectedComponentMk x.val, ?_⟩
    ext y
    constructor
    · intro hy
      have hr : G.Reachable x.val y :=
        (SimpleGraph.ConnectedComponent.eq.mp hy).symm
      obtain ⟨q⟩ := hr
      have step : ∀ {a b}, G.Walk a b → a ∈ C → b ∈ C := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a b c hab q ih =>
          exact fun ha => ih (h.2.2 a ha b (Finset.mem_univ _) hab)
      exact step q x.property
    · intro hy
      exact SimpleGraph.ConnectedComponent.eq.mpr
        ((h.2.1.preconnected ⟨y, hy⟩ x).map
          (SimpleGraph.Embedding.induce (C : Set V)).toHom)
  · rintro ⟨c, hc⟩
    refine ⟨Finset.subset_univ _, ?_, ?_⟩
    · change (G.induce (C : Set V)).Connected
      rw [← hc]
      exact c.connected_toSimpleGraph
    · intro x hx y _ hxy
      have hx' : x ∈ c.supp := by simpa [hc] using hx
      simpa [hc] using c.mem_supp_of_adj_mem_supp hx' hxy

/-- Count odd quotient components using finite vertex sets. -/
theorem oddComponents_eq_finset (G : SimpleGraph V) :
    G.oddComponents.ncard =
      ((components G Finset.univ).filter fun C => Odd C.card).card := by
  rw [Set.ncard_eq_toFinset_card']
  apply Finset.card_bij (fun c _ => c.supp.toFinset)
  · intro c hc
    have ho : Odd c.supp.ncard := by
      simpa only [Set.mem_toFinset, SimpleGraph.oddComponents, Set.mem_setOf_eq] using hc
    simp only [Finset.mem_filter, components, Finset.mem_univ, true_and]
    exact ⟨(isComponent_univ_iff G _).mpr ⟨c, by simp⟩, by simpa only [Set.ncard_eq_toFinset_card'] using ho⟩
  · intro c _ d _ h
    apply SimpleGraph.ConnectedComponent.supp_injective
    simpa only [Set.coe_toFinset] using congrArg (fun F : Finset V => (F : Set V)) h
  · intro C hC
    obtain ⟨hC, ho⟩ := Finset.mem_filter.mp hC
    obtain ⟨c, hc⟩ := (isComponent_univ_iff G C).mp (Finset.mem_filter.mp hC).2
    refine ⟨c, ?_, ?_⟩
    · apply Set.mem_toFinset.mpr
      change Odd c.supp.ncard
      simpa only [hc, Set.ncard_coe_finset] using ho
    · simp [hc]

/-- Transport odd-component counts through an embedding onto an ambient set. -/
theorem oddComponents_embedding {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (G : SimpleGraph V) (f : H ↪g G) :
    H.oddComponents.ncard =
      ((components G (Finset.univ.image f)).filter fun C => Odd C.card).card := by
  rw [oddComponents_eq_finset, components_image H f]
  rw [Finset.filter_image]
  simp only [Finset.card_image_of_injective _ f.injective]
  rw [Finset.card_image_of_injective]
  exact fun A B h => (Finset.image_inj f.injective).mp h

/-- Mathlib's deleteVerts count in the finite-set component representation. -/
theorem oddComponents_deleteVerts (G : SimpleGraph V) (U : Finset V) :
    ((⊤ : G.Subgraph).deleteVerts (U : Set V)).coe.oddComponents.ncard =
      ((components G (Finset.univ \ U)).filter fun C => Odd C.card).card := by
  let H := ((⊤ : G.Subgraph).deleteVerts (U : Set V)).coe
  let f : H ↪g G := {
    toFun := Subtype.val
    inj' := Subtype.val_injective
    map_rel_iff' := by
      intro a b
      have ha : a.val ∉ U := a.property.2
      have hb : b.val ∉ U := b.property.2
      simp [H, Subgraph.coe_adj, ha, hb] }
  have he : Finset.univ.image f = Finset.univ \ U := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨a, rfl⟩
      exact a.property.2
    · intro hx
      exact ⟨⟨x, ⟨Set.mem_univ _, hx⟩⟩, rfl⟩
  simpa [he] using oddComponents_embedding H G f

/-- Two components with a common vertex coincide. -/
theorem isComponent_eq_of_mem (G : SimpleGraph V) {A C D : Finset V}
    (hC : IsComponent G A C) (hD : IsComponent G A D)
    {x : V} (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  apply Finset.Subset.antisymm
  · exact connected_subset_closed hC.2.1 ⟨x, Finset.mem_inter.mpr ⟨hxC, hxD⟩⟩
      (fun a ha b hb => hD.2.2 a ha b (hC.1 hb))
  · exact connected_subset_closed hD.2.1 ⟨x, Finset.mem_inter.mpr ⟨hxD, hxC⟩⟩
      (fun a ha b hb => hC.2.2 a ha b (hD.1 hb))

/-- An isolated vertex is a singleton component of the ambient set. -/
theorem isolated_isComponent (G : SimpleGraph V) (A : Finset V) (x : V)
    (hx : x ∈ A) (hi : ∀ y ∈ A, ¬ G.Adj x y) : IsComponent G A {x} := by
  refine ⟨by simpa, (singleton_tree (G := G) x).connected, ?_⟩
  intro a ha b hb hab
  have he : a = x := Finset.mem_singleton.mp ha
  subst a
  exact (hi b hb hab).elim

/-- Inserting a vertex merges exactly the old components meeting its new component. -/
theorem components_insert_partition (G : SimpleGraph V) (A : Finset V) (x : V)
    (hx : x ∉ A) (M : Finset V) (hM : IsComponent G (insert x A) M) (hxM : x ∈ M) :
    components G (insert x A) = insert M ((components G A).filter fun C => Disjoint C M) ∧
    ((components G A).filter fun C => ¬ Disjoint C M).biUnion id = M.erase x := by
  have sub (C : Finset V) (hC : IsComponent G A C) (hi : ¬ Disjoint C M) : C ⊆ M := by
    apply connected_subset_closed hC.2.1
      (Finset.not_disjoint_iff_nonempty_inter.mp hi)
    exact fun a ha b hb => hM.2.2 a ha b (Finset.mem_insert_of_mem (hC.1 hb))
  have disjcomp (C : Finset V) (hC : IsComponent G A C) (hi : Disjoint C M) :
      IsComponent G (insert x A) C := by
    refine ⟨hC.1.trans (Finset.subset_insert _ _), hC.2.1, ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (Finset.disjoint_left.mp hi ha (hM.2.2 _ hxM a
        (Finset.mem_insert_of_mem (hC.1 ha)) hab.symm)).elim
    · exact hC.2.2 a ha b hb hab
  constructor
  · ext C
    simp only [components, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · intro hC
      by_cases he : C = M
      · exact Or.inl he
      · have hd : Disjoint C M := by
          apply Finset.disjoint_left.mpr
          intro y hy hyM
          exact he (isComponent_eq_of_mem G hC hM hy hyM)
        right
        refine ⟨⟨?_, hC.2.1, ?_⟩, hd⟩
        · intro y hy
          exact (Finset.mem_insert.mp (hC.1 hy)).resolve_left
            (fun he => Finset.disjoint_left.mp hd hy (he.symm ▸ hxM))
        · intro a ha b hb hab
          exact hC.2.2 a ha b (Finset.mem_insert_of_mem hb) hab
    · rintro (rfl | ⟨hC, hd⟩)
      · exact hM
      · exact disjcomp C hC hd
  · ext y
    simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq, Finset.mem_erase]
    constructor
    · rintro ⟨C, ⟨hC, hi⟩, hy⟩
      have hc := (Finset.mem_filter.mp hC).2
      exact ⟨fun he => hx (he ▸ hc.1 hy), sub C hc hi hy⟩
    · rintro ⟨hyx, hyM⟩
      have hyA : y ∈ A := (Finset.mem_insert.mp (hM.1 hyM)).resolve_left hyx
      obtain ⟨C, hC, hyC⟩ := component_cover A y hyA
      exact ⟨C, ⟨hC, fun hd => Finset.disjoint_left.mp hd hyC hyM⟩, hyC⟩

/-- Every component merged when x is restored has a neighbor of x. -/
theorem merged_component_has_neighbor (G : SimpleGraph V) (A : Finset V) (x : V)
    (hx : x ∉ A) (M C : Finset V) (hM : IsComponent G (insert x A) M)
    (hxM : x ∈ M) (hC : IsComponent G A C) (hi : ¬ Disjoint C M) :
    ∃ y ∈ C, G.Adj x y := by
  by_contra! hn
  have hc : IsComponent G (insert x A) C := by
    refine ⟨hC.1.trans (Finset.subset_insert _ _), hC.2.1, ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hn a ha hab.symm).elim
    · exact hC.2.2 a ha b hb hab
  obtain ⟨y, hy⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hi
  have he := isComponent_eq_of_mem G hc hM
    (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hy).2
  exact hx (hC.1 (he.symm ▸ hxM))

/-- The parity of the number of odd components is the parity of the ambient order. -/
theorem odd_components_card_iff (G : SimpleGraph V) (A : Finset V) :
    Odd ((components G A).filter fun C => Odd C.card).card ↔ Odd A.card := by
  let H := G.induce (A : Set V)
  let f : H ↪g G := SimpleGraph.Embedding.induce (A : Set V)
  have he : Finset.univ.image f = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.property
    · intro hx
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  have hh := oddComponents_embedding H G f
  rw [he] at hh
  rw [← hh, SimpleGraph.odd_ncard_oddComponents]
  simp [Nat.card_coe_set_eq]

/-- Restoring a vertex which meets at most two old components loses at most
one odd component. Parity sharpens the immediate bound of two to one. -/
theorem odd_components_insert_le (G : SimpleGraph V) (A : Finset V) (x : V)
    (hx : x ∉ A)
    (hn : ((components G A).filter fun C => ∃ y ∈ C, G.Adj x y).card ≤ 2) :
    ((components G A).filter fun C => Odd C.card).card ≤
      ((components G (insert x A)).filter fun C => Odd C.card).card + 1 := by
  let O := (components G A).filter fun C => Odd C.card
  let N := (components G (insert x A)).filter fun C => Odd C.card
  let P : Finset V → Prop := fun C => ∃ y ∈ C, G.Adj x y
  have hsmall : (O.filter P).card ≤ 2 := by
    apply le_trans (Finset.card_le_card ?_) hn
    exact fun C hC => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1, (Finset.mem_filter.mp hC).2⟩
  have hkeep : (O.filter fun C => ¬ P C).card ≤ N.card := by
    apply Finset.card_le_card
    intro C hC
    obtain ⟨hC, hnot⟩ := Finset.mem_filter.mp hC
    obtain ⟨hc, ho⟩ := Finset.mem_filter.mp hC
    have hc := (Finset.mem_filter.mp hc).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ho⟩
    refine ⟨hc.1.trans (Finset.subset_insert _ _), hc.2.1, ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hnot ⟨a, ha, hab.symm⟩).elim
    · exact hc.2.2 a ha b hb hab
  have hsplit := Finset.card_filter_add_card_filter_not (s := O) P
  have hbound : O.card ≤ N.card + 2 := by omega
  have hparA := odd_components_card_iff G A
  have hparN := odd_components_card_iff G (insert x A)
  rw [Finset.card_insert_of_notMem hx] at hparN
  change Odd O.card ↔ Odd A.card at hparA
  change Odd N.card ↔ Odd (A.card + 1) at hparN
  have hne : O.card ≠ N.card + 2 := by
    intro he
    rw [he] at hparA
    simp only [Nat.odd_iff] at hparA hparN
    omega
  change O.card ≤ N.card + 1
  omega

/-- Reachability in the ambient induced graph stays inside a represented component. -/
theorem component_mem_of_reachable (G : SimpleGraph V) (A C : Finset V)
    (hC : IsComponent G A C) (a b : (A : Set V))
    (ha : a.val ∈ C) (hr : (G.induce (A : Set V)).Reachable a b) : b.val ∈ C := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ha
  | @cons a b c hab p ih =>
    exact ih (hC.2.2 a ha b b.property hab)

/-- If every neighbor is connected to a fixed survivor or is a single exceptional
vertex, it meets at most two components. -/
theorem neighbor_components_le_two (G : SimpleGraph V) (A : Finset V)
    (x a b : V) (ha : a ∈ A)
    (h : ∀ y (hy : y ∈ A), G.Adj x y →
      (G.induce (A : Set V)).Reachable ⟨y, hy⟩ ⟨a, ha⟩ ∨ y = b) :
    ((components G A).filter fun C => ∃ y ∈ C, G.Adj x y).card ≤ 2 := by
  obtain ⟨C, hC, haC⟩ := component_cover (G := G) A a ha
  have hc := (Finset.mem_filter.mp hC).2
  let D := if hb : b ∈ A then (component_cover (G := G) A b hb).choose else ∅
  have hd : ∀ hb : b ∈ A, D ∈ components G A ∧ b ∈ D := by
    intro hb
    simpa only [D, dif_pos hb] using (component_cover (G := G) A b hb).choose_spec
  apply le_trans (Finset.card_le_card (t := {C, D}) ?_)
    (show ({C, D} : Finset (Finset V)).card ≤ 2 by
      simpa using Finset.card_insert_le C ({D} : Finset (Finset V)))
  intro E hE
  obtain ⟨hE, y, hy, hxy⟩ := Finset.mem_filter.mp hE
  have he := (Finset.mem_filter.mp hE).2
  rcases h y (he.1 hy) hxy with hr | rfl
  · have haE := component_mem_of_reachable G A E he ⟨y, he.1 hy⟩ ⟨a, ha⟩ hy hr
    have heq := isComponent_eq_of_mem G he hc haE haC
    simp [heq]
  · have hh := hd (he.1 hy)
    have heq := isComponent_eq_of_mem G he (Finset.mem_filter.mp hh.1).2 hy hh.2
    simp [heq]

/-- A vertex with at most one surviving neighbor meets at most one component. -/
theorem neighbor_components_le_one (G : SimpleGraph V) (A : Finset V)
    (x b : V) (h : ∀ y ∈ A, G.Adj x y → y = b) :
    ((components G A).filter fun C => ∃ y ∈ C, G.Adj x y).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro C hC D hD
  obtain ⟨hC, y, hy, hxy⟩ := Finset.mem_filter.mp hC
  obtain ⟨hD, z, hz, hxz⟩ := Finset.mem_filter.mp hD
  have hc := (Finset.mem_filter.mp hC).2
  have hd := (Finset.mem_filter.mp hD).2
  have hyb := h y (hc.1 hy) hxy
  have hzb := h z (hd.1 hz) hxz
  exact isComponent_eq_of_mem G hc hd (hyb ▸ hy) (hzb ▸ hz)

/-- Express the ordered edge count as a sum of neighborhood counts. -/
theorem crossEdges_sum (G : SimpleGraph V) (A B : Finset V) :
    crossEdges G A B = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
  simp only [crossEdges, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.sum_product]

theorem crossEdges_symm (G : SimpleGraph V) (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  apply Finset.card_bij (fun e _ => (e.2, e.1))
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_product] at he ⊢
    exact ⟨⟨he.1.2, he.1.1⟩, he.2.symm⟩
  · intro a _ b _ he
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  · intro e he
    refine ⟨(e.2, e.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at he ⊢
    exact ⟨⟨he.1.2, he.1.1⟩, he.2.symm⟩

/-- The standard cut deletes both slots at S and all ports based at T. -/
def canonicalCut (G : SimpleGraph V) (S T : Finset V) : Finset (GadgetVertex G) :=
  (S ×ˢ Finset.univ).disjSum (Finset.univ.filter fun p : Port G => p.val.1 ∈ T)

@[simp] theorem slot_mem_canonicalCut (G : SimpleGraph V) (S T : Finset V)
    (v : V) (i : Fin 2) :
    Sum.inl (v, i) ∈ canonicalCut G S T ↔ v ∈ S := by
  simp [canonicalCut]

@[simp] theorem port_mem_canonicalCut (G : SimpleGraph V) (S T : Finset V)
    (p : Port G) : Sum.inr p ∈ canonicalCut G S T ↔ p.val.1 ∈ T := by
  simp [canonicalCut]

/-- Reversing a port follows its unique edge to another port. -/
def reversePort (G : SimpleGraph V) (p : Port G) : Port G :=
  ⟨(p.val.2, p.val.1), p.property.symm⟩

@[simp] theorem reversePort_reversePort (G : SimpleGraph V) (p : Port G) :
    reversePort G (reversePort G p) = p := by
  cases p; rfl

@[simp] theorem gadget_port_adj_port (G : SimpleGraph V) (p q : Port G) :
    (matchingGadget G).Adj (.inr p) (.inr q) ↔ q = reversePort G p := by
  constructor
  · intro h
    exact Subtype.ext (Prod.ext h.2.symm h.1.symm)
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- The two slots have identical open neighborhoods. This is the local
hypothesis used when restoring a deleted slot whose twin survives. -/
theorem gadget_slots_twins (G : SimpleGraph V) (v : V) (i j : Fin 2)
    (x : GadgetVertex G) :
    (matchingGadget G).Adj (.inl (v, i)) x ↔
      (matchingGadget G).Adj (.inl (v, j)) x := by
  cases x <;> rfl

/-- Count deleted ports by their oriented original edges. -/
theorem canonicalCut_card (G : SimpleGraph V) (S T : Finset V) :
    (canonicalCut G S T).card = 2 * S.card + crossEdges G T Finset.univ := by
  have hp : (Finset.univ.filter fun p : Port G => p.val.1 ∈ T).card =
      crossEdges G T Finset.univ := by
    apply Finset.card_bij (fun p _ => p.val)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩,
        p.property⟩
    · intro a _ b _ h
      exact Subtype.ext h
    · intro e he
      obtain ⟨he, ha⟩ := Finset.mem_filter.mp he
      exact ⟨⟨e, ha⟩, by simpa using (Finset.mem_product.mp he).1, rfl⟩
  simp [canonicalCut, Finset.card_disjSum, hp, Nat.mul_comm]

/-- Every surviving slot of T is an isolated vertex after the canonical cut. -/
theorem canonicalCut_T_slot_isolated (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) {t : V} (ht : t ∈ T) (i : Fin 2) :
    Sum.inl (t, i) ∉ canonicalCut G S T ∧
      ∀ x, x ∉ canonicalCut G S T →
        ¬ (matchingGadget G).Adj (.inl (t, i)) x := by
  refine ⟨?_, ?_⟩
  · simpa using fun hs => Finset.disjoint_left.mp hST hs ht
  · intro x hx ha
    cases x with
    | inl s => exact ha
    | inr p =>
      have he : t = p.val.1 := ha
      exact hx ((port_mem_canonicalCut G S T p).mpr (he ▸ ht))

/-- A port directed from S to T is another isolated surviving vertex. -/
theorem canonicalCut_ST_port_isolated (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (p : Port G) (hs : p.val.1 ∈ S) (ht : p.val.2 ∈ T) :
    Sum.inr p ∉ canonicalCut G S T ∧
      ∀ x, x ∉ canonicalCut G S T →
        ¬ (matchingGadget G).Adj (.inr p) x := by
  refine ⟨?_, ?_⟩
  · simpa using fun h => Finset.disjoint_left.mp hST hs h
  · intro x hx ha
    cases x with
    | inl s =>
      have he : s.1 = p.val.1 := ha
      exact hx ((slot_mem_canonicalCut G S T s.1 s.2).mpr (he.symm ▸ hs))
    | inr q =>
      have he := (gadget_port_adj_port G p q).mp ha
      subst q
      exact hx ((port_mem_canonicalCut G S T _).mpr ht)

/-- Two surviving ports at the same vertex remain connected through any
surviving slot. This is independent of how other ports were cut. -/
theorem gadget_ports_reachable (G : SimpleGraph V) (U : Set (GadgetVertex G))
    (p q : Port G) (i : Fin 2) (he : p.val.1 = q.val.1)
    (hp : Sum.inr p ∉ U) (hq : Sum.inr q ∉ U)
    (hi : Sum.inl (p.val.1, i) ∉ U) :
    ((matchingGadget G).induce Uᶜ).Reachable ⟨.inr p, hp⟩ ⟨.inr q, hq⟩ := by
  exact (show ((matchingGadget G).induce Uᶜ).Adj
    ⟨.inr p, hp⟩ ⟨.inl (p.val.1, i), hi⟩ from rfl).reachable.trans
    (show ((matchingGadget G).induce Uᶜ).Adj
      ⟨.inl (p.val.1, i), hi⟩ ⟨.inr q, hq⟩ from he).reachable

/-- Odd components minus the size of a deleted set, in the exact representation
used by Mathlib's Tutte theorem. -/
def gadgetDeficiency (G : SimpleGraph V) (U : Set (GadgetVertex G)) : ℤ :=
  (((⊤ : (matchingGadget G).Subgraph).deleteVerts U).coe.oddComponents.ncard : ℤ) -
    U.ncard

theorem gadget_violator_iff (G : SimpleGraph V) (U : Set (GadgetVertex G)) :
    (matchingGadget G).IsTutteViolator U ↔ 0 < gadgetDeficiency G U := by
  unfold SimpleGraph.IsTutteViolator gadgetDeficiency
  omega

/-- Nonnegative pair deficiencies force minimum degree at least two. -/
theorem degreeOutside_ge_two_of_delta (G : SimpleGraph V)
    (h : ∀ S T, Disjoint S T → 0 ≤ delta G S T) (v : V) :
    2 ≤ degreeOutside G ∅ v := by
  have hv := h ∅ {v} (by simp)
  simp only [delta, Finset.card_empty, Nat.cast_zero, mul_zero, Finset.card_singleton,
    Nat.cast_one, mul_one, Finset.sum_singleton] at hv
  have := Int.natCast_nonneg (oddCount G ∅ {v})
  omega

/-- In particular no isolated original vertex needs to be handled in the
sufficiency direction of the criterion. -/
theorem neighbor_of_delta (G : SimpleGraph V)
    (h : ∀ S T, Disjoint S T → 0 ≤ delta G S T) (v : V) :
    ∃ w, G.Adj v w := by
  have hn := degreeOutside_ge_two_of_delta G h v
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show
    0 < ((Finset.univ \ ∅).filter (G.Adj v)).card from lt_of_lt_of_le (by decide) hn)
  exact ⟨w, (Finset.mem_filter.mp hw).2⟩

/-- The lifted block of a residual component includes its slots and ports,
plus the pendant reverse ports based in S. -/
def residualBlock (G : SimpleGraph V) (S C : Finset V) : Finset (GadgetVertex G) :=
  (C ×ˢ Finset.univ).disjSum (Finset.univ.filter fun p : Port G =>
    p.val.1 ∈ C ∨ (p.val.1 ∈ S ∧ p.val.2 ∈ C))

@[simp] theorem slot_mem_residualBlock (G : SimpleGraph V) (S C : Finset V)
    (v : V) (i : Fin 2) :
    Sum.inl (v, i) ∈ residualBlock G S C ↔ v ∈ C := by
  simp [residualBlock]

@[simp] theorem port_mem_residualBlock (G : SimpleGraph V) (S C : Finset V)
    (p : Port G) : Sum.inr p ∈ residualBlock G S C ↔
      p.val.1 ∈ C ∨ (p.val.1 ∈ S ∧ p.val.2 ∈ C) := by
  simp [residualBlock]

/-- All vertices of a residual block survive the canonical cut. -/
theorem residualBlock_disjoint_cut (G : SimpleGraph V) (S T C : Finset V)
    (hST : Disjoint S T) (hC : C ⊆ Finset.univ \ (S ∪ T)) :
    Disjoint (residualBlock G S C) (canonicalCut G S T) := by
  have hc : ∀ x ∈ C, x ∉ S ∧ x ∉ T := by
    intro x hx
    simpa using hC hx
  apply Finset.disjoint_left.mpr
  intro x hx hu
  cases x with
  | inl v =>
    exact (hc v.1 ((slot_mem_residualBlock G S C _ _).mp hx)).1
      ((slot_mem_canonicalCut G S T _ _).mp hu)
  | inr p =>
    have ht := (port_mem_canonicalCut G S T p).mp hu
    rcases (port_mem_residualBlock G S C p).mp hx with hp | hp
    · exact (hc _ hp).2 ht
    · exact Finset.disjoint_left.mp hST hp.1 ht

/-- No surviving edge leaves the lifted block of a residual component. -/
theorem residualBlock_closed (G : SimpleGraph V) (S T C : Finset V)
    (hC : C ∈ residualComponents G S T) :
    ∀ x ∈ residualBlock G S C, ∀ y, y ∉ canonicalCut G S T →
      (matchingGadget G).Adj x y → y ∈ residualBlock G S C := by
  have hc := (Finset.mem_filter.mp hC).2
  intro x hx y hy ha
  cases x with
  | inl v =>
    have hv := (slot_mem_residualBlock G S C _ _).mp hx
    cases y with
    | inl w => exact ha.elim
    | inr p =>
      have he : v.1 = p.val.1 := ha
      exact (port_mem_residualBlock G S C p).mpr (Or.inl (he ▸ hv))
  | inr p =>
    have hp := (port_mem_residualBlock G S C p).mp hx
    cases y with
    | inl v =>
      have he : v.1 = p.val.1 := ha
      apply (slot_mem_residualBlock G S C _ _).mpr
      rcases hp with hp | hp
      · exact he.symm ▸ hp
      · exact (hy ((slot_mem_canonicalCut G S T _ _).mpr (he.symm ▸ hp.1))).elim
    | inr q =>
      have he := (gadget_port_adj_port G p q).mp ha
      subst q
      apply (port_mem_residualBlock G S C _).mpr
      change p.val.2 ∈ C ∨ (p.val.2 ∈ S ∧ p.val.1 ∈ C)
      rcases hp with hp | hp
      · by_cases hs : p.val.2 ∈ S
        · exact Or.inr ⟨hs, hp⟩
        · have ht : p.val.2 ∉ T := by simpa [reversePort] using hy
          exact Or.inl (hc.2.2 p.val.1 hp p.val.2 (by simp [hs, ht]) p.property)
      · exact Or.inl hp.2

/-- A general port rectangle has exactly the ordered-edge count. -/
theorem ports_rectangle_card (G : SimpleGraph V) (A B : Finset V) :
    (Finset.univ.filter fun p : Port G => p.val.1 ∈ A ∧ p.val.2 ∈ B).card =
      crossEdges G A B := by
  apply Finset.card_bij (fun p _ => p.val)
  · intro p hp
    have hp := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hp, p.property⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨he, ha⟩ := Finset.mem_filter.mp he
    exact ⟨⟨e, ha⟩, by simpa using Finset.mem_product.mp he, rfl⟩

/-- Size of a residual block, before the parity simplification. -/
theorem residualBlock_card (G : SimpleGraph V) (S C : Finset V)
    (hSC : Disjoint S C) :
    (residualBlock G S C).card =
      2 * C.card + crossEdges G C Finset.univ + crossEdges G S C := by
  have hd : Disjoint (Finset.univ.filter fun p : Port G => p.val.1 ∈ C)
      (Finset.univ.filter fun p : Port G => p.val.1 ∈ S ∧ p.val.2 ∈ C) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Finset.disjoint_left.mp hSC (Finset.mem_filter.mp hq).2.1
      (Finset.mem_filter.mp hp).2
  have hp : (Finset.univ.filter fun p : Port G => p.val.1 ∈ C).card =
      crossEdges G C Finset.univ := by
    simpa using ports_rectangle_card G C Finset.univ
  simp only [residualBlock, Finset.card_disjSum, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, Finset.filter_or, Finset.card_union_of_disjoint hd,
    hp, ports_rectangle_card]
  omega

/-- The lift of a nonempty connected original set is connected, provided its
vertices have neighbors. The neighbors may lie outside the original set: their
ports still join the two slots. -/
theorem residualBlock_connected (G : SimpleGraph V) (S C : Finset V)
    (hn : ∀ v ∈ C, ∃ w, G.Adj v w) (hC : ConnectedOn G C) :
    ConnectedOn (matchingGadget G) (residualBlock G S C) := by
  let B := residualBlock G S C
  let H := (matchingGadget G).induce (B : Set (GadgetVertex G))
  let slot (v : (C : Set V)) (i : Fin 2) : (B : Set (GadgetVertex G)) :=
    ⟨.inl (v.val, i), by simp [B, v.property]⟩
  have same (v : (C : Set V)) (i j : Fin 2) : H.Reachable (slot v i) (slot v j) := by
    obtain ⟨w, hw⟩ := hn v v.property
    let p : (B : Set (GadgetVertex G)) :=
      ⟨.inr ⟨(v.val, w), hw⟩, by simp [B, v.property]⟩
    exact (show H.Adj (slot v i) p from rfl).reachable.trans
      (show H.Adj p (slot v j) from rfl).reachable
  have edge (v w : (C : Set V)) (h : G.Adj v.val w.val) :
      H.Reachable (slot v 0) (slot w 0) := by
    let p : (B : Set (GadgetVertex G)) :=
      ⟨.inr ⟨(v.val, w.val), h⟩, by simp [B, v.property]⟩
    let q : (B : Set (GadgetVertex G)) :=
      ⟨.inr ⟨(w.val, v.val), h.symm⟩, by simp [B, w.property]⟩
    exact (show H.Adj (slot v 0) p from rfl).reachable.trans
      ((show H.Adj p q from ⟨rfl, rfl⟩).reachable.trans
        (show H.Adj q (slot w 0) from rfl).reachable)
  have lift (v w : (C : Set V)) : H.Reachable (slot v 0) (slot w 0) := by
    obtain ⟨p⟩ := hC.preconnected v w
    induction p with
    | nil => exact .refl _
    | @cons a b c hab p ih => exact (edge a b hab).trans ih
  have attach (x : (B : Set (GadgetVertex G))) :
      ∃ v : (C : Set V), H.Reachable x (slot v 0) := by
    obtain ⟨x, hx⟩ := x
    cases x with
    | inl vi =>
      have hv : vi.1 ∈ C := (slot_mem_residualBlock G S C _ _).mp hx
      exact ⟨⟨vi.1, hv⟩, same ⟨vi.1, hv⟩ vi.2 0⟩
    | inr p =>
      rcases (port_mem_residualBlock G S C p).mp hx with hp | hp
      · exact ⟨⟨p.val.1, hp⟩,
          (show H.Adj ⟨.inr p, hx⟩ (slot ⟨p.val.1, hp⟩ 0) from rfl).reachable⟩
      · let q : (B : Set (GadgetVertex G)) :=
          ⟨.inr (reversePort G p), by simp [B, reversePort, hp.2]⟩
        exact ⟨⟨p.val.2, hp.2⟩,
          (show H.Adj ⟨.inr p, hx⟩ q from ⟨rfl, rfl⟩).reachable.trans
            (show H.Adj q (slot ⟨p.val.2, hp.2⟩ 0) from rfl).reachable⟩
  change H.Connected
  rw [SimpleGraph.connected_iff]
  constructor
  · intro x y
    obtain ⟨v, hv⟩ := attach x
    obtain ⟨w, hw⟩ := attach y
    exact hv.trans ((lift v w).trans hw.symm)
  · obtain ⟨v⟩ := hC.nonempty
    exact ⟨slot v 0⟩

/-- Residual components really lift to components of the surviving gadget. -/
theorem residualBlock_isComponent (G : SimpleGraph V) (S T C : Finset V)
    (hn : ∀ v, ∃ w, G.Adj v w) (hST : Disjoint S T)
    (hC : C ∈ residualComponents G S T) :
    IsComponent (matchingGadget G) (Finset.univ \ canonicalCut G S T)
      (residualBlock G S C) := by
  have hc := (Finset.mem_filter.mp hC).2
  refine ⟨?_, residualBlock_connected G S C (fun v _ => hn v) hc.2.1, ?_⟩
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      Finset.disjoint_left.mp (residualBlock_disjoint_cut G S T C hST hc.1) hx⟩
  · intro x hx y hy ha
    exact residualBlock_closed G S T C hC x hx y (Finset.mem_sdiff.mp hy).2 ha

/-- At a vertex with both slots deleted, a surviving neighbor of a port
can only be its reverse port. Restoring this port therefore meets at most one
surviving component. -/
theorem cut_port_neighbor_unique (G : SimpleGraph V) (U : Set (GadgetVertex G))
    (p : Port G) (hs : ∀ i : Fin 2, Sum.inl (p.val.1, i) ∈ U)
    (x : GadgetVertex G) (hx : x ∉ U)
    (ha : (matchingGadget G).Adj (.inr p) x) : x = .inr (reversePort G p) := by
  cases x with
  | inl v =>
    have he : v.1 = p.val.1 := ha
    have hv : v = (p.val.1, v.2) := Prod.ext he rfl
    rw [hv] at hx
    exact (hx (hs v.2)).elim
  | inr q => exact congrArg Sum.inr ((gadget_port_adj_port G p q).mp ha)

/-- When a slot's twin survives, all of the slot's surviving neighbors are in
one surviving component. This supplies the other local restoration hypothesis. -/
theorem cut_slot_neighbors_reachable (G : SimpleGraph V) (U : Set (GadgetVertex G))
    (v : V) (i j : Fin 2) (hj : Sum.inl (v, j) ∉ U)
    (x y : GadgetVertex G) (hx : x ∉ U) (hy : y ∉ U)
    (hax : (matchingGadget G).Adj (.inl (v, i)) x)
    (hay : (matchingGadget G).Adj (.inl (v, i)) y) :
    ((matchingGadget G).induce Uᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hxj := (gadget_slots_twins G v i j x).mp hax
  have hyj := (gadget_slots_twins G v i j y).mp hay
  exact (show ((matchingGadget G).induce Uᶜ).Adj ⟨x, hx⟩ ⟨.inl (v, j), hj⟩
    from hxj.symm).reachable.trans
    (show ((matchingGadget G).induce Uᶜ).Adj ⟨.inl (v, j), hj⟩ ⟨y, hy⟩
      from hyj).reachable

/-- If a port at the same base already survives, restoring another port meets
at most two components: the one containing that port, and the reverse-port
component. This is the last local hypothesis needed for normalization. -/
theorem cut_port_neighbors_two_components (G : SimpleGraph V)
    (U : Set (GadgetVertex G)) (p r : Port G) (hr : Sum.inr r ∉ U)
    (hb : p.val.1 = r.val.1) (x : GadgetVertex G) (hx : x ∉ U)
    (ha : (matchingGadget G).Adj (.inr p) x) :
    ((matchingGadget G).induce Uᶜ).Reachable ⟨x, hx⟩ ⟨.inr r, hr⟩ ∨
      x = .inr (reversePort G p) := by
  cases x with
  | inl v =>
    have he : v.1 = p.val.1 := ha
    exact Or.inl (show ((matchingGadget G).induce Uᶜ).Adj
      ⟨.inl v, hx⟩ ⟨.inr r, hr⟩ from he.trans hb).reachable
  | inr q => exact Or.inr (congrArg Sum.inr ((gadget_port_adj_port G p q).mp ha))

/-- The generic restoration inequality in the gadget's signed deficiency. -/
theorem gadgetDeficiency_erase (G : SimpleGraph V) (U : Finset (GadgetVertex G))
    (x : GadgetVertex G) (hx : x ∈ U)
    (hn : ((components (matchingGadget G) (Finset.univ \ U)).filter
      fun C => ∃ y ∈ C, (matchingGadget G).Adj x y).card ≤ 2) :
    gadgetDeficiency G U ≤ gadgetDeficiency G (U.erase x) := by
  have h := odd_components_insert_le (matchingGadget G) (Finset.univ \ U) x
    (by simp [hx]) hn
  have he : Finset.univ \ U.erase x = insert x (Finset.univ \ U) := by
    ext y
    by_cases hy : y = x <;> simp [hy]
  unfold gadgetDeficiency
  rw [oddComponents_deleteVerts, oddComponents_deleteVerts, he]
  simp only [Set.ncard_coe_finset]
  have hc := Finset.card_erase_add_one hx
  omega

/-- Restore a deleted slot whenever its twin survives. -/
theorem gadget_restore_slot (G : SimpleGraph V) (U : Finset (GadgetVertex G))
    (v : V) (i j : Fin 2) (hi : Sum.inl (v, i) ∈ U) (hj : Sum.inl (v, j) ∉ U) :
    gadgetDeficiency G U ≤ gadgetDeficiency G (U.erase (.inl (v, i))) := by
  apply gadgetDeficiency_erase G U _ hi
  apply neighbor_components_le_two (matchingGadget G) (Finset.univ \ U)
    (.inl (v, i)) (.inl (v, j)) (.inl (v, j)) (by simp [hj])
  intro y hy ha
  left
  exact (show ((matchingGadget G).induce (↑(Finset.univ \ U) : Set (GadgetVertex G))).Adj
    ⟨y, hy⟩ ⟨.inl (v, j), by simp [hj]⟩ from
      ((gadget_slots_twins G v i j y).mp ha).symm).reachable

/-- Restore a port whose two slots are deleted. -/
theorem gadget_restore_S_port (G : SimpleGraph V) (U : Finset (GadgetVertex G))
    (p : Port G) (hp : Sum.inr p ∈ U) (hs : ∀ i, Sum.inl (p.val.1, i) ∈ U) :
    gadgetDeficiency G U ≤ gadgetDeficiency G (U.erase (.inr p)) := by
  apply gadgetDeficiency_erase G U _ hp
  apply le_trans (neighbor_components_le_one (matchingGadget G) (Finset.univ \ U)
    (.inr p) (.inr (reversePort G p)) ?_) (by decide)
  intro y hy ha
  exact cut_port_neighbor_unique G U p hs y (Finset.mem_sdiff.mp hy).2 ha

/-- Restore a deleted port when another port at the same base survives. -/
theorem gadget_restore_port (G : SimpleGraph V) (U : Finset (GadgetVertex G))
    (p r : Port G) (hp : Sum.inr p ∈ U) (hr : Sum.inr r ∉ U)
    (hb : p.val.1 = r.val.1) :
    gadgetDeficiency G U ≤ gadgetDeficiency G (U.erase (.inr p)) := by
  apply gadgetDeficiency_erase G U _ hp
  apply neighbor_components_le_two (matchingGadget G) (Finset.univ \ U)
    (.inr p) (.inr r) (.inr (reversePort G p)) (by simp [hr])
  intro y hy ha
  cases y with
  | inl v =>
    have he : v.1 = p.val.1 := ha
    exact Or.inl (show ((matchingGadget G).induce
      (↑(Finset.univ \ U) : Set (GadgetVertex G))).Adj
      ⟨.inl v, hy⟩ ⟨.inr r, by simp [hr]⟩ from he.trans hb).reachable
  | inr q => exact Or.inr (congrArg Sum.inr ((gadget_port_adj_port G p q).mp ha))

/-- Every surviving vertex belongs to one of the four canonical types. The
third type belongs to an even pair of reverse S--S ports. -/
theorem canonicalCut_survivor_cases (G : SimpleGraph V) (S T : Finset V)
    (x : GadgetVertex G) (hx : x ∉ canonicalCut G S T) :
    (∃ t ∈ T, ∃ i : Fin 2, x = .inl (t, i)) ∨
    (∃ p : Port G, p.val.1 ∈ S ∧ p.val.2 ∈ T ∧ x = .inr p) ∨
    (∃ p : Port G, p.val.1 ∈ S ∧ p.val.2 ∈ S ∧ x = .inr p) ∨
    (∃ C ∈ residualComponents G S T, x ∈ residualBlock G S C) := by
  cases x with
  | inl v =>
    by_cases ht : v.1 ∈ T
    · exact Or.inl ⟨v.1, ht, v.2, rfl⟩
    · have hs : v.1 ∉ S := by simpa [canonicalCut] using hx
      obtain ⟨C, hC, hv⟩ := component_cover (G := G) (Finset.univ \ (S ∪ T))
        v.1 (by simp [hs, ht])
      exact Or.inr (Or.inr (Or.inr ⟨C, hC, by simpa [residualBlock] using hv⟩))
  | inr p =>
    have ht : p.val.1 ∉ T := by simpa using hx
    by_cases hs : p.val.1 ∈ S
    · by_cases ht' : p.val.2 ∈ T
      · exact Or.inr (Or.inl ⟨p, hs, ht', rfl⟩)
      · by_cases hs' : p.val.2 ∈ S
        · exact Or.inr (Or.inr (Or.inl ⟨p, hs, hs', rfl⟩))
        · obtain ⟨C, hC, hv⟩ := component_cover (G := G) (Finset.univ \ (S ∪ T))
            p.val.2 (by simp [hs', ht'])
          exact Or.inr (Or.inr (Or.inr ⟨C, hC,
            (port_mem_residualBlock G S C p).mpr (Or.inr ⟨hs, hv⟩)⟩))
    · obtain ⟨C, hC, hv⟩ := component_cover (G := G) (Finset.univ \ (S ∪ T))
        p.val.1 (by simp [hs, ht])
      exact Or.inr (Or.inr (Or.inr ⟨C, hC,
        (port_mem_residualBlock G S C p).mpr (Or.inl hv)⟩))

/-- The two ports on an S--S edge survive as an even component. -/
theorem canonicalCut_SS_pair (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (p : Port G) (hp : p.val.1 ∈ S) (hq : p.val.2 ∈ S) :
    IsComponent (matchingGadget G) (Finset.univ \ canonicalCut G S T)
      {Sum.inr p, Sum.inr (reversePort G p)} ∧
      ({Sum.inr p, Sum.inr (reversePort G p)} : Finset (GadgetVertex G)).card = 2 := by
  have hne : (Sum.inr p : GadgetVertex G) ≠ .inr (reversePort G p) := by
    intro he
    exact p.property.ne (congrArg (fun q : Port G => q.val.1) (Sum.inr.inj he))
  have notT (v : V) (hv : v ∈ S) : v ∉ T := Finset.disjoint_left.mp hST hv
  have survive : ∀ x ∈ ({Sum.inr p, Sum.inr (reversePort G p)} : Finset (GadgetVertex G)),
      x ∉ canonicalCut G S T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simpa using notT _ hp
    · simpa [reversePort] using notT _ hq
  refine ⟨⟨?_, ?_, ?_⟩, by simp [hne]⟩
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, survive x hx⟩
  · unfold ConnectedOn
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨.inr p, by simp⟩, ?_⟩
    rintro ⟨x, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_coe] at hx
    rcases hx with rfl | rfl
    · exact .refl _
    · exact (show ((matchingGadget G).induce
        (↑({Sum.inr p, Sum.inr (reversePort G p)} : Finset (GadgetVertex G)))).Adj
          ⟨.inr p, by simp⟩ ⟨.inr (reversePort G p), by simp⟩ from ⟨rfl, rfl⟩).reachable
  · intro x hx y hy ha
    have hy' : y ∉ (canonicalCut G S T : Set (GadgetVertex G)) :=
      (Finset.mem_sdiff.mp hy).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · have he := cut_port_neighbor_unique G (canonicalCut G S T) p
        (fun i => (slot_mem_canonicalCut G S T _ i).mpr hp) y hy' ha
      simp [he]
    · have he := cut_port_neighbor_unique G (canonicalCut G S T) (reversePort G p)
        (fun i => (slot_mem_canonicalCut G S T _ i).mpr hq) y hy' ha
      simp [he]

/-- Choose a smallest cut among those with at least the initial deficiency.
The three restoration inequalities force paired slots, no deleted ports at S,
and all-or-none deleted ports at every other base. This is precisely a canonical
cut. Minimality packages the local exchanges without a multi-phase induction. -/
theorem gadget_cut_normalization (G : SimpleGraph V)
    (hn : ∀ v, ∃ w, G.Adj v w) (U : Set (GadgetVertex G)) :
    ∃ S T : Finset V, Disjoint S T ∧
      gadgetDeficiency G U ≤ gadgetDeficiency G (canonicalCut G S T) := by
  let F : Finset (Finset (GadgetVertex G)) := Finset.univ.filter fun W =>
    gadgetDeficiency G U ≤ gadgetDeficiency G W
  have hF : F.Nonempty := ⟨U.toFinset, by simp [F]⟩
  obtain ⟨W, hW, hmin⟩ := Finset.exists_min_image F Finset.card hF
  have hw : gadgetDeficiency G U ≤ gadgetDeficiency G W := (Finset.mem_filter.mp hW).2
  have minimal (x : GadgetVertex G) (hx : x ∈ W)
      (he : gadgetDeficiency G W ≤ gadgetDeficiency G (W.erase x)) : False := by
    have hm := hmin (W.erase x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.trans he⟩)
    have hc := Finset.card_erase_add_one hx
    omega
  let S := Finset.univ.filter fun v => ∀ i : Fin 2, Sum.inl (v, i) ∈ W
  let T := Finset.univ.filter fun v => v ∉ S ∧ ∀ p : Port G,
    p.val.1 = v → Sum.inr p ∈ W
  have slots (v : V) (i : Fin 2) : Sum.inl (v, i) ∈ W ↔ v ∈ S := by
    constructor
    · intro hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      by_contra hj
      exact minimal _ hi (gadget_restore_slot G W v i j hi hj)
    · intro hv
      exact (Finset.mem_filter.mp hv).2 i
  have ports (p : Port G) : Sum.inr p ∈ W ↔ p.val.1 ∈ T := by
    constructor
    · intro hp
      have hs : p.val.1 ∉ S := by
        intro hs
        exact minimal _ hp (gadget_restore_S_port G W p hp (fun i => (slots _ i).mpr hs))
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hs, ?_⟩
      intro r hr
      by_contra hn
      exact minimal _ hp (gadget_restore_port G W p r hp hn hr.symm)
    · intro hp
      exact (Finset.mem_filter.mp hp).2.2 p rfl
  have he : W = canonicalCut G S T := by
    ext x
    cases x with
    | inl v =>
      rcases v with ⟨v, i⟩
      simpa only [slot_mem_canonicalCut] using slots v i
    | inr p => simpa only [port_mem_canonicalCut] using ports p
  refine ⟨S, T, ?_, he ▸ hw⟩
  apply Finset.disjoint_left.mpr
  intro v hv ht
  exact (Finset.mem_filter.mp ht).2.1 hv

/-- Sum component incidences once for each vertex of the residual graph. -/
theorem crossEdges_components (G : SimpleGraph V) (S T : Finset V) :
    (∑ C ∈ components G S, crossEdges G C T) = crossEdges G S T := by
  simp_rw [crossEdges_sum]
  have h := Finset.sum_biUnion (f := fun a => (T.filter (G.Adj a)).card)
    (components_partition G S).2
  simpa only [id_eq, (components_partition G S).1] using h.symm

/-- Internal ordered edges occur in opposite pairs. -/
theorem crossEdges_self_even (G : SimpleGraph V) (A : Finset V) :
    Even (crossEdges G A A) := by
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let E := (A ×ˢ A).filter fun e => G.Adj e.1 e.2
  have he : (E.filter fun e => e.1 < e.2).card = (E.filter fun e => ¬ e.1 < e.2).card := by
    apply Finset.card_bij (fun e _ => (e.2, e.1))
    · intro e he
      simp only [E, Finset.mem_filter, Finset.mem_product] at he ⊢
      exact ⟨⟨⟨he.1.1.2, he.1.1.1⟩, he.1.2.symm⟩, not_lt_of_ge he.2.le⟩
    · intro a _ b _ he
      exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
    · intro e he
      simp only [E, Finset.mem_filter, Finset.mem_product] at he
      refine ⟨(e.2, e.1), ?_, rfl⟩
      simp only [E, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨he.1.1.2, he.1.1.1⟩, he.1.2.symm⟩,
        lt_of_le_of_ne (le_of_not_gt he.2) he.1.2.ne.symm⟩
  refine ⟨(E.filter fun e => e.1 < e.2).card, ?_⟩
  have hh := Finset.card_filter_add_card_filter_not (s := E) (fun e => e.1 < e.2)
  change E.card = _
  omega

/-- Split the degree sum into internal edges and residual incidences. -/
theorem degreeOutside_sum (G : SimpleGraph V) (S T : Finset V) (h : Disjoint S T) :
    (∑ t ∈ T, degreeOutside G S t) = crossEdges G T T +
      ∑ C ∈ residualComponents G S T, crossEdges G C T := by
  have he : Finset.univ \ S = T ∪ (Finset.univ \ (S ∪ T)) := by
    ext x
    have hh : x ∈ S → x ∉ T := fun hx => Finset.disjoint_left.mp h hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  have hd : Disjoint T (Finset.univ \ (S ∪ T)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hh
    exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_union_right S hx)
  rw [residualComponents, crossEdges_components, crossEdges_symm G (Finset.univ \ (S ∪ T)) T]
  simp only [crossEdges_sum, degreeOutside, he, Finset.filter_union]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  exact Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

variable (G : SimpleGraph V)

/-- Lemma cover-parity; the degree sum counts internal T edges twice. -/
theorem delta_even (G : SimpleGraph V) (S T : Finset V) (h : Disjoint S T) :
    Even (delta G S T) := by
  have hp : Even (∑ t ∈ T, degreeOutside G S t) ↔ Even (oddCount G S T) := by
    rw [degreeOutside_sum G S T h, Nat.even_add]
    simp only [crossEdges_self_even, true_iff]
    exact Finset.even_sum_iff_even_card_odd _
  have hpZ : Even (∑ t ∈ T, (degreeOutside G S t : ℤ)) ↔ Even (oddCount G S T : ℤ) := by
    exact_mod_cast hp
  have hsub : Even ((∑ t ∈ T, (degreeOutside G S t : ℤ)) - oddCount G S T) :=
    Int.even_sub.mpr hpZ
  have hbase : Even (2 * (S.card : ℤ) - 2 * T.card) :=
    (even_two_mul _).sub (even_two_mul _)
  unfold delta
  rw [show 2 * (S.card : ℤ) - 2 * T.card + (∑ t ∈ T, (degreeOutside G S t : ℤ)) - oddCount G S T =
    (2 * (S.card : ℤ) - 2 * T.card) + ((∑ t ∈ T, (degreeOutside G S t : ℤ)) - oddCount G S T) by ring]
  exact hbase.add hsub


/-- Additivity in a disjoint union of target vertices. -/
theorem crossEdges_union (G : SimpleGraph V) (A B D : Finset V)
    (hBD : Disjoint B D) :
    crossEdges G A (B ∪ D) = crossEdges G A B + crossEdges G A D := by
  simp only [crossEdges_sum, Finset.filter_union, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.card_union_of_disjoint
    (hBD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

/-- A residual component has neighbors only in itself, S, and T. -/
theorem residual_crossEdges_split (G : SimpleGraph V) (S T C : Finset V)
    (hST : Disjoint S T) (hC : C ∈ residualComponents G S T) :
    crossEdges G C Finset.univ =
      crossEdges G C S + crossEdges G C T + crossEdges G C C := by
  have hc := (Finset.mem_filter.mp hC).2
  have hd : Disjoint (S ∪ T) C := by
    apply Finset.disjoint_left.mpr
    intro x hx hxC
    exact (Finset.mem_sdiff.mp (hc.1 hxC)).2 hx
  have he : crossEdges G C Finset.univ = crossEdges G C ((S ∪ T) ∪ C) := by
    unfold crossEdges
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨ha, he⟩
      refine ⟨⟨ha, ?_⟩, he⟩
      by_cases hb : e.2 ∈ S ∪ T
      · exact Finset.mem_union_left _ hb
      · exact Finset.mem_union_right _
          (hc.2.2 e.1 ha e.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩) he)
    · rintro ⟨⟨ha, _⟩, he⟩
      exact ⟨ha, he⟩
  rw [he, crossEdges_union G C (S ∪ T) C hd, crossEdges_union G C S T hST]

/-- The lifted component is odd exactly when its T-boundary is odd. -/
theorem residualBlock_odd_iff (G : SimpleGraph V) (S T C : Finset V)
    (hST : Disjoint S T) (hC : C ∈ residualComponents G S T) :
    Odd (residualBlock G S C).card ↔ Odd (crossEdges G C T) := by
  have hc := (Finset.mem_filter.mp hC).2
  have hd : Disjoint S C := by
    apply Finset.disjoint_left.mpr
    intro x hx hxC
    exact (Finset.mem_sdiff.mp (hc.1 hxC)).2 (Finset.mem_union_left _ hx)
  rw [residualBlock_card G S C hd, residual_crossEdges_split G S T C hST hC,
    crossEdges_symm G S C]
  have he := crossEdges_self_even G C
  have hid : 2 * C.card +
      (crossEdges G C S + crossEdges G C T + crossEdges G C C) + crossEdges G C S =
      (2 * C.card + 2 * crossEdges G C S + crossEdges G C C) + crossEdges G C T := by
    omega
  rw [hid, Nat.odd_add']
  have hh : Even (2 * C.card + 2 * crossEdges G C S + crossEdges G C C) :=
    ((even_two_mul _).add (even_two_mul _)).add he
  simp [hh]

/-- Split the deleted T-ports into those aimed at S and those counted by
`degreeOutside`. No disjointness hypothesis is needed for this identity. -/
theorem crossEdges_univ_split (G : SimpleGraph V) (S T : Finset V) :
    crossEdges G T Finset.univ = crossEdges G S T + ∑ t ∈ T, degreeOutside G S t := by
  rw [crossEdges_symm G S T, crossEdges_sum, crossEdges_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have he : (Finset.univ.filter (G.Adj t)) =
      S.filter (G.Adj t) ∪ (Finset.univ \ S).filter (G.Adj t) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff]
    tauto
  rw [he, Finset.card_union_of_disjoint]
  · rfl
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2
      (Finset.mem_filter.mp hx).1

/-- A residual block determines its original vertex set by its slots. -/
theorem residualBlock_injective (G : SimpleGraph V) (S : Finset V) :
    Function.Injective (residualBlock G S) := by
  intro C D he
  ext v
  have hh := congrArg (fun B => Sum.inl (v, (0 : Fin 2)) ∈ B) he
  simpa only [slot_mem_residualBlock] using (Iff.of_eq hh)

/-- Every nonempty residual block has two distinct slots, hence is not a singleton. -/
theorem residualBlock_ne_singleton (G : SimpleGraph V) (S C : Finset V)
    (hC : C.Nonempty) (x : GadgetVertex G) : residualBlock G S C ≠ {x} := by
  intro he
  obtain ⟨v, hv⟩ := hC
  have ha : Sum.inl (v, (0 : Fin 2)) ∈ residualBlock G S C := by simp [hv]
  have hb : Sum.inl (v, (1 : Fin 2)) ∈ residualBlock G S C := by simp [hv]
  rw [he, Finset.mem_singleton] at ha hb
  have hh := ha.trans hb.symm
  have : (0 : Fin 2) = 1 := congrArg Prod.snd (Sum.inl.inj hh)
  exact (by decide : (0 : Fin 2) ≠ 1) this

/-- The odd components of the canonical complement, as finite vertex sets. -/
theorem canonicalCut_odd_component_iff (G : SimpleGraph V)
    (hn : ∀ v, ∃ w, G.Adj v w) (S T : Finset V) (hST : Disjoint S T)
    (D : Finset (GadgetVertex G)) :
    (IsComponent (matchingGadget G) (Finset.univ \ canonicalCut G S T) D ∧ Odd D.card) ↔
      (∃ t ∈ T, ∃ i : Fin 2, D = {.inl (t, i)}) ∨
      (∃ p : Port G, p.val.1 ∈ S ∧ p.val.2 ∈ T ∧ D = {.inr p}) ∨
      (∃ C ∈ residualComponents G S T, Odd (crossEdges G C T) ∧
        D = residualBlock G S C) := by
  have slot (t : V) (ht : t ∈ T) (i : Fin 2) :
      IsComponent (matchingGadget G) (Finset.univ \ canonicalCut G S T)
        {.inl (t, i)} := by
    have hi := canonicalCut_T_slot_isolated G S T hST ht i
    exact isolated_isComponent _ _ _ (by simpa using hi.1)
      (fun y hy => hi.2 y (Finset.mem_sdiff.mp hy).2)
  have port (p : Port G) (hs : p.val.1 ∈ S) (ht : p.val.2 ∈ T) :
      IsComponent (matchingGadget G) (Finset.univ \ canonicalCut G S T)
        {.inr p} := by
    have hi := canonicalCut_ST_port_isolated G S T hST p hs ht
    exact isolated_isComponent _ _ _ (by simpa using hi.1)
      (fun y hy => hi.2 y (Finset.mem_sdiff.mp hy).2)
  constructor
  · rintro ⟨hD, ho⟩
    obtain ⟨x⟩ := hD.2.1.nonempty
    have hx := (Finset.mem_sdiff.mp (hD.1 x.property)).2
    rcases canonicalCut_survivor_cases G S T x.val hx with h | h | h | h
    · obtain ⟨t, ht, i, he⟩ := h
      exact Or.inl ⟨t, ht, i, isComponent_eq_of_mem _ hD (slot t ht i)
        x.property (by simp [he])⟩
    · obtain ⟨p, hs, ht, he⟩ := h
      exact Or.inr (Or.inl ⟨p, hs, ht, isComponent_eq_of_mem _ hD (port p hs ht)
        x.property (by simp [he])⟩)
    · obtain ⟨p, hs, ht, he⟩ := h
      obtain ⟨hc, hcard⟩ := canonicalCut_SS_pair G S T hST p hs ht
      have hd := isComponent_eq_of_mem _ hD hc x.property (by simp [he])
      rw [hd, hcard] at ho
      norm_num at ho
    · obtain ⟨C, hC, hxC⟩ := h
      have hd := isComponent_eq_of_mem _ hD
        (residualBlock_isComponent G S T C hn hST hC) x.property hxC
      exact Or.inr (Or.inr ⟨C, hC,
        (residualBlock_odd_iff G S T C hST hC).mp (hd ▸ ho), hd⟩)
  · rintro (⟨t, ht, i, rfl⟩ | ⟨p, hs, ht, rfl⟩ | ⟨C, hC, ho, rfl⟩)
    · exact ⟨slot t ht i, by simp⟩
    · exact ⟨port p hs ht, by simp⟩
    · exact ⟨residualBlock_isComponent G S T C hn hST hC,
        (residualBlock_odd_iff G S T C hST hC).mpr ho⟩

/-- Exact canonical-cut count when the original graph has no isolated vertices.
The odd components are: two isolated slots for each t in T; one isolated port
for each S--T edge; and one block for each residual component with odd T-boundary.
Ports of S--S edges form even pairs. The no-isolated-vertex hypothesis ensures
that the two slots of each residual vertex belong to the same block. -/
theorem canonicalCut_oddComponents (G : SimpleGraph V)
    (hn : ∀ v, ∃ w, G.Adj v w) (S T : Finset V) (hST : Disjoint S T) :
    ((⊤ : (matchingGadget G).Subgraph).deleteVerts
      (canonicalCut G S T : Set (GadgetVertex G))).coe.oddComponents.ncard =
      2 * T.card + crossEdges G S T + oddCount G S T := by
  let A : Finset (V × Fin 2) := T ×ˢ Finset.univ
  let B : Finset (Port G) := Finset.univ.filter fun p => p.val.1 ∈ S ∧ p.val.2 ∈ T
  let R := (residualComponents G S T).filter fun C => Odd (crossEdges G C T)
  let f : ((V × Fin 2) ⊕ Port G) ⊕ Finset V → Finset (GadgetVertex G) :=
    fun z => match z with
    | .inl (.inl v) => {.inl v}
    | .inl (.inr p) => {.inr p}
    | .inr C => residualBlock G S C
  have nonemptyR : ∀ C ∈ R, C.Nonempty := by
    intro C hC
    have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2
    obtain ⟨v⟩ := hc.2.1.nonempty
    exact ⟨v.val, v.property⟩
  have hinj : ∀ a ∈ (A.disjSum B).disjSum R, ∀ b ∈ (A.disjSum B).disjSum R,
      f a = f b → a = b := by
    intro a ha b hb he
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have hh : a = b := by
          cases a <;> cases b <;> simpa [f] using he
        exact congrArg Sum.inl hh
      | inr D =>
        have hd : D ∈ R := by simpa using hb
        cases a with
        | inl v => exact (residualBlock_ne_singleton G S D (nonemptyR D hd) _ he.symm).elim
        | inr p => exact (residualBlock_ne_singleton G S D (nonemptyR D hd) _ he.symm).elim
    | inr C =>
      cases b with
      | inl b =>
        have hc : C ∈ R := by simpa using ha
        cases b with
        | inl v => exact (residualBlock_ne_singleton G S C (nonemptyR C hc) _ he).elim
        | inr p => exact (residualBlock_ne_singleton G S C (nonemptyR C hc) _ he).elim
      | inr D => exact congrArg Sum.inr (residualBlock_injective G S he)
  have himage : ((components (matchingGadget G) (Finset.univ \ canonicalCut G S T)).filter
      fun D => Odd D.card) = ((A.disjSum B).disjSum R).image f := by
    ext D
    simp only [Finset.mem_filter, components, Finset.mem_univ, true_and]
    rw [canonicalCut_odd_component_iff G hn S T hST D]
    constructor
    · rintro (⟨t, ht, i, rfl⟩ | ⟨p, hs, ht, rfl⟩ | ⟨C, hC, ho, rfl⟩)
      · exact Finset.mem_image.mpr ⟨.inl (.inl (t, i)), by simp [A, ht], rfl⟩
      · exact Finset.mem_image.mpr ⟨.inl (.inr p), by simp [B, hs, ht], rfl⟩
      · exact Finset.mem_image.mpr ⟨.inr C, by simpa [R] using And.intro hC ho, rfl⟩
    · intro hz
      obtain ⟨z, hzmem, rfl⟩ := Finset.mem_image.mp hz
      cases z with
      | inl z =>
        cases z with
        | inl v =>
          have hv : v.1 ∈ T := by simpa [A] using hzmem
          exact Or.inl ⟨v.1, hv, v.2, rfl⟩
        | inr p =>
          have hp : p.val.1 ∈ S ∧ p.val.2 ∈ T := by simpa [B] using hzmem
          exact Or.inr (Or.inl ⟨p, hp.1, hp.2, rfl⟩)
      | inr C =>
        have hc : C ∈ residualComponents G S T ∧ Odd (crossEdges G C T) := by
          simpa [R] using hzmem
        exact Or.inr (Or.inr ⟨C, hc.1, hc.2, rfl⟩)
  rw [oddComponents_deleteVerts, himage, Finset.card_image_iff.mpr hinj,
    Finset.card_disjSum, Finset.card_disjSum]
  have hb : B.card = crossEdges G S T := ports_rectangle_card G S T
  simp only [A, Finset.card_product, Finset.card_univ, Fintype.card_fin, hb]
  change T.card * 2 + crossEdges G S T + oddCount G S T = _
  omega

/-- Once components are counted, the canonical gadget deficiency is exactly
minus the original pair deficiency. -/
theorem canonicalCut_deficiency (G : SimpleGraph V)
    (hn : ∀ v, ∃ w, G.Adj v w) (S T : Finset V) (hST : Disjoint S T) :
    gadgetDeficiency G (canonicalCut G S T) = -delta G S T := by
  unfold gadgetDeficiency
  rw [canonicalCut_oddComponents G hn S T hST, Set.ncard_coe_finset,
    canonicalCut_card, crossEdges_univ_split]
  push_cast
  unfold delta
  ring

/-- Necessity, separated from arbitrary-cut normalization. -/
theorem delta_nonneg_of_gadget_tutte (G : SimpleGraph V)
    (h : ∀ U, ¬ (matchingGadget G).IsTutteViolator U)
    (S T : Finset V) (hST : Disjoint S T) : 0 ≤ delta G S T := by
  obtain ⟨M, hM⟩ := (SimpleGraph.tutte (G := matchingGadget G)).mpr h
  have hn : ∀ v, ∃ w, G.Adj v w := by
    intro v
    obtain ⟨w, hw, _⟩ := slot_partner G M hM v 0
    exact ⟨w, hw⟩
  have hh := h (canonicalCut G S T)
  rw [gadget_violator_iff, canonicalCut_deficiency G hn S T hST] at hh
  omega

/-- The substantive f-factor reduction: arbitrary gadget cuts can be normalized
into disjoint S,T; the remaining odd components count exactly oddCount. -/
theorem gadget_tutte_iff (G : SimpleGraph V) :
    (∀ U, ¬ (matchingGadget G).IsTutteViolator U) ↔
      ∀ S T, Disjoint S T → 0 ≤ delta G S T := by
  constructor
  · exact delta_nonneg_of_gadget_tutte G
  · intro h U hU
    have hn := neighbor_of_delta G h
    obtain ⟨S, T, hST, hle⟩ := gadget_cut_normalization G hn U
    rw [canonicalCut_deficiency G hn S T hST] at hle
    have hpos := (gadget_violator_iff G U).mp hU
    have hnonneg := h S T hST
    omega

/-- Tutte's two-factor criterion, derived via the matching theorem. -/
theorem twoFactor_iff (G : SimpleGraph V) :
    Nonempty (TwoFactor G) ↔ ∀ S T, Disjoint S T → 0 ≤ delta G S T := by
  classical
  rw [factor_iff_gadget_matching, SimpleGraph.tutte, gadget_tutte_iff]

/-- The strengthened deficiency has the same parity as the ordinary one. -/
theorem deltaStar_even (G : SimpleGraph V) (S T : Finset V) (h : Disjoint S T) :
    Even (deltaStar G S T) := by
  exact (delta_even G S T h).sub (even_two_mul _)

/-- Every represented component contains a vertex. -/
theorem component_nonempty {G : SimpleGraph V} {U C : Finset V}
    (hC : C ∈ components G U) : C.Nonempty := by
  obtain ⟨x⟩ := (Finset.mem_filter.mp hC).2.2.1.nonempty
  exact ⟨x.val, x.property⟩

/-- Distinct components use distinct vertices, so their number is at most the
number of vertices in the ambient set. -/
theorem components_card_le (G : SimpleGraph V) (U : Finset V) :
    (components G U).card ≤ U.card := by
  have h := Finset.card_biUnion (components_partition G U).2
  rw [(components_partition G U).1] at h
  rw [h]
  calc
    (components G U).card = ∑ C ∈ components G U, 1 := by simp
    _ ≤ ∑ C ∈ components G U, C.card := Finset.sum_le_sum fun C hC =>
      (component_nonempty hC).card_pos

/-- A connected ambient set has exactly its own vertex set as component. -/
theorem components_of_connected (G : SimpleGraph V) (U : Finset V)
    (hc : ConnectedOn G U) : components G U = {U} := by
  ext C
  simp only [components, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro hC
    apply Finset.Subset.antisymm hC.1
    obtain ⟨x⟩ := hC.2.1.nonempty
    exact connected_subset_closed hc ⟨x.val, Finset.mem_inter.mpr
      ⟨hC.1 x.property, x.property⟩⟩ hC.2.2
  · rintro rfl
    exact ⟨Finset.Subset.refl _, hc, fun _ _ _ hy _ => hy⟩

theorem oddCount_le_residual_card (G : SimpleGraph V) (S T : Finset V) :
    oddCount G S T ≤ (Finset.univ \ (S ∪ T)).card := by
  exact (Finset.card_filter_le _ _).trans (components_card_le G _)

theorem oddCount_le_one (G : SimpleGraph V) (S T : Finset V)
    (hc : ConnectedOn G (Finset.univ \ (S ∪ T))) : oddCount G S T ≤ 1 := by
  unfold oddCount residualComponents
  rw [components_of_connected G _ hc]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Parity is what turns the estimates -1 in cover-plus into nonnegativity. -/
theorem delta_nonneg_of_neg_one_le (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (h : -1 ≤ delta G S T) : 0 ≤ delta G S T := by
  obtain ⟨z, hz⟩ := delta_even G S T hST
  omega


def someEmbedding (G : SimpleGraph V) : G ↪g plus G where
  toFun := Option.some
  inj' := Option.some_injective V
  map_rel_iff' := Iff.rfl

/-- Degrees when the new universal vertex is deleted. -/
theorem degreeOutside_plus_insert_none (G : SimpleGraph V) (S : Finset V) (v : V) :
    degreeOutside (plus G) (insert none (S.image some)) (some v) = degreeOutside G S v := by
  unfold degreeOutside
  have he : ((Finset.univ \ insert none (S.image some)).filter ((plus G).Adj (some v))) =
      ((Finset.univ \ S).filter (G.Adj v)).image some := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_image]
    cases x <;> simp [plus]
  rw [he, Finset.card_image_of_injective _ (Option.some_injective V)]

/-- Exact transport for the case where the universal vertex belongs to S. -/
theorem delta_plus_insert_none (G : SimpleGraph V) (S T : Finset V) :
    delta (plus G) (insert none (S.image some)) (T.image some) = delta G S T + 2 := by
  have hi : Function.Injective (fun C : Finset V => C.image (some : V → Option V)) :=
    by
      intro A B h
      ext x
      have := Finset.ext_iff.mp h (some x)
      simpa using this
  have he : Finset.univ \ (insert none (S.image some) ∪ T.image some) =
      (Finset.univ \ (S ∪ T)).image some := by
    ext x
    cases x <;> simp
  have hcomp : residualComponents (plus G) (insert none (S.image some)) (T.image some) =
      (residualComponents G S T).image (fun C => C.image some) := by
    unfold residualComponents
    rw [he]
    exact components_image G (someEmbedding G) _
  have hedge : ∀ C : Finset V, crossEdges (plus G) (C.image some) (T.image some) =
      crossEdges G C T := by
    intro C
    simp only [crossEdges_sum, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    apply Finset.sum_congr rfl
    intro x hx
    have hh : ((T.image some).filter ((plus G).Adj (some x))) =
        (T.filter (G.Adj x)).image some := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image]
      cases y <;> simp [plus]
    rw [hh, Finset.card_image_of_injective _ (Option.some_injective V)]
  have ho : oddCount (plus G) (insert none (S.image some)) (T.image some) = oddCount G S T := by
    unfold oddCount
    rw [hcomp, Finset.filter_image]
    simp_rw [hedge]
    exact Finset.card_image_of_injective _ hi
  simp only [delta, ho, Finset.card_insert_of_notMem (by simp : none ∉ S.image some),
    Finset.card_image_of_injective _ (Option.some_injective V),
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), degreeOutside_plus_insert_none]
  push_cast
  ring

/-- Any induced subgraph retaining the universal vertex is connected. -/
theorem plus_connectedOn (G : SimpleGraph V) (U : Finset (Option V)) (hu : none ∈ U) :
    ConnectedOn (plus G) U := by
  let z : (U : Set (Option V)) := ⟨none, hu⟩
  have hz : ∀ x : (U : Set (Option V)), (plus G).induce (U : Set (Option V)) |>.Reachable x z := by
    intro x
    by_cases he : x = z
    · subst x; exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable
      have : x.val ≠ none := fun h => he (Subtype.ext h)
      cases hx : x.val with
      | none => exact (this hx).elim
      | some v => change (plus G).Adj x.val none; rw [hx]; trivial
  letI : Nonempty (U : Set (Option V)) := ⟨z⟩
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- Degrees of old vertices increase by one when none is not deleted. -/
theorem degreeOutside_plus_image (G : SimpleGraph V) (S : Finset V) (v : V) :
    degreeOutside (plus G) (S.image some) (some v) = degreeOutside G S v + 1 := by
  unfold degreeOutside
  have he : ((Finset.univ \ S.image some).filter ((plus G).Adj (some v))) =
      insert none (((Finset.univ \ S).filter (G.Adj v)).image some) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_image]
    cases x <;> simp [plus]
  rw [he, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective V)]

theorem degreeOutside_plus_none (G : SimpleGraph V) (S : Finset V) :
    degreeOutside (plus G) (S.image some) none = Fintype.card V - S.card := by
  unfold degreeOutside
  have he : ((Finset.univ \ S.image some).filter ((plus G).Adj none)) =
      (Finset.univ \ S).image some := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image]
    cases x <;> simp [plus]
  rw [he, Finset.card_image_of_injective _ (Option.some_injective V)]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]

/-- The second cover-plus case, with the universal vertex in T. The coarse
component bound is sufficient after using parity. -/
theorem delta_plus_none_right (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) (S T : Finset V) (hST : Disjoint S T) :
    0 ≤ delta (plus G) (S.image some) (insert none (T.image some)) := by
  have hST' : Disjoint (S.image (some : V → Option V)) (insert none (T.image some)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have hb : a ∈ T := by simpa using hy
    exact Finset.disjoint_left.mp hST ha hb
  apply delta_nonneg_of_neg_one_le _ _ _ hST'
  have hcard : S.card + T.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hST]
    exact Finset.card_le_univ _
  have hr : Finset.univ \ (S.image some ∪ insert none (T.image some)) =
      (Finset.univ \ (S ∪ T)).image some := by
    ext x
    cases x <;> simp [or_comm]
  have ho := oddCount_le_residual_card (plus G) (S.image some) (insert none (T.image some))
  rw [hr, Finset.card_image_of_injective _ (Option.some_injective V)] at ho
  have hrc : (Finset.univ \ (S ∪ T)).card = Fintype.card V - (S.card + T.card) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint hST]
  rw [hrc] at ho
  have hd : delta (plus G) (S.image some) (insert none (T.image some)) =
      2 * (S.card : ℤ) - T.card - 2 + (Fintype.card V - S.card : ℕ) +
      (∑ t ∈ T, (degreeOutside G S t : ℤ)) -
      oddCount (plus G) (S.image some) (insert none (T.image some)) := by
    simp only [delta, Finset.card_image_of_injective _ (Option.some_injective V),
      Finset.card_insert_of_notMem (by simp : none ∉ T.image some),
      Finset.sum_insert (by simp : none ∉ T.image some), degreeOutside_plus_none,
      Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), degreeOutside_plus_image,
      Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    ring
  have hsumn : 0 ≤ ∑ t ∈ T, (degreeOutside G S t : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rw [hd]
  by_cases hs : S.Nonempty
  · have := hs.card_pos
    omega
  · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst S
    by_cases ht : T.Nonempty
    · obtain ⟨t, ht⟩ := ht
      have hneighbor : 1 ≤ degreeOutside G ∅ t := by
        have hex : ∃ u : V, u ≠ t := by
          by_contra hh
          push Not at hh
          have hu : (Finset.univ : Finset V) ⊆ {t} := by
            intro u _
            exact Finset.mem_singleton.mpr (hh u)
          have := Finset.card_le_card hu
          simp at this
          omega
        obtain ⟨u, hu⟩ := hex
        obtain ⟨v, hv⟩ := (hc t u).nonempty_neighborSet_left hu.symm
        apply Finset.card_pos.mpr
        exact ⟨v, by simpa [degreeOutside] using hv⟩
      have hlo := Finset.single_le_sum (f := fun t => (degreeOutside G ∅ t : ℤ))
        (fun _ _ => Int.natCast_nonneg _) ht
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Nat.sub_zero] at *
      omega
    · have hT : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst T
      have hcon : ConnectedOn (plus G) ((Finset.univ : Finset V).image some) := by
        apply (connectedOn_image_iff G (someEmbedding G) _).mpr
        change (G.induce (↑(Finset.univ : Finset V) : Set V)).Connected
        rw [Finset.coe_univ]
        exact hc.map (G.induceUnivIso.symm.toHom) (G.induceUnivIso.symm.surjective)
      have ho1 := oddCount_le_one (plus G) ((∅ : Finset V).image some)
        (insert none ((∅ : Finset V).image some))
        (hr.symm ▸ (by simpa using hcon))
      simp at *
      omega

/-- The isolated vertices of G-S inside T form an independent set. Counting
its edges to S in both directions is the key estimate of cover-plus(iii). -/
theorem zero_degree_card_bound (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v, k ≤ degreeOutside G ∅ v)
    (hstar : ∀ v A, Independent G A → (∀ a ∈ A, G.Adj v a) → A.card ≤ k + 1)
    (S T : Finset V) (hST : Disjoint S T) :
    (T.filter fun t => degreeOutside G S t = 0).card ≤ 2 * S.card := by
  let A := T.filter fun t => degreeOutside G S t = 0
  have hN : ∀ t ∈ A, ∀ v, G.Adj t v → v ∈ S := by
    intro t ht v htv
    have hz := (Finset.mem_filter.mp ht).2
    have he : ((Finset.univ \ S).filter (G.Adj t)) = ∅ := Finset.card_eq_zero.mp hz
    by_contra hv
    have hm : v ∈ ((Finset.univ \ S).filter (G.Adj t)) := by simp [hv, htv]
    rw [he] at hm
    exact Finset.notMem_empty _ hm
  have hA : Independent G A := by
    intro x hx y hy hxy
    exact Finset.disjoint_left.mp hST (hN x hx y hxy) (Finset.mem_filter.mp hy).1
  have hd : ∀ t ∈ A, k ≤ (S.filter (G.Adj t)).card := by
    intro t ht
    have he : (Finset.univ.filter (G.Adj t)) = S.filter (G.Adj t) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hv => ⟨hN t ht v hv, hv⟩, And.right⟩
    simpa only [degreeOutside, Finset.sdiff_empty, he] using hdeg t
  have hlo : k * A.card ≤ crossEdges G A S := by
    rw [crossEdges_sum]
    calc
      k * A.card = ∑ t ∈ A, k := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum hd
  have hhi : crossEdges G S A ≤ (k + 1) * S.card := by
    rw [crossEdges_sum]
    calc
      _ ≤ ∑ s ∈ S, (k + 1) := by
        apply Finset.sum_le_sum
        intro s hs
        apply hstar s (A.filter (G.Adj s))
        · exact fun x hx y hy => hA x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
        · exact fun x hx => (Finset.mem_filter.mp hx).2
      _ = _ := by simp [Nat.mul_comm]
  rw [crossEdges_symm] at hlo
  change A.card ≤ 2 * S.card
  nlinarith

/-- The third cover-plus case, where the universal vertex survives in the
residual graph, needs only the degree and independent-neighborhood bounds. -/
theorem delta_plus_none_neither (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v, k ≤ degreeOutside G ∅ v)
    (hstar : ∀ v A, Independent G A → (∀ a ∈ A, G.Adj v a) → A.card ≤ k + 1)
    (S T : Finset V) (hST : Disjoint S T) :
    0 ≤ delta (plus G) (S.image some) (T.image some) := by
  have hST' : Disjoint (S.image (some : V → Option V)) (T.image some) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have hb : a ∈ T := by simpa using hy
    exact Finset.disjoint_left.mp hST ha hb
  apply delta_nonneg_of_neg_one_le _ _ _ hST'
  have ho := oddCount_le_one (plus G) (S.image some) (T.image some)
    (plus_connectedOn G _ (by simp))
  have hA := zero_degree_card_bound G k hk hdeg hstar S T hST
  have hsum : T.card ≤ (T.filter fun t => degreeOutside G S t = 0).card +
      ∑ t ∈ T, degreeOutside G S t := by
    have h := Finset.sum_le_sum (s := T) (f := fun _ => (1 : ℕ))
      (g := fun t => (if degreeOutside G S t = 0 then 1 else 0) + degreeOutside G S t)
      (by intro t ht; split_ifs <;> omega)
    simpa [Finset.sum_add_distrib, ← Finset.sum_filter] using h
  have hsumZ : (∑ t ∈ T, (degreeOutside G S t : ℤ)) =
      (∑ t ∈ T, degreeOutside G S t : ℕ) := by simp
  simp only [delta, Finset.card_image_of_injective _ (Option.some_injective V),
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), degreeOutside_plus_image,
    Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, hsumZ]
  omega

/-- Lemma cover-plus(ii),(iii), all three locations of the universal vertex.
The independent-neighbor hypothesis is the star bound from tools-bounds(a). -/
theorem plus_deficiency_nonneg (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v, k ≤ degreeOutside G ∅ v)
    (hstar : ∀ v A, Independent G A → (∀ a ∈ A, G.Adj v a) → A.card ≤ k + 1)
    (hd : ∀ S T, Disjoint S T → -2 ≤ delta G S T) :
    ∀ S T, Disjoint S T → 0 ≤ delta (plus G) S T := by
  intro S T hST
  let A := Finset.univ.filter fun v => some v ∈ S
  let B := Finset.univ.filter fun v => some v ∈ T
  have hab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hST (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hS0 : none ∉ S → S = A.image some := by
    intro h
    ext x
    cases x <;> simp [A, h]
  have hS1 : none ∈ S → S = insert none (A.image some) := by
    intro h
    ext x
    cases x <;> simp [A, h]
  have hT0 : none ∉ T → T = B.image some := by
    intro h
    ext x
    cases x <;> simp [B, h]
  have hT1 : none ∈ T → T = insert none (B.image some) := by
    intro h
    ext x
    cases x <;> simp [B, h]
  by_cases hs : none ∈ S
  · have ht : none ∉ T := Finset.disjoint_left.mp hST hs
    rw [hS1 hs, hT0 ht, delta_plus_insert_none]
    have := hd A B hab
    omega
  · rw [hS0 hs]
    by_cases ht : none ∈ T
    · rw [hT1 ht]
      exact delta_plus_none_right G hc hn A B hab
    · rw [hT0 ht]
      exact delta_plus_none_neither G k hk hdeg hstar A B hab

/-- Remove the repeated terminal vertex of a closed simple walk. -/
theorem cycleList_of_walk {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    (hp : p.IsCycle) : CycleList G p.dropLast.support := by
  refine ⟨?_, ⟨p.dropLast.support_ne_nil, hp.isPath_dropLast.support_nodup,
    p.dropLast.isChain_adj_support⟩, ?_⟩
  · have hlen := hp.three_le_length
    rw [Walk.length_support, Walk.length_dropLast]
    omega
  · intro a b hab
    have ha : a = v := by
      have h := hab.1
      rw [List.head?_eq_some_head p.dropLast.support_ne_nil, Walk.head_support] at h
      exact (Option.some.inj h).symm
    have hb : b = p.penultimate := by
      have h := hab.2
      rw [List.getLast?_eq_some_getLast p.dropLast.support_ne_nil, Walk.getLast_support] at h
      exact (Option.some.inj h).symm
    subst a; subst b
    exact p.adj_penultimate hp.not_nil

/-- A component of a finite two-factor has a spanning cycle list, starting at
any prescribed vertex of that component. -/
theorem factor_component_cycle (G : SimpleGraph V) (F : TwoFactor G)
    (c : F.graph.ConnectedComponent) (v : V) (hv : v ∈ c.supp) :
    ∃ q : List V, CycleList G q ∧ q.head? = some v ∧
      ∀ x, x ∈ q ↔ x ∈ c.supp := by
  have hcy : F.graph.IsCycles := by
    intro a _
    exact F.regular a
  have hn : (F.graph.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    have he := F.regular v
    exact (show Nat.card {w // F.graph.Adj v w} ≠ 0 by omega)
  obtain ⟨p, hp, hc⟩ := hcy.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv hn
  refine ⟨p.dropLast.support, ?_, ?_, ?_⟩
  · obtain ⟨hlen, hpath, hclose⟩ := cycleList_of_walk p hp
    exact ⟨hlen, ⟨hpath.1, hpath.2.1, hpath.2.2.imp (fun _ _ h => F.subgraph h)⟩,
      fun a b h => F.subgraph (hclose a b h)⟩
  · rw [List.head?_eq_some_head p.dropLast.support_ne_nil, Walk.head_support]
  · intro x
    rw [← hc, Walk.mem_verts_toSubgraph]
    have he := p.support_dropLast_concat hp.not_nil
    rw [← he, List.mem_append, List.mem_singleton]
    constructor
    · exact Or.inl
    · rintro (h | rfl)
      · exact h
      · exact p.dropLast.start_mem_support

/-- Lists avoiding the universal vertex are precisely lists mapped by `some`. -/
theorem list_eq_map_some (l : List (Option V)) (h : none ∉ l) :
    ∃ q : List V, q.map some = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    have hl : none ∉ l := fun hh => h (List.mem_cons_of_mem a hh)
    obtain ⟨q, rfl⟩ := ih hl
    cases a with
    | none => exact (h (List.mem_cons_self)).elim
    | some a => exact ⟨a :: q, rfl⟩

/-- Pull back a path in the universal extension along the original vertices. -/
theorem pathList_of_map_some (G : SimpleGraph V) (q : List V)
    (h : PathList (plus G) (q.map some)) : PathList G q := by
  refine ⟨fun he => h.1 (by simp [he]), List.Nodup.of_map _ h.2.1, ?_⟩
  simpa only [List.isChain_map, plus] using h.2.2

theorem cycleList_of_map_some (G : SimpleGraph V) (q : List V)
    (h : CycleList (plus G) (q.map some)) : CycleList G q := by
  refine ⟨by simpa using h.1, pathList_of_map_some G q h.2.1, ?_⟩
  intro a b hab
  apply h.2.2 (some a) (some b)
  constructor
  · simpa [List.head?_map, hab.1]
  · simpa [List.getLast?_map, hab.2]

/-- Decompose the regular graph into simple cycles; delete none from its cycle.
Only this direction of cover-plus(i) is required for the imported theorem. -/
theorem cover_of_plus_factor (G : SimpleGraph V) (F : TwoFactor (plus G)) :
    Nonempty (Cover G) := by
  let c₀ := F.graph.connectedComponentMk none
  obtain ⟨q₀, hq₀, hhead, hmem₀⟩ := factor_component_cycle (plus G) F c₀ none rfl
  have hform : q₀ = none :: q₀.tail := by
    cases q₀ with
    | nil => simp at hhead
    | cons a l => simp only [List.head?_cons, Option.some.injEq] at hhead; simp [hhead]
  have hnd : q₀.tail.Nodup := hq₀.2.1.2.1.tail
  have hn : none ∉ q₀.tail := by
    have h := hq₀.2.1.2.1
    rw [hform, List.nodup_cons] at h
    exact h.1
  obtain ⟨p, hp⟩ := list_eq_map_some q₀.tail hn
  have hpvalid : PathList G p := by
    apply pathList_of_map_some
    rw [hp]
    refine ⟨?_, hnd, hq₀.2.1.2.2.tail⟩
    intro he
    have hlen := hq₀.1
    rw [hform, he] at hlen
    simp at hlen
  have pmem : ∀ v, v ∈ p ↔ some v ∈ c₀.supp := by
    intro v
    have h := hmem₀ (some v)
    rw [hform, List.mem_cons] at h
    simpa [← hp] using h
  let C := {c : F.graph.ConnectedComponent // c ≠ c₀}
  have cycles : ∀ c : C, ∃ q : List V, CycleList G q ∧
      ∀ v, v ∈ q ↔ some v ∈ c.val.supp := by
    intro c
    obtain ⟨v, hv⟩ := c.val.nonempty_supp
    obtain ⟨q, hq, _, hmem⟩ := factor_component_cycle (plus G) F c.val v hv
    have hnone : none ∉ q := by
      intro hh
      exact c.property (ConnectedComponent.eq_of_common_vertex ((hmem none).mp hh) (show none ∈ c₀.supp from rfl))
    obtain ⟨r, hr⟩ := list_eq_map_some q hnone
    refine ⟨r, cycleList_of_map_some G r (hr.symm ▸ hq), ?_⟩
    intro v
    simpa [← hr] using hmem (some v)
  choose q hq hmem using cycles
  let cs : List C := Finset.univ.toList
  let qs := cs.map q
  have qsvalid : ∀ l ∈ qs, CycleList G l := by
    intro l hl
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    exact hq c
  have qsnd : qs.flatten.Nodup := by
    apply List.nodup_flatten.mpr
    refine ⟨fun l hl => (qsvalid l hl).2.1.2.1, ?_⟩
    apply List.pairwise_map.mpr
    have hcs : cs.Nodup := Finset.nodup_toList _
    apply hcs.imp
    intro c d hne v hv hw
    apply hne
    apply Subtype.ext
    exact ConnectedComponent.eq_of_common_vertex ((hmem c v).mp hv) ((hmem d v).mp hw)
  refine ⟨⟨p, qs, hpvalid, qsvalid, ?_, ?_⟩⟩
  · apply List.nodup_append'.mpr
    refine ⟨hpvalid.2.1, qsnd, ?_⟩
    intro v hv hw
    obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hw
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    exact c.property (ConnectedComponent.eq_of_common_vertex ((hmem c v).mp hvl) ((pmem v).mp hv))
  · intro v
    by_cases hv : F.graph.connectedComponentMk (some v) = c₀
    · exact List.mem_append_left _ ((pmem v).mpr hv)
    · apply List.mem_append_right
      apply List.mem_flatten.mpr
      let c : C := ⟨F.graph.connectedComponentMk (some v), hv⟩
      refine ⟨q c, List.mem_map.mpr ⟨c, ?_, rfl⟩, (hmem c v).mpr rfl⟩
      simp [cs]


/- Elementary tools are below Defs and above CoverCounting to avoid a cycle:
CoverCounting will need separation in the saturated-piece argument. -/
variable (G : SimpleGraph V)

/-- The distance parameter in separation really is at least two. -/
theorem separation_distance_ge_two (hc : G.Connected) (S T : Finset V)
    (ha : Anticomplete G S T) (ell : ℕ)
    (hd : ∃ x ∈ S, ∃ y ∈ T, G.dist x y = ell) : 2 ≤ ell := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hd
  have hne : x ≠ y := by
    intro h
    subst y
    exact Finset.disjoint_left.mp ha.1 hx hy
  have hzero : G.dist x y ≠ 0 := fun h => hne (hc.dist_eq_zero_iff.mp h)
  have hone : G.dist x y ≠ 1 := fun h => ha.2 x hx y hy (G.dist_eq_one_iff_adj.mp h)
  omega

/-- Interior vertices of a shortest set-to-set bridge lie in neither end set. -/
theorem bridge_interior_notMem (S T : Finset V) {x y : V}
    (hx : x ∈ S) (hy : y ∈ T) (p : G.Walk x y)
    (hm : ∀ a ∈ S, ∀ b ∈ T, p.length ≤ G.dist a b)
    {i : ℕ} (hi : 0 < i) (hil : i < p.length) :
    p.getVert i ∉ S ∧ p.getVert i ∉ T := by
  constructor
  · intro h
    have h₁ := hm _ h _ hy
    have h₂ := G.dist_le (p.drop i)
    rw [Walk.drop_length] at h₂
    omega
  · intro h
    have h₁ := hm _ hx _ h
    have h₂ := G.dist_le (p.take i)
    rw [Walk.take_length] at h₂
    omega

/-- No bridge vertex beyond the first can see the first tree. -/
theorem bridge_no_edge_left (S T : Finset V) {x y : V}
    (hy : y ∈ T) (p : G.Walk x y)
    (hm : ∀ a ∈ S, ∀ b ∈ T, p.length ≤ G.dist a b)
    {i : ℕ} (hi : 2 ≤ i) (hil : i ≤ p.length) :
    ∀ a ∈ S, ¬ G.Adj a (p.getVert i) := by
  intro a ha he
  have h₁ := hm _ ha _ hy
  have h₂ := G.dist_le ((p.drop i).cons he)
  simp only [Walk.length_cons, Walk.drop_length] at h₂
  omega

/-- Symmetric edge exclusion, including the distance-two bridge case. -/
theorem bridge_no_edge_right (S T : Finset V) {x y : V}
    (hx : x ∈ S) (p : G.Walk x y)
    (hm : ∀ a ∈ S, ∀ b ∈ T, p.length ≤ G.dist a b)
    {i : ℕ} (hi : i + 2 ≤ p.length) :
    ∀ b ∈ T, ¬ G.Adj (p.getVert i) b := by
  intro b hb he
  have h₁ := hm _ hx _ hb
  have h₂ := G.dist_le ((p.take i).append he.toWalk)
  simp only [Walk.length_append, Walk.take_length, Walk.length_cons, Walk.length_nil] at h₂
  omega

/-- A shortest bridge itself already supplies `ell + 1` vertices. -/
theorem distance_add_one_le_tree (hc : G.Connected) (x y : V) :
    G.dist x y + 1 ≤ largestInducedTreeSize G := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  have h := card_le_largestInducedTreeSize (p.induce_support_isTree_of_length_eq_dist hp)
  rw [List.toFinset_card_of_nodup (p.isPath_of_length_eq_dist hp).support_nodup,
    Walk.length_support, hp] at h
  exact h


/- Self-contained leaf-removal API, shared in substance with Forest but with no
import of that downstream module. -/
variable {G : SimpleGraph V}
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
  refine ⟨hc.map f ?_, ht.isAcyclic.embedding (G.induceHomOfLE (Finset.erase_subset _ _))⟩
  intro x
  refine ⟨⟨⟨x.val, (Finset.mem_erase.mp x.property).2⟩, ?_⟩, rfl⟩
  intro he
  exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val (Set.mem_singleton_iff.mp he))


/-- Parity attachment, with an arbitrary induced tree as backbone. The leaf
induction assigns a marked leaf opposite its parent and an unmarked leaf with
its parent; this is the parity coloring of tools-P. -/
theorem parity_backbone (T B : Finset V) (hT : TreeOn G T)
    (hB : TreeOn G B) (hd : Disjoint T B) (w : V) (hw : w ∈ B)
    (hr : ∃ r ∈ T, G.Adj r w)
    (hedge : ∀ t ∈ T, ∀ b ∈ B, G.Adj t b → b = w) :
    ∃ A C : Finset V, Disjoint A C ∧ A ∪ C = T ∧
      TreeOn G (A ∪ B) ∧ TreeOn G (C ∪ B) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨r, hrT, hrw⟩ := hr
    by_cases hn : 1 < T.card
    · obtain ⟨v, hv, hvr, a, ha, hva, hu⟩ := tree_leaf_ne hT hn r
      have ht' := tree_erase_leaf hT hv ha hva hu
      obtain ⟨A₀, C₀, hd₀, he₀, hA₀, hC₀⟩ := ih (T.erase v)
        (Finset.erase_ssubset hv) ht' (hd.mono_left (Finset.erase_subset _ _))
        ⟨r, Finset.mem_erase.mpr ⟨Ne.symm hvr, hrT⟩, hrw⟩
        (fun t ht => hedge t (Finset.mem_of_mem_erase ht))
      have ha' : a ∈ A₀ ∪ C₀ := by
        rw [he₀]; exact Finset.mem_erase.mpr ⟨hva.ne.symm, ha⟩
      have orient : ∃ A C : Finset V, Disjoint A C ∧ A ∪ C = T.erase v ∧
          a ∈ A ∧ TreeOn G (A ∪ B) ∧ TreeOn G (C ∪ B) := by
        rcases Finset.mem_union.mp ha' with h | h
        · exact ⟨A₀, C₀, hd₀, he₀, h, hA₀, hC₀⟩
        · exact ⟨C₀, A₀, hd₀.symm, by rw [Finset.union_comm, he₀], h, hC₀, hA₀⟩
      obtain ⟨A, C, hAC, he, haA, hA, hC⟩ := orient
      have hAT : A ⊆ T := (he ▸ Finset.subset_union_left).trans (Finset.erase_subset _ _)
      have hCT : C ⊆ T := (he ▸ Finset.subset_union_right).trans (Finset.erase_subset _ _)
      have hvA : v ∉ A := fun h => Finset.notMem_erase v T (he ▸ Finset.mem_union_left C h)
      have hvC : v ∉ C := fun h => Finset.notMem_erase v T (he ▸ Finset.mem_union_right A h)
      have hvB : v ∉ B := fun h => Finset.disjoint_left.mp hd hv h
      by_cases hvw : G.Adj v w
      · refine ⟨A, insert v C, by simpa [hvA] using hAC, ?_, hA, ?_⟩
        · rw [Finset.union_insert, he, Finset.insert_erase hv]
        · rw [Finset.insert_union]
          apply hC.induce_insert_of_unique_adj (by simp [hvC, hvB])
            (Finset.mem_union_right C hw) hvw
          intro b hb hvb
          rcases Finset.mem_union.mp hb with hb | hb
          · have hba := hu b (hCT hb) hvb
            exact (Finset.disjoint_left.mp hAC haA (hba ▸ hb)).elim
          · exact hedge v hv b hb hvb
      · refine ⟨insert v A, C, by simpa [hvC] using hAC, ?_, ?_, hC⟩
        · rw [Finset.insert_union, he, Finset.insert_erase hv]
        · rw [Finset.insert_union]
          apply hA.induce_insert_of_unique_adj (by simp [hvA, hvB])
            (Finset.mem_union_left B haA) hva
          intro b hb hvb
          rcases Finset.mem_union.mp hb with hb | hb
          · exact hu b (hAT hb) hvb
          · exact (hvw ((hedge v hv b hb hvb) ▸ hvb)).elim
    · have he : T = {r} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        exact ⟨hrT, fun x hx => Finset.card_le_one.mp (by omega) x hx r hrT⟩
      refine ⟨{r}, ∅, by simp, by simpa using he.symm, ?_, by simpa using hB⟩
      simp only [Finset.singleton_union]
      exact hB.induce_insert_of_unique_adj
        (fun h => Finset.disjoint_left.mp hd hrT h) hw hrw
        (fun b hb hrb => hedge r hrT b hb hrb)

/-- The larger parity class retains at least half of the attached tree. -/
theorem half_backbone (T B : Finset V) (hT : TreeOn G T)
    (hB : TreeOn G B) (hd : Disjoint T B) (w : V) (hw : w ∈ B)
    (hr : ∃ r ∈ T, G.Adj r w)
    (hedge : ∀ t ∈ T, ∀ b ∈ B, G.Adj t b → b = w) :
    ∃ A ⊆ T, (T.card + 1) / 2 ≤ A.card ∧ TreeOn G (A ∪ B) := by
  obtain ⟨A, C, hAC, he, hA, hC⟩ := parity_backbone T B hT hB hd w hw hr hedge
  have hcard := Finset.card_union_of_disjoint hAC
  rw [he] at hcard
  by_cases h : (T.card + 1) / 2 ≤ A.card
  · exact ⟨A, he ▸ Finset.subset_union_left, h, hA⟩
  · exact ⟨C, he ▸ Finset.subset_union_right, by omega, hC⟩

variable (G : SimpleGraph V)

-- paper/sec_tools.tex:55, lem:tools-sep. The distance is specified by its minimum property.
theorem separation_bound (hc : G.Connected) (S T : Finset V)
    (hs : TreeOn G S) (ht : TreeOn G T) (ha : Anticomplete G S T)
    (ell : ℕ) (hd : ∃ x ∈ S, ∃ y ∈ T, G.dist x y = ell)
    (hm : ∀ x ∈ S, ∀ y ∈ T, ell ≤ G.dist x y) :
    (S.card + 1) / 2 + (T.card + 1) / 2 + ell - 1 ≤ largestInducedTreeSize G := by
  have hell := separation_distance_ge_two G hc S T ha ell hd
  obtain ⟨x, hx, y, hy, hxy⟩ := hd
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  have plen : p.length = ell := hp.trans hxy
  have pmin : ∀ a ∈ S, ∀ b ∈ T, p.length ≤ G.dist a b := by
    simpa [plen] using hm
  let q := (p.drop 1).take (ell - 2)
  let W := q.support.toFinset
  have qdist : q.length = G.dist _ _ :=
    length_eq_dist_of_subwalk hp (((p.drop 1).isSubwalk_take _).trans (p.isSubwalk_drop 1))
  have qlen : q.length = ell - 2 := by simp [q, Walk.take_length, Walk.drop_length, plen]; omega
  have wtree : TreeOn G W := q.induce_support_isTree_of_length_eq_dist qdist
  have wcard : W.card = ell - 1 := by
    dsimp [W]
    rw [List.toFinset_card_of_nodup (q.isPath_of_length_eq_dist qdist).support_nodup,
      Walk.length_support, qlen]
    omega
  have windex : ∀ b ∈ W, ∃ i, 0 < i ∧ i < ell ∧ b = p.getVert i := by
    intro b hb
    obtain ⟨j, hj, hjl⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hb)
    have hjn : j ≤ ell - 2 := by simpa [qlen] using hjl
    refine ⟨1 + j, by omega, by omega, ?_⟩
    simpa [q, Walk.take_getVert, Walk.drop_getVert, Nat.min_eq_right hjn] using hj.symm
  have wfirst : p.getVert 1 ∈ W := List.mem_toFinset.mpr q.start_mem_support
  have wlast : p.getVert (ell - 1) ∈ W := by
    have h := q.end_mem_support
    have he : 1 + (ell - 2) = ell - 1 := by omega
    simpa [W, q, Walk.drop_getVert, he] using h
  have sw : Disjoint S W := by
    apply Finset.disjoint_left.mpr
    intro b hb hbW
    obtain ⟨i, hi, hil, rfl⟩ := windex b hbW
    exact (bridge_interior_notMem G S T hx hy p pmin hi (by omega)).1 hb
  have tw : Disjoint T W := by
    apply Finset.disjoint_left.mpr
    intro b hb hbW
    obtain ⟨i, hi, hil, rfl⟩ := windex b hbW
    exact (bridge_interior_notMem G S T hx hy p pmin hi (by omega)).2 hb
  have leftEdge : ∀ a ∈ S, ∀ b ∈ W, G.Adj a b → b = p.getVert 1 := by
    intro a haS b hb hab
    obtain ⟨i, hi, hil, rfl⟩ := windex b hb
    by_cases he : i = 1
    · rw [he]
    · exact (bridge_no_edge_left G S T hy p pmin (by omega) (by omega) a haS hab).elim
  obtain ⟨A, hAS, hAc, hAt⟩ := half_backbone S W hs wtree sw (p.getVert 1) wfirst
    ⟨x, hx, by simpa using p.adj_getVert_succ (i := 0) (by omega)⟩ leftEdge
  have taw : Disjoint T (A ∪ W) := Finset.disjoint_union_right.mpr
    ⟨ha.1.symm.mono_right hAS, tw⟩
  have rightEdge : ∀ t ∈ T, ∀ b ∈ A ∪ W, G.Adj t b → b = p.getVert (ell - 1) := by
    intro t htT b hb htb
    rcases Finset.mem_union.mp hb with hb | hb
    · exact (ha.2 b (hAS hb) t htT htb.symm).elim
    · obtain ⟨i, hi, hil, rfl⟩ := windex b hb
      by_cases he : i = ell - 1
      · rw [he]
      · exact (bridge_no_edge_right G S T hx p pmin (by omega) t htT htb.symm).elim
  have hyedge : G.Adj y (p.getVert (ell - 1)) := by
    have h := (p.adj_getVert_succ (i := ell - 1) (by omega)).symm
    have he : ell - 1 + 1 = p.length := by omega
    simpa [he] using h
  obtain ⟨C, hCT, hCc, hCt⟩ := half_backbone T (A ∪ W) ht hAt taw
    (p.getVert (ell - 1)) (Finset.mem_union_right A wlast) ⟨y, hy, hyedge⟩ rightEdge
  have hbound := card_le_largestInducedTreeSize hCt
  rw [Finset.card_union_of_disjoint (taw.mono_left hCT),
    Finset.card_union_of_disjoint (sw.mono_left hAS), wcard] at hbound
  omega

end
end K3.CoverProof

-- Package audit: every public theorem is checked below.
#print axioms K3.CoverProof.deltaStar_le_delta
#print axioms K3.CoverProof.matching_of_involution
#print axioms K3.CoverProof.gadget_matching_of_factor
#print axioms K3.CoverProof.slot_partner
#print axioms K3.CoverProof.factor_of_gadget_matching
#print axioms K3.CoverProof.factor_iff_gadget_matching
#print axioms K3.CoverProof.singleton_tree
#print axioms K3.CoverProof.component_cover
#print axioms K3.CoverProof.connected_subset_closed
#print axioms K3.CoverProof.components_partition
#print axioms K3.CoverProof.crossEdges_sum
#print axioms K3.CoverProof.crossEdges_symm
#print axioms K3.CoverProof.slot_mem_canonicalCut
#print axioms K3.CoverProof.port_mem_canonicalCut
#print axioms K3.CoverProof.reversePort_reversePort
#print axioms K3.CoverProof.gadget_port_adj_port
#print axioms K3.CoverProof.gadget_slots_twins
#print axioms K3.CoverProof.canonicalCut_card
#print axioms K3.CoverProof.canonicalCut_T_slot_isolated
#print axioms K3.CoverProof.canonicalCut_ST_port_isolated
#print axioms K3.CoverProof.gadget_ports_reachable
#print axioms K3.CoverProof.gadget_violator_iff
#print axioms K3.CoverProof.degreeOutside_ge_two_of_delta
#print axioms K3.CoverProof.neighbor_of_delta
#print axioms K3.CoverProof.slot_mem_residualBlock
#print axioms K3.CoverProof.port_mem_residualBlock
#print axioms K3.CoverProof.residualBlock_disjoint_cut
#print axioms K3.CoverProof.residualBlock_closed
#print axioms K3.CoverProof.ports_rectangle_card
#print axioms K3.CoverProof.residualBlock_card
#print axioms K3.CoverProof.residualBlock_connected
#print axioms K3.CoverProof.residualBlock_isComponent
#print axioms K3.CoverProof.cut_port_neighbor_unique
#print axioms K3.CoverProof.cut_slot_neighbors_reachable
#print axioms K3.CoverProof.cut_port_neighbors_two_components
#print axioms K3.CoverProof.canonicalCut_survivor_cases
#print axioms K3.CoverProof.canonicalCut_SS_pair
#print axioms K3.CoverProof.canonicalCut_oddComponents
#print axioms K3.CoverProof.gadget_cut_normalization
#print axioms K3.CoverProof.crossEdges_components
#print axioms K3.CoverProof.crossEdges_self_even
#print axioms K3.CoverProof.degreeOutside_sum
#print axioms K3.CoverProof.delta_even
#print axioms K3.CoverProof.crossEdges_union
#print axioms K3.CoverProof.residual_crossEdges_split
#print axioms K3.CoverProof.residualBlock_odd_iff
#print axioms K3.CoverProof.crossEdges_univ_split
#print axioms K3.CoverProof.canonicalCut_deficiency
#print axioms K3.CoverProof.delta_nonneg_of_gadget_tutte
#print axioms K3.CoverProof.gadget_tutte_iff
#print axioms K3.CoverProof.twoFactor_iff
#print axioms K3.CoverProof.deltaStar_even
#print axioms K3.CoverProof.component_nonempty
#print axioms K3.CoverProof.components_card_le
#print axioms K3.CoverProof.components_of_connected
#print axioms K3.CoverProof.oddCount_le_residual_card
#print axioms K3.CoverProof.oddCount_le_one
#print axioms K3.CoverProof.delta_nonneg_of_neg_one_le
#print axioms K3.CoverProof.connectedOn_image_iff
#print axioms K3.CoverProof.components_image
#print axioms K3.CoverProof.degreeOutside_plus_insert_none
#print axioms K3.CoverProof.delta_plus_insert_none
#print axioms K3.CoverProof.plus_connectedOn
#print axioms K3.CoverProof.degreeOutside_plus_image
#print axioms K3.CoverProof.degreeOutside_plus_none
#print axioms K3.CoverProof.delta_plus_none_right
#print axioms K3.CoverProof.zero_degree_card_bound
#print axioms K3.CoverProof.delta_plus_none_neither
#print axioms K3.CoverProof.plus_deficiency_nonneg
#print axioms K3.CoverProof.cycleList_of_walk
#print axioms K3.CoverProof.factor_component_cycle
#print axioms K3.CoverProof.list_eq_map_some
#print axioms K3.CoverProof.pathList_of_map_some
#print axioms K3.CoverProof.cycleList_of_map_some
#print axioms K3.CoverProof.cover_of_plus_factor
#print axioms K3.CoverProof.separation_distance_ge_two
#print axioms K3.CoverProof.bridge_interior_notMem
#print axioms K3.CoverProof.bridge_no_edge_left
#print axioms K3.CoverProof.bridge_no_edge_right
#print axioms K3.CoverProof.distance_add_one_le_tree
#print axioms K3.CoverProof.tree_leaf_ne
#print axioms K3.CoverProof.tree_erase_leaf
#print axioms K3.CoverProof.parity_backbone
#print axioms K3.CoverProof.half_backbone
#print axioms K3.CoverProof.separation_bound

-- Round 2 component-count and exchange helpers.
#print axioms K3.CoverProof.isComponent_univ_iff
#print axioms K3.CoverProof.oddComponents_eq_finset
#print axioms K3.CoverProof.oddComponents_embedding
#print axioms K3.CoverProof.oddComponents_deleteVerts
#print axioms K3.CoverProof.isComponent_eq_of_mem
#print axioms K3.CoverProof.isolated_isComponent
#print axioms K3.CoverProof.components_insert_partition
#print axioms K3.CoverProof.merged_component_has_neighbor
#print axioms K3.CoverProof.odd_components_card_iff
#print axioms K3.CoverProof.odd_components_insert_le
#print axioms K3.CoverProof.component_mem_of_reachable
#print axioms K3.CoverProof.neighbor_components_le_two
#print axioms K3.CoverProof.neighbor_components_le_one
#print axioms K3.CoverProof.gadgetDeficiency_erase
#print axioms K3.CoverProof.gadget_restore_slot
#print axioms K3.CoverProof.gadget_restore_S_port
#print axioms K3.CoverProof.gadget_restore_port
#print axioms K3.CoverProof.residualBlock_injective
#print axioms K3.CoverProof.residualBlock_ne_singleton
#print axioms K3.CoverProof.canonicalCut_odd_component_iff
