/- The counting route of sec_tools, sec_components, sec_cover.
Only Xi < 2k is needed, so the floor-valued bound B(k) is not introduced. -/
import K3.TutteTwoFactor

namespace K3.CoverProof
open SimpleGraph
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite sets avoid indexing duplicate pieces. ConnectedOn implies nonempty. -/
def Pieces (G : SimpleGraph V) (S : Finset V) (P : Finset (Finset V)) : Prop :=
  (∀ C ∈ P, Disjoint C S ∧ ConnectedOn G C) ∧
  ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Anticomplete G C D

def xi (G : SimpleGraph V) (k : ℕ) (S : Finset V) (P : Finset (Finset V)) : ℤ :=
  (∑ C ∈ P, (min (boundary G C ∩ S).card k : ℤ)) - (k : ℤ) * S.card

def iota (k : ℕ) : ℕ := (k + 1) / 2 + 1

/-- The support D(s) in tools-saturated. -/
def pieceSupport (G : SimpleGraph V) (P : Finset (Finset V)) (s : V) :=
  P.filter fun C => s ∈ boundary G C

def saturatedVertices (G : SimpleGraph V) (k : ℕ) (S : Finset V)
    (P : Finset (Finset V)) := S.filter fun s => (pieceSupport G P s).card = k + 1

/-- First incidence count: count (s,C) in either order. -/
theorem piece_incidence_count (G : SimpleGraph V) (S : Finset V)
    (P : Finset (Finset V)) :
    (∑ C ∈ P, ((boundary G C ∩ S).card : ℤ)) =
      ∑ s ∈ S, ((pieceSupport G P s).card : ℤ) := by
  have he (C : Finset V) : boundary G C ∩ S = S.filter (· ∈ boundary G C) := by
    ext s
    simp [and_comm]
  simp only [he, pieceSupport, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_comm

/-- Second incidence count: restrict the columns to D(u). -/
theorem piece_overlap_count (G : SimpleGraph V) (A : Finset V)
    (P : Finset (Finset V)) (u : V) :
    (∑ v ∈ A, (((pieceSupport G P u ∩ pieceSupport G P v).card) : ℤ)) =
      ∑ C ∈ pieceSupport G P u, ((boundary G C ∩ A).card : ℤ) := by
  have he (v : V) : pieceSupport G P u ∩ pieceSupport G P v =
      pieceSupport G (pieceSupport G P u) v := by
    ext C
    simp [pieceSupport, and_left_comm, and_comm]
  simp_rw [he]
  exact (piece_incidence_count G A (pieceSupport G P u)).symm

/-- Equation comp-d, including the explicit nonsaturated deficit. -/
theorem piece_deficit_identity (G : SimpleGraph V) (k : ℕ) (S : Finset V)
    (P : Finset (Finset V)) :
    xi G k S P +
      (∑ C ∈ P, ((boundary G C ∩ S).card - min (boundary G C ∩ S).card k : ℤ)) +
      (∑ s ∈ S \ saturatedVertices G k S P,
        ((k : ℤ) - (pieceSupport G P s).card)) =
      (saturatedVertices G k S P).card := by
  have hs : saturatedVertices G k S P ⊆ S := Finset.filter_subset _ _
  have hsplit := Finset.sum_sdiff hs (f := fun s => (k : ℤ) - (pieceSupport G P s).card)
  have hsat : (∑ s ∈ saturatedVertices G k S P,
      ((k : ℤ) - (pieceSupport G P s).card)) = -(saturatedVertices G k S P).card := by
    trans ∑ _s ∈ saturatedVertices G k S P, (-1 : ℤ)
    · apply Finset.sum_congr rfl
      intro s hs
      rw [(Finset.mem_filter.mp hs).2]
      push_cast
      ring
    · simp
  rw [hsat] at hsplit
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsplit ⊢
  have hi := piece_incidence_count G S P
  unfold xi
  simp only [Nat.cast_min]
  nlinarith

/-- The arithmetic conclusion of comp-chain, valid without the graph notation. -/
theorem counting_chain_bound (k a I X : ℤ) (hI : 1 ≤ I) (hXa : X ≤ a)
    (hchain : 1 ≤ a → (a - 1) * (I - 1) ≤ k * k - X) :
    X * I ≤ k * k + I - 1 := by
  by_cases hX : 1 ≤ X
  · have ha : 1 ≤ a := hX.trans hXa
    have hm := mul_le_mul_of_nonneg_right (show X - 1 ≤ a - 1 by omega)
      (show 0 ≤ I - 1 by omega)
    have hc := hchain ha
    nlinarith
  · have hm := mul_nonpos_of_nonpos_of_nonneg (show X ≤ 0 by omega) (by omega : 0 ≤ I)
    nlinarith [sq_nonneg k]

/-- Avoids separate even/odd floor calculations for B(k). -/
theorem counting_bound_lt_twice (k : ℕ) (hk : 1 ≤ k) (X : ℤ)
    (h : X * (iota k : ℤ) ≤ (k : ℤ) * k + iota k - 1) : X < 2 * k := by
  have hi : 2 ≤ iota k := by unfold iota; omega
  have hi' : k + 2 ≤ 2 * iota k := by unfold iota; omega
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hiZ : (2 : ℤ) ≤ iota k := by exact_mod_cast hi
  have hiZ' : (k : ℤ) + 2 ≤ 2 * iota k := by exact_mod_cast hi'
  by_contra hn
  have hx : 2 * (k : ℤ) ≤ X := by omega
  have hm := mul_le_mul_of_nonneg_right hx (show 0 ≤ (iota k : ℤ) by omega)
  have hm' := mul_nonneg (show 0 ≤ (k : ℤ) - 1 by omega)
    (show 0 ≤ 2 * (iota k : ℤ) - k - 2 by omega)
  nlinarith

/-- Build an induced star by successively inserting its leaves. -/
theorem independent_neighbors_tree (G : SimpleGraph V) (v : V) (A : Finset V)
    (hi : Independent G A) (ha : ∀ a ∈ A, G.Adj v a) : TreeOn G (insert v A) := by
  induction A using Finset.induction_on with
  | empty =>
    change (G.induce (↑(insert v ∅ : Finset V) : Set V)).IsTree
    have heq : (↑(insert v ∅ : Finset V) : Set V) = {v} := by simp
    rw [heq]
    let : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
    let : Subsingleton ↥({v} : Set V) := ⟨by
      intro a b
      apply Subtype.ext
      exact (Set.mem_singleton_iff.mp a.property).trans (Set.mem_singleton_iff.mp b.property).symm⟩
    exact IsTree.of_subsingleton
  | @insert a A hnot ih =>
    have hsub : A ⊆ insert a A := Finset.subset_insert _ _
    have hT := ih (fun x hx y hy => hi x (hsub hx) y (hsub hy))
      (fun x hx => ha x (hsub hx))
    have hva := ha a (Finset.mem_insert_self _ _)
    have hanot : a ∉ insert v A := by simp [hnot, hva.ne.symm]
    have hout := hT.induce_insert_of_unique_adj hanot (Finset.mem_insert_self v A) hva.symm
      (by
        intro b hb hab
        rcases Finset.mem_insert.mp hb with rfl | hb
        · rfl
        · exact (hi a (Finset.mem_insert_self _ _) b (hsub hb) hab).elim)
    change TreeOn G (insert v (insert a A))
    rw [Finset.insert_comm v a]
    exact hout

/-- The star obstruction, with no connectivity hypothesis. -/
theorem independent_neighbors_bound (G : SimpleGraph V) (k : ℕ)
    (ht : largestInducedTreeSize G ≤ k + 2) (v : V) (A : Finset V)
    (hi : Independent G A) (ha : ∀ a ∈ A, G.Adj v a) : A.card ≤ k + 1 := by
  have hv : v ∉ A := fun h => G.irrefl (ha v h)
  have hb := card_le_largestInducedTreeSize (independent_neighbors_tree G v A hi ha)
  rw [Finset.card_insert_of_notMem hv] at hb
  omega

/-- Tools-leaves(b), in the finite-set representation used for the stars. -/
theorem tree_attach_independent (G : SimpleGraph V) (B L : Finset V)
    (hB : TreeOn G B) (hL : Independent G L) (hd : Disjoint B L)
    (ha : ∀ x ∈ L, ∃ b ∈ B, G.Adj x b ∧ ∀ c ∈ B, G.Adj x c → c = b) :
    TreeOn G (B ∪ L) := by
  induction L using Finset.induction_on with
  | empty => simpa using hB
  | @insert x L hx ih =>
    have hsub : L ⊆ insert x L := Finset.subset_insert _ _
    have ht := ih (fun a ha b hb => hL a (hsub ha) b (hsub hb))
      (Finset.disjoint_of_subset_right hsub hd) (fun a hmem => ha a (hsub hmem))
    obtain ⟨b, hb, hxb, huniq⟩ := ha x (Finset.mem_insert_self _ _)
    have hxB : x ∉ B := fun h => Finset.disjoint_left.mp hd h (Finset.mem_insert_self _ _)
    have hnew := ht.induce_insert_of_unique_adj (show x ∉ B ∪ L by simp [hxB, hx])
      (Finset.mem_union_left L hb) hxb (by
        intro c hc hxc
        rcases Finset.mem_union.mp hc with hc | hc
        · exact huniq c hc hxc
        · exact (hL x (Finset.mem_insert_self _ _) c (hsub hc) hxc).elim)
    have he : B ∪ insert x L = insert x (B ∪ L) := by ext z; simp
    rw [he]
    exact hnew

/-- Tools-stars(ii): attach the exclusive leaves to the edge of centres. -/
theorem double_star_bound (G : SimpleGraph V) (u v : V) (X Y : Finset V)
    (huv : G.Adj u v) (hi : Independent G (X ∪ Y))
    (hx : ∀ x ∈ X, G.Adj u x ∧ ¬ G.Adj v x ∧ x ≠ v)
    (hy : ∀ y ∈ Y, G.Adj v y ∧ ¬ G.Adj u y ∧ y ≠ u) :
    X.card + Y.card + 2 ≤ largestInducedTreeSize G := by
  have hd : Disjoint X Y := Finset.disjoint_left.mpr fun x hX hY => (hx x hX).2.1 (hy x hY).1
  have hu : u ∉ X ∪ Y := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact G.irrefl (hx u h).1
    · exact (hy u h).2.2 rfl
  have hv : v ∉ X ∪ Y := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (hx v h).2.2 rfl
    · exact G.irrefl (hy v h).1
  have hb : TreeOn G {u, v} := by
    simpa using independent_neighbors_tree G u {v}
      (by intro a ha b hb; simp only [Finset.mem_singleton] at ha hb; subst a; subst b; exact G.irrefl)
      (by simpa using huv)
  have ht := tree_attach_independent G {u,v} (X ∪ Y) hb hi
    (by simpa [Finset.disjoint_left] using And.intro hu hv) (by
      intro x hm
      rcases Finset.mem_union.mp hm with hm | hm
      · refine ⟨u, by simp, (hx x hm).1.symm, ?_⟩
        intro c hc hac
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · rfl
        · exact ((hx x hm).2.1 hac.symm).elim
      · refine ⟨v, by simp, (hy x hm).1.symm, ?_⟩
        intro c hc hac
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact ((hy x hm).2.1 hac.symm).elim
        · rfl)
  have hcard := card_le_largestInducedTreeSize ht
  have he : ({u,v} : Finset V) ∪ (X ∪ Y) = insert u (insert v (X ∪ Y)) := by ext z; simp
  rw [he, Finset.card_insert_of_notMem (by simp [hu, huv.ne]),
    Finset.card_insert_of_notMem hv, Finset.card_union_of_disjoint hd] at hcard
  omega

/-- Tools-stars(iii): attach the exclusive leaves to the path through a common neighbour. -/
theorem joined_star_bound (G : SimpleGraph V) (u v w : V) (X Y : Finset V)
    (hne : u ≠ v) (huv : ¬ G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (hi : Independent G (insert w (X ∪ Y)))
    (hx : ∀ x ∈ X, G.Adj u x ∧ ¬ G.Adj v x ∧ x ≠ v)
    (hy : ∀ y ∈ Y, G.Adj v y ∧ ¬ G.Adj u y ∧ y ≠ u) :
    X.card + Y.card + 3 ≤ largestInducedTreeSize G := by
  have hd : Disjoint X Y := Finset.disjoint_left.mpr fun x hX hY => (hx x hX).2.1 (hy x hY).1
  have hu : u ∉ X ∪ Y := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact G.irrefl (hx u h).1
    · exact (hy u h).2.2 rfl
  have hv : v ∉ X ∪ Y := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (hx v h).2.2 rfl
    · exact G.irrefl (hy v h).1
  have hw : w ∉ X ∪ Y := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (hx w h).2.1 hvw
    · exact (hy w h).2.1 huw
  have hb : TreeOn G {w,u,v} := by
    apply independent_neighbors_tree G w {u,v}
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.irrefl hab
      · exact huv hab
      · exact huv hab.symm
      · exact G.irrefl hab
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact huw.symm
      · exact hvw.symm
  have ht := tree_attach_independent G {w,u,v} (X ∪ Y) hb
    (fun a ha b hb => hi a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
    (by simpa [Finset.disjoint_left] using And.intro hw (And.intro hu hv)) (by
      intro x hm
      have hxw : ¬ G.Adj x w := hi x (Finset.mem_insert_of_mem hm) w (Finset.mem_insert_self _ _)
      rcases Finset.mem_union.mp hm with hm | hm
      · refine ⟨u, by simp, (hx x hm).1.symm, ?_⟩
        intro c hc hac
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact (hxw hac).elim
        · rfl
        · exact ((hx x hm).2.1 hac.symm).elim
      · refine ⟨v, by simp, (hy x hm).1.symm, ?_⟩
        intro c hc hac
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact (hxw hac).elim
        · exact ((hy x hm).2.1 hac.symm).elim
        · rfl)
  have hcard := card_le_largestInducedTreeSize ht
  have he : ({w,u,v} : Finset V) ∪ (X ∪ Y) = insert w (insert u (insert v (X ∪ Y))) := by ext z; simp
  rw [he, Finset.card_insert_of_notMem (by simp [hw, huw.ne.symm, hvw.ne.symm]),
    Finset.card_insert_of_notMem (by simp [hu, hne]),
    Finset.card_insert_of_notMem hv, Finset.card_union_of_disjoint hd] at hcard
  omega

/-- Tools-cohesion for two full saturated stars. -/
theorem saturated_stars_cohesion (G : SimpleGraph V) (hc : G.Connected)
    (k : ℕ) (hk : 1 ≤ k) (ht : largestInducedTreeSize G ≤ k + 2)
    (u v : V) (hne : u ≠ v) (X Y : Finset V)
    (hX : X.card = k + 1) (hY : Y.card = k + 1)
    (hi : Independent G (X ∪ Y))
    (hx : ∀ x ∈ X, G.Adj u x ∧ ¬ G.Adj v x ∧ x ≠ v)
    (hy : ∀ y ∈ Y, G.Adj v y ∧ ¬ G.Adj u y ∧ y ≠ u) : False := by
  by_cases huv : G.Adj u v
  · have := double_star_bound G u v X Y huv hi hx hy
    omega
  have hd : Disjoint X Y := Finset.disjoint_left.mpr fun x hX hY => (hx x hX).2.1 (hy x hY).1
  have hux : u ∉ X := fun h => G.irrefl (hx u h).1
  have hvy : v ∉ Y := fun h => G.irrefl (hy v h).1
  have huy : u ∉ Y := fun h => (hy u h).2.2 rfl
  have hvx : v ∉ X := fun h => (hx v h).2.2 rfl
  have hA := independent_neighbors_tree G u X
    (fun a ha b hb => hi a (Finset.mem_union_left Y ha) b (Finset.mem_union_left Y hb))
    (fun a ha => (hx a ha).1)
  have hB := independent_neighbors_tree G v Y
    (fun a ha b hb => hi a (Finset.mem_union_right X ha) b (Finset.mem_union_right X hb))
    (fun a ha => (hy a ha).1)
  have hab : Anticomplete G (insert u X) (insert v Y) := by
    refine ⟨by simp [Finset.disjoint_insert_left, Finset.disjoint_insert_right, hd, hne.symm, huy, hvx], ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
    · exact huv hab
    · exact (hy b hb).2.1 hab
    · exact (hx a ha).2.1 hab.symm
    · exact hi a (Finset.mem_union_left Y ha) b (Finset.mem_union_right X hb) hab
  obtain ⟨⟨a,b⟩, hm, hmin⟩ := Finset.exists_min_image
    ((insert u X).product (insert v Y)) (fun p => G.dist p.1 p.2)
    ⟨(u,v), by simp⟩
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
  have hdist : ∃ x ∈ insert u X, ∃ y ∈ insert v Y, G.dist x y = G.dist a b := ⟨a,ha,b,hb,rfl⟩
  have hminimal : ∀ x ∈ insert u X, ∀ y ∈ insert v Y, G.dist a b ≤ G.dist x y :=
    fun x hx y hy => hmin (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
  have hell := separation_distance_ge_two G hc _ _ hab _ hdist
  have hbound := separation_bound G hc _ _ hA hB hab _ hdist hminimal
  rw [Finset.card_insert_of_notMem hux, Finset.card_insert_of_notMem hvy, hX, hY] at hbound
  omega

/-- Representatives of distinct pieces are distinct and independent. -/
theorem piece_representatives (G : SimpleGraph V) (S : Finset V)
    (P Q : Finset (Finset V)) (hP : Pieces G S P) (hQ : Q ⊆ P)
    (f : Finset V → V) (hf : ∀ C ∈ Q, f C ∈ C) :
    (Q.image f).card = Q.card ∧ Independent G (Q.image f) := by
  have hinj : Set.InjOn f Q := by
    intro C hC D hD he
    by_contra hn
    exact Finset.disjoint_left.mp (hP.2 C (hQ hC) D (hQ hD) hn).1
      (hf C hC) (he.symm ▸ hf D hD)
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  intro x hx y hy hxy
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hy
  by_cases he : C = D
  · subst D
    exact G.irrefl hxy
  · exact (hP.2 C (hQ hC) D (hQ hD) he).2 _ (hf C hC) _ (hf D hD) hxy

/-- Choose one neighbour from each incident piece (tools-saturated(a)). -/
theorem piece_support_bound (G : SimpleGraph V) (k : ℕ)
    (ht : largestInducedTreeSize G ≤ k + 2) (S : Finset V)
    (P : Finset (Finset V)) (hP : Pieces G S P) (s : V) :
    (pieceSupport G P s).card ≤ k + 1 := by
  let Q := pieceSupport G P s
  have hex : ∀ C ∈ Q, ∃ x ∈ C, G.Adj s x := by
    intro C hC
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hC).2).2.2
  let f : Finset V → V := fun C => if h : C ∈ Q then (hex C h).choose else s
  have hf : ∀ C ∈ Q, f C ∈ C ∧ G.Adj s (f C) := by
    intro C hC
    simpa only [f, dif_pos hC] using (hex C hC).choose_spec
  obtain ⟨hcard, hi⟩ := piece_representatives G S P Q hP
    (Finset.filter_subset _ _) f (fun C hC => (hf C hC).1)
  rw [← hcard]
  apply independent_neighbors_bound G k ht s _ hi
  intro a ha
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp ha
  exact (hf C hC).2

/-- A proper, nonempty mask in a connected piece has a crossing edge. -/
theorem piece_mask_crossing (G : SimpleGraph V) (C : Finset V)
    (hc : ConnectedOn G C) (s : V) (hne : (mask G C s).Nonempty)
    (hproper : ¬ ∀ y ∈ C, G.Adj s y) :
    ∃ x ∈ C, ∃ y ∈ C, G.Adj s x ∧ G.Adj x y ∧ ¬ G.Adj s y := by
  by_contra hn
  push Not at hn
  have hsub : C ⊆ mask G C s := by
    apply connected_subset_closed hc
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).1, hx⟩⟩
    · intro x hx y hy hxy
      obtain ⟨hxC, hsx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hy, hn x hxC y hy hsx hxy⟩
  exact hproper (fun y hy => (Finset.mem_filter.mp (hsub hy)).2)

/-- Tools-saturated(b): otherwise a crossing edge extends a maximum star. -/
theorem saturated_complete (G : SimpleGraph V) (k : ℕ)
    (ht : largestInducedTreeSize G ≤ k + 2) (S : Finset V)
    (P : Finset (Finset V)) (hP : Pieces G S P) (s : V)
    (hs : s ∈ saturatedVertices G k S P) (C : Finset V)
    (hC : C ∈ pieceSupport G P s) : ∀ y ∈ C, G.Adj s y := by
  have hsS := (Finset.mem_filter.mp hs).1
  have hsCard := (Finset.mem_filter.mp hs).2
  have hCP := (Finset.mem_filter.mp hC).1
  have hseen := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).2).2.2
  by_contra hn
  have hmask : (mask G C s).Nonempty := by
    obtain ⟨x, hx, ha⟩ := hseen
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, ha⟩⟩
  obtain ⟨x, hx, y, hy, hsx, hxy, hnsy⟩ :=
    piece_mask_crossing G C (hP.1 C hCP).2 s hmask hn
  let Q := pieceSupport G P s
  have hex : ∀ D ∈ Q, ∃ z ∈ D, G.Adj s z := by
    intro D hD
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hD).2).2.2
  let f : Finset V → V := fun D =>
    if D = C then x else if h : D ∈ Q then (hex D h).choose else s
  have hf : ∀ D ∈ Q, f D ∈ D ∧ G.Adj s (f D) := by
    intro D hD
    by_cases he : D = C
    · subst D
      simpa [f] using And.intro hx hsx
    · simpa [f, he, hD] using (hex D hD).choose_spec
  have hfC : f C = x := by simp [f]
  let A := Q.image f
  obtain ⟨hcard, hi⟩ := piece_representatives G S P Q hP
    (Finset.filter_subset _ _) f (fun D hD => (hf D hD).1)
  have ha : ∀ a ∈ A, G.Adj s a := by
    intro a ha
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp ha
    exact (hf D hD).2
  have hsA : s ∉ A := fun h => G.irrefl (ha s h)
  have hyA : y ∉ A := fun h => hnsy (ha y h)
  have hys : y ≠ s := by
    intro he
    exact Finset.disjoint_left.mp (hP.1 C hCP).1 hy (he ▸ hsS)
  have hxA : x ∈ A := by
    exact Finset.mem_image.mpr ⟨C, hC, hfC⟩
  have htree := independent_neighbors_tree G s A hi ha
  have hbig := htree.induce_insert_of_unique_adj
    (show y ∉ insert s A by simp [hys, hyA])
    (Finset.mem_insert_of_mem hxA) hxy.symm (by
      intro z hz hyz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (hnsy hyz.symm).elim
      · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hz
        by_cases he : D = C
        · subst D
          exact hfC
        · exact ((hP.2 C hCP D (Finset.mem_filter.mp hD).1 (Ne.symm he)).2
            y hy (f D) (hf D hD).1 hyz).elim)
  have hb := card_le_largestInducedTreeSize hbig
  rw [Finset.card_insert_of_notMem (show y ∉ insert s A by simp [hys, hyA]),
    Finset.card_insert_of_notMem hsA] at hb
  change (Q.image f).card = Q.card at hcard
  change Q.card = k + 1 at hsCard
  dsimp [A] at hb
  omega

/-- Nonnegative errors in comp-d give the total slack budget. -/
theorem piece_slack_budget (G : SimpleGraph V) (k : ℕ)
    (ht : largestInducedTreeSize G ≤ k + 2) (S : Finset V)
    (P : Finset (Finset V)) (hP : Pieces G S P) :
    0 ≤ (∑ C ∈ P, ((boundary G C ∩ S).card - min (boundary G C ∩ S).card k : ℤ)) ∧
    (∑ C ∈ P, ((boundary G C ∩ S).card - min (boundary G C ∩ S).card k : ℤ)) ≤
      (saturatedVertices G k S P).card - xi G k S P := by
  have hd := piece_deficit_identity G k S P
  have hn : 0 ≤ ∑ s ∈ S \ saturatedVertices G k S P,
      ((k : ℤ) - (pieceSupport G P s).card) := by
    apply Finset.sum_nonneg
    intro s hs
    obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hs
    have hb := piece_support_bound G k ht S P hP s
    have hne : (pieceSupport G P s).card ≠ k + 1 := by
      intro he
      exact hn (Finset.mem_filter.mpr ⟨hs, he⟩)
    omega
  refine ⟨Finset.sum_nonneg (fun C _ => ?_), by omega⟩
  have := min_le_left (boundary G C ∩ S).card k
  omega

/-- Comp-e and comp-f after the saturated-support geometry has been supplied.
Both double counts are independent of the geometric proof of cohesion. -/
theorem piece_chain_of_overlap (G : SimpleGraph V) (k : ℕ)
    (ht : largestInducedTreeSize G ≤ k + 2) (S : Finset V)
    (P : Finset (Finset V)) (hP : Pieces G S P)
    (hoverlap : ∀ u ∈ saturatedVertices G k S P,
      ∀ v ∈ saturatedVertices G k S P, u ≠ v →
        iota k ≤ (pieceSupport G P u ∩ pieceSupport G P v).card) :
    xi G k S P ≤ (saturatedVertices G k S P).card ∧
      (1 ≤ (saturatedVertices G k S P).card →
        ((saturatedVertices G k S P).card - 1 : ℤ) * ((iota k : ℤ) - 1) ≤
          (k : ℤ) * k - xi G k S P) := by
  let A := saturatedVertices G k S P
  let σ := fun C : Finset V => ((boundary G C ∩ S).card - min (boundary G C ∩ S).card k : ℤ)
  have hσ : ∀ C, 0 ≤ σ C := by
    intro C
    dsimp [σ]
    have := min_le_left (boundary G C ∩ S).card k
    omega
  obtain ⟨hzero, hbudget⟩ := piece_slack_budget G k ht S P hP
  refine ⟨by omega, ?_⟩
  intro ha
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < A.card by dsimp [A]; omega)
  have huD : (pieceSupport G P u).card = k + 1 := (Finset.mem_filter.mp hu).2
  have hlower : (k + 1 : ℤ) + ((A.card : ℤ) - 1) * iota k ≤
      ∑ v ∈ A, ((pieceSupport G P u ∩ pieceSupport G P v).card : ℤ) := by
    rw [← Finset.sum_erase_add _ _ hu]
    simp only [Finset.inter_self, huD, Nat.cast_add, Nat.cast_one]
    have hm : ∑ v ∈ A.erase u, (iota k : ℤ) ≤
        ∑ v ∈ A.erase u, ((pieceSupport G P u ∩ pieceSupport G P v).card : ℤ) := by
      apply Finset.sum_le_sum
      intro v hv
      exact_mod_cast hoverlap u hu v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1.symm
    simp only [Finset.sum_const, nsmul_eq_mul] at hm
    have hcard := Finset.card_erase_add_one hu
    have hcast : ((A.erase u).card : ℤ) = (A.card : ℤ) - 1 := by omega
    rw [hcast] at hm
    linarith
  rw [piece_overlap_count] at hlower
  have hupper : (∑ C ∈ pieceSupport G P u, ((boundary G C ∩ A).card : ℤ)) ≤
      (k : ℤ) * (k + 1) + ∑ C ∈ P, σ C := by
    calc
      _ ≤ ∑ C ∈ pieceSupport G P u, ((k : ℤ) + σ C) := by
        apply Finset.sum_le_sum
        intro C hC
        have hsub : boundary G C ∩ A ⊆ boundary G C ∩ S :=
          Finset.inter_subset_inter_left (Finset.filter_subset _ _)
        have hc := Finset.card_le_card hsub
        have hm := min_le_right (boundary G C ∩ S).card k
        dsimp [σ]
        omega
      _ = (k : ℤ) * (k + 1) + ∑ C ∈ pieceSupport G P u, σ C := by
        rw [Finset.sum_add_distrib]
        simp [huD, mul_comm]
      _ ≤ _ := by
        have hsum : (∑ C ∈ pieceSupport G P u, σ C) ≤ ∑ C ∈ P, σ C :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun C _ _ => hσ C)
        linarith
  change (∑ C ∈ P, σ C) ≤ (A.card : ℤ) - xi G k S P at hbudget
  dsimp [A] at hlower hbudget
  nlinarith

/-- Tools-saturated(c). The geometric step uses double/joined stars
and, for disjoint supports, separation of the two induced stars. -/
theorem saturated_overlap (G : SimpleGraph V) (hc : G.Connected)
    (k : ℕ) (hk : 1 ≤ k) (ht : largestInducedTreeSize G ≤ k + 2)
    (S : Finset V) (P : Finset (Finset V)) (hP : Pieces G S P)
    (u : V) (hu : u ∈ saturatedVertices G k S P)
    (v : V) (hv : v ∈ saturatedVertices G k S P) (hne : u ≠ v) :
    iota k ≤ (pieceSupport G P u ∩ pieceSupport G P v).card := by
  have hex : ∀ C ∈ P, ∃ x, x ∈ C := by
    intro C hC
    obtain ⟨x⟩ := (hP.1 C hC).2.nonempty
    exact ⟨x.val, x.property⟩
  let f : Finset V → V := fun C => if h : C ∈ P then (hex C h).choose else u
  have hf : ∀ C ∈ P, f C ∈ C := by
    intro C hC
    simpa [f, hC] using (hex C hC).choose_spec
  have hrep (Q : Finset (Finset V)) (hQ : Q ⊆ P) :=
    piece_representatives G S P Q hP hQ f (fun C hC => hf C (hQ hC))
  have hns (s : V) (hs : s ∈ S) (C : Finset V) (hC : C ∈ P) : f C ≠ s := by
    intro he
    exact Finset.disjoint_left.mp (hP.1 C hC).1 (hf C hC) (he ▸ hs)
  have hadj (s : V) (hs : s ∈ saturatedVertices G k S P)
      (C : Finset V) (hC : C ∈ P) : G.Adj s (f C) ↔ C ∈ pieceSupport G P s := by
    constructor
    · intro h
      exact Finset.mem_filter.mpr ⟨hC, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (fun hc => Finset.disjoint_left.mp (hP.1 C hC).1 hc (Finset.mem_filter.mp hs).1),
        f C, hf C hC, h⟩⟩
    · intro h
      exact saturated_complete G k ht S P hP s hs C h (f C) (hf C hC)
  let A := pieceSupport G P u
  let B := pieceSupport G P v
  have hAP : A ⊆ P := Finset.filter_subset _ _
  have hBP : B ⊆ P := Finset.filter_subset _ _
  have hAc : A.card = k + 1 := (Finset.mem_filter.mp hu).2
  have hBc : B.card = k + 1 := (Finset.mem_filter.mp hv).2
  have hnon : (A ∩ B).Nonempty := by
    by_contra hn
    have hd : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    have hI : Independent G (A.image f ∪ B.image f) := by
      rw [← Finset.image_union]
      exact (hrep (A ∪ B) (Finset.union_subset hAP hBP)).2
    apply saturated_stars_cohesion G hc k hk ht u v hne (A.image f) (B.image f)
      ((hrep A hAP).1.trans hAc) ((hrep B hBP).1.trans hBc) hI
    · intro x hx
      obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hadj u hu C (hAP hC)).2 hC,
        (fun h => Finset.disjoint_left.mp hd hC ((hadj v hv C (hAP hC)).1 h)),
        hns v (Finset.mem_filter.mp hv).1 C (hAP hC)⟩
    · intro x hx
      obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hadj v hv C (hBP hC)).2 hC,
        (fun h => Finset.disjoint_left.mp hd ((hadj u hu C (hBP hC)).1 h) hC),
        hns u (Finset.mem_filter.mp hu).1 C (hBP hC)⟩
  let X := (A \ B).image f
  let Y := (B \ A).image f
  have hXP : A \ B ⊆ P := (Finset.sdiff_subset).trans hAP
  have hYP : B \ A ⊆ P := (Finset.sdiff_subset).trans hBP
  have hXc : X.card = (A \ B).card := (hrep _ hXP).1
  have hYc : Y.card = (B \ A).card := (hrep _ hYP).1
  have hx : ∀ x ∈ X, G.Adj u x ∧ ¬ G.Adj v x ∧ x ≠ v := by
    intro x hx
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hCA,hCB⟩ := Finset.mem_sdiff.mp hC
    exact ⟨(hadj u hu C (hAP hCA)).2 hCA,
      (fun h => hCB ((hadj v hv C (hAP hCA)).1 h)),
      hns v (Finset.mem_filter.mp hv).1 C (hAP hCA)⟩
  have hy : ∀ y ∈ Y, G.Adj v y ∧ ¬ G.Adj u y ∧ y ≠ u := by
    intro x hx
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hCB,hCA⟩ := Finset.mem_sdiff.mp hC
    exact ⟨(hadj v hv C (hBP hCB)).2 hCB,
      (fun h => hCA ((hadj u hu C (hBP hCB)).1 h)),
      hns u (Finset.mem_filter.mp hu).1 C (hBP hCB)⟩
  have hi : Independent G (X ∪ Y) := by
    rw [show X ∪ Y = ((A \ B) ∪ (B \ A)).image f by simp [X,Y, Finset.image_union]]
    exact (hrep _ (Finset.union_subset hXP hYP)).2
  have hbound : X.card + Y.card ≤ k := by
    by_cases huv : G.Adj u v
    · have := double_star_bound G u v X Y huv hi hx hy
      omega
    · obtain ⟨C,hC⟩ := hnon
      obtain ⟨hCA,hCB⟩ := Finset.mem_inter.mp hC
      have hi' : Independent G (insert (f C) (X ∪ Y)) := by
        have he : insert (f C) (X ∪ Y) = (insert C ((A \ B) ∪ (B \ A))).image f := by simp [X,Y, Finset.image_union]
        rw [he]
        exact (hrep _ (Finset.insert_subset (hAP hCA) (Finset.union_subset hXP hYP))).2
      have := joined_star_bound G u v (f C) X Y hne huv
        ((hadj u hu C (hAP hCA)).2 hCA) ((hadj v hv C (hAP hCA)).2 hCB) hi' hx hy
      omega
  have ha := Finset.card_sdiff_add_card_inter A B
  have hb := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hb
  change iota k ≤ (A ∩ B).card
  unfold iota
  omega

/-- Tools-saturated plus comp-chain. Its proof needs stars, cohesion (separation),
and two incidence double counts. No minimum-degree assumption is used here. -/
theorem piece_counting_chain (G : SimpleGraph V) (hc : G.Connected)
    (k : ℕ) (hk : 1 ≤ k) (ht : largestInducedTreeSize G ≤ k + 2)
    (S : Finset V) (P : Finset (Finset V)) (hP : Pieces G S P) :
    ∃ a : ℤ, xi G k S P ≤ a ∧
      (1 ≤ a → (a - 1) * ((iota k : ℤ) - 1) ≤ (k : ℤ) * k - xi G k S P) := by
  obtain ⟨ha, hb⟩ := piece_chain_of_overlap G k ht S P hP
    (saturated_overlap G hc k hk ht S P hP)
  refine ⟨(saturatedVertices G k S P).card, ha, ?_⟩
  intro hn
  exact hb (by exact_mod_cast hn)

theorem piece_bound (G : SimpleGraph V) (hc : G.Connected)
    (k : ℕ) (hk : 1 ≤ k) (ht : largestInducedTreeSize G ≤ k + 2)
    (S : Finset V) (P : Finset (Finset V)) (hP : Pieces G S P) :
    xi G k S P < 2 * k := by
  obtain ⟨a, ha, hb⟩ := piece_counting_chain G hc k hk ht S P hP
  apply counting_bound_lt_twice k hk
  apply counting_chain_bound (k : ℤ) a (iota k) _ _ ha hb
  have : 1 ≤ iota k := by unfold iota; omega
  exact_mod_cast this

/-- A negative star barrier with T of minimum cardinality for its fixed S. -/
def MinimalStarBarrier (G : SimpleGraph V) (S T : Finset V) : Prop :=
  Disjoint S T ∧ deltaStar G S T < -2 ∧
    ∀ T', Disjoint S T' → T'.card < T.card → -2 ≤ deltaStar G S T'

theorem minimal_star_barrier_exists (G : SimpleGraph V) (S T : Finset V)
    (hst : Disjoint S T) (hbad : deltaStar G S T < -2) :
    ∃ T', MinimalStarBarrier G S T' := by
  let Q : ℕ → Prop := fun n => ∃ U : Finset V,
    U.card = n ∧ Disjoint S U ∧ deltaStar G S U < -2
  have hex : ∃ n, Q n := ⟨T.card, T, rfl, hst, hbad⟩
  obtain ⟨U, hU, hSU, hb⟩ := Nat.find_spec hex
  refine ⟨U, hSU, hb, ?_⟩
  intro T' hST' hlt
  by_contra hn
  have hQ : Q T'.card := ⟨T', rfl, hST', by omega⟩
  have := Nat.find_min' hex hQ
  omega

/-- The components merged with t when t is removed from the barrier. -/
def touchedComponents (G : SimpleGraph V) (S T : Finset V) (t : V) :=
  (residualComponents G S T).filter fun C => (mask G C t).Nonempty

def mergedComponent (G : SimpleGraph V) (S T : Finset V) (t : V) :=
  insert t ((touchedComponents G S T t).biUnion id)

def componentPenalty (n : ℕ) : ℤ := (if Odd n then 1 else 0) + (if n = 0 then 2 else 0)

/-- A root joined to every connected member makes their union connected. -/
theorem attached_union_connected (G : SimpleGraph V) (t : V)
    (Q : Finset (Finset V))
    (hc : ∀ C ∈ Q, ConnectedOn G C)
    (ha : ∀ C ∈ Q, (mask G C t).Nonempty) :
    ConnectedOn G (insert t (Q.biUnion id)) := by
  induction Q using Finset.induction_on with
  | empty => simpa [ConnectedOn] using (singleton_tree (G := G) t).connected
  | @insert C Q hn ih =>
    have hsub := Finset.subset_insert C Q
    have hq := ih (fun D hD => hc D (hsub hD)) (fun D hD => ha D (hsub hD))
    obtain ⟨x,hx⟩ := ha C (Finset.mem_insert_self _ _)
    obtain ⟨hxC,htx⟩ := Finset.mem_filter.mp hx
    have hh := connected_induce_union hq.preconnected
      (hc C (Finset.mem_insert_self _ _)).preconnected
      (show t ∈ (↑(insert t (Q.biUnion id)) : Set V) by simp) hxC htx
    have he : (↑(insert t (Q.biUnion id)) : Set V) ∪ (C : Set V) =
        (↑(insert t ((insert C Q).biUnion id)) : Set V) := by
      ext z
      simp [or_left_comm, or_comm]
    rw [he] at hh
    exact hh

/-- Cover-move: deleting t replaces exactly the touched components by their union with t. -/
theorem residualComponents_erase (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (t : V) (ht : t ∈ T) :
    residualComponents G S (T.erase t) =
      insert (mergedComponent G S T t)
        (residualComponents G S T \ touchedComponents G S T t) := by
  let U := Finset.univ \ (S ∪ T)
  let Q := touchedComponents G S T t
  let M := mergedComponent G S T t
  have htS : t ∉ S := fun h => Finset.disjoint_left.mp hST h ht
  have htU : t ∉ U := by simp [U,ht]
  have hU : Finset.univ \ (S ∪ T.erase t) = insert t U := by
    ext x
    by_cases he : x = t
    · subst x; simp [htS]
    · simp [U, he]
  have hsub (C : Finset V) (hC : C ∈ components G U) : C ⊆ U :=
    (Finset.mem_filter.mp hC).2.1
  have hMsub : M ⊆ insert t U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · obtain ⟨C,hC,hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_insert_of_mem (hsub C (Finset.mem_filter.mp hC).1 hx)
  have hMc : ConnectedOn G M := attached_union_connected G t Q
    (fun C hC => (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.2.1)
    (fun C hC => (Finset.mem_filter.mp hC).2)
  have hM : M ∈ components G (insert t U) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMsub, hMc, ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hy with he | hyU
    · subst y; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hx with he | hx
    · subst x
      obtain ⟨C,hC,hyC⟩ := component_cover U y hyU
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨C, Finset.mem_filter.mpr ⟨hC,y,Finset.mem_filter.mpr ⟨hyC,hxy⟩⟩,hyC⟩)
    · obtain ⟨C,hC,hxC⟩ := Finset.mem_biUnion.mp hx
      have hyC := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.2.2 x hxC y hyU hxy
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨C,hC,hyC⟩)
  have hold (C : Finset V) (hC : C ∈ components G U) (hn : C ∉ Q) :
      C ∈ components G (insert t U) := by
    obtain ⟨hs,hc,hcl⟩ := (Finset.mem_filter.mp hC).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hs.trans (Finset.subset_insert _ _),hc,?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (hn (Finset.mem_filter.mpr ⟨hC,x,Finset.mem_filter.mpr ⟨hx,hxy.symm⟩⟩)).elim
    · exact hcl x hx y hy hxy
  change components G (Finset.univ \ (S ∪ T.erase t)) = insert M (components G U \ Q)
  rw [hU]
  apply Finset.Subset.antisymm
  · intro C hC
    obtain ⟨x,hx⟩ := component_nonempty hC
    have hxU := (Finset.mem_filter.mp hC).2.1 hx
    have heq : ∀ D ∈ components G (insert t U), x ∈ D → C = D := by
      intro D hD hxD
      by_contra hn
      exact Finset.disjoint_left.mp ((components_partition G (insert t U)).2 hC hD hn) hx hxD
    rcases Finset.mem_insert.mp hxU with rfl | hxU
    · exact Finset.mem_insert.mpr (Or.inl (heq M hM (Finset.mem_insert_self _ _)))
    · obtain ⟨D,hD,hxD⟩ := component_cover U x hxU
      by_cases hDQ : D ∈ Q
      · exact Finset.mem_insert.mpr (Or.inl (heq M hM
          (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨D,hDQ,hxD⟩))))
      · have hCD := heq D (hold D hD hDQ) hxD
        subst C
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hD,hDQ⟩)
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact hM
    · exact hold C (Finset.mem_sdiff.mp hC).1 (Finset.mem_sdiff.mp hC).2

/-- Untouched residual components retain their contact count after erasing t. -/
theorem untouched_crossEdges_erase (G : SimpleGraph V) (S T C : Finset V) (t : V)
    (hC : C ∈ residualComponents G S T) (hn : C ∉ touchedComponents G S T t) :
    crossEdges G C (T.erase t) = crossEdges G C T := by
  unfold crossEdges
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
  constructor
  · tauto
  · rintro ⟨⟨hx,hy⟩,hxy⟩
    refine ⟨⟨hx,?_,hy⟩,hxy⟩
    intro he
    apply hn
    exact Finset.mem_filter.mpr ⟨hC,e.1,Finset.mem_filter.mpr ⟨hx,he ▸ hxy.symm⟩⟩

/-- Express the odd and zero component counts as one penalty sum. -/
theorem componentPenalty_sum (G : SimpleGraph V) (S T : Finset V) :
    (∑ C ∈ residualComponents G S T, componentPenalty (crossEdges G C T)) =
      (oddCount G S T : ℤ) + 2 * zeroCount G S T := by
  simp only [componentPenalty, oddCount, zeroCount, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_add_distrib,
    Finset.mul_sum, mul_ite, mul_one, mul_zero]

/-- Equation cover-move for theta=2. This is the residual-component
replacement calculation, before using minimality. -/
theorem barrier_deletion_identity (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (t : V) (ht : t ∈ T) :
    deltaStar G S (T.erase t) = deltaStar G S T + 2 - degreeOutside G S t +
      ((touchedComponents G S T t).filter fun C => Odd (crossEdges G C T)).card -
      componentPenalty (crossEdges G (mergedComponent G S T t) (T.erase t)) := by
  let R := residualComponents G S T
  let Q := touchedComponents G S T t
  let M := mergedComponent G S T t
  have hQR : Q ⊆ R := Finset.filter_subset _ _
  have hnot : M ∉ R \ Q := by
    intro hm
    have hsub := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2.1
    have hout := hsub (show t ∈ M from Finset.mem_insert_self _ _)
    exact (Finset.mem_sdiff.mp hout).2 (Finset.mem_union_right S ht)
  have hpos : ∀ C ∈ Q, 0 < crossEdges G C T := by
    intro C hC
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hC).2
    obtain ⟨hx,hax⟩ := Finset.mem_filter.mp hx
    exact Finset.card_pos.mpr ⟨(x,t), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx,ht⟩, hax.symm⟩⟩
  have hsumQ : (∑ C ∈ Q, componentPenalty (crossEdges G C T)) =
      ((Q.filter fun C => Odd (crossEdges G C T)).card : ℤ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    apply Finset.sum_congr rfl
    intro C hC
    simp [componentPenalty, Nat.ne_of_gt (hpos C hC)]
  have hsumR := Finset.sum_sdiff hQR (f := fun C => componentPenalty (crossEdges G C T))
  have hnew : (∑ C ∈ residualComponents G S (T.erase t), componentPenalty (crossEdges G C (T.erase t))) =
      componentPenalty (crossEdges G M (T.erase t)) +
        ∑ C ∈ R \ Q, componentPenalty (crossEdges G C T) := by
    rw [residualComponents_erase G S T hST t ht, Finset.sum_insert hnot]
    congr 1
    apply Finset.sum_congr rfl
    intro C hC
    rw [untouched_crossEdges_erase G S T C t (Finset.mem_sdiff.mp hC).1 (Finset.mem_sdiff.mp hC).2]
  have hold := componentPenalty_sum G S T
  have hnew' := componentPenalty_sum G S (T.erase t)
  rw [hnew] at hnew'
  rw [hsumQ] at hsumR
  have hcard := Finset.card_erase_add_one ht
  have hdeg := Finset.sum_erase_add (M := ℤ) T (fun t => (degreeOutside G S t : ℤ)) ht
  unfold deltaStar delta
  change (∑ C ∈ R, componentPenalty (crossEdges G C T)) = _ at hold
  dsimp [Q,M,R] at hsumR hnew' hold
  omega

/-- Minimality gives the lower endpoint used in cover-move. -/
theorem minimal_barrier_erase (G : SimpleGraph V) (S T : Finset V)
    (hb : MinimalStarBarrier G S T) (t : V) (ht : t ∈ T) :
    -2 ≤ deltaStar G S (T.erase t) := by
  exact hb.2.2 _ (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hb.1)
    (Finset.card_erase_lt_of_mem ht)

/-- Evenness improves a negative star barrier to deficiency at most -4. -/
theorem minimal_barrier_le_neg_four (G : SimpleGraph V) (S T : Finset V)
    (hb : MinimalStarBarrier G S T) : deltaStar G S T ≤ -4 := by
  obtain ⟨z, hz⟩ := deltaStar_even G S T hb.1
  have := hb.2.1
  omega

/-- The arithmetic squeeze in cover-barrier: all inequalities are equalities.
Here d is the degree, c the touched-component count, and o its odd count. -/
theorem barrier_deletion_squeeze (δ δ' : ℤ) (d c o : ℕ) (p : ℤ)
    (hδ : δ ≤ -4) (hδ' : -2 ≤ δ') (hp : 0 ≤ p)
    (hm : δ' = δ + 2 - d + o - p) (hoc : o ≤ c) (hcd : c ≤ d) :
    δ = -4 ∧ δ' = -2 ∧ d = c ∧ c = o ∧ p = 0 := by
  omega

/-- Distinct touched components supply distinct neighbours outside S. -/
theorem touched_count_le_degree (G : SimpleGraph V) (S T : Finset V) (t : V) :
    (touchedComponents G S T t).card ≤ degreeOutside G S t := by
  let Q := touchedComponents G S T t
  have hex : ∀ C ∈ Q, ∃ x ∈ C, G.Adj t x := by
    intro C hC
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hC).2
    exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  let f : Finset V → V := fun C => if h : C ∈ Q then (hex C h).choose else t
  have hf : ∀ C ∈ Q, f C ∈ C ∧ G.Adj t (f C) := by
    intro C hC
    simpa [f, hC] using (hex C hC).choose_spec
  have hinj : Set.InjOn f Q := by
    intro C hC D hD he
    by_contra hn
    have hd := (components_partition G (Finset.univ \ (S ∪ T))).2
      (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hD).1 hn
    exact Finset.disjoint_left.mp hd (hf C hC).1 (he.symm ▸ (hf D hD).1)
  have hsub : Q.image f ⊆ (Finset.univ \ S).filter (G.Adj t) := by
    intro x hx
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
    have hCC := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.1
    have hout := Finset.mem_sdiff.mp (hCC (hf C hC).1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun hs => hout.2 (Finset.mem_union_left T hs)⟩, (hf C hC).2⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at this
  exact this

/-- Equality in the deletion squeeze: every neighbour is in a touched odd
component and every touched component accounts for exactly one neighbour. -/
theorem minimal_barrier_touch_equalities (G : SimpleGraph V) (S T : Finset V)
    (hb : MinimalStarBarrier G S T) (t : V) (ht : t ∈ T) :
    (touchedComponents G S T t).card = degreeOutside G S t ∧
      ((touchedComponents G S T t).filter fun C => Odd (crossEdges G C T)) =
        touchedComponents G S T t := by
  have hp : 0 ≤ componentPenalty (crossEdges G (mergedComponent G S T t) (T.erase t)) := by
    unfold componentPenalty
    split_ifs <;> omega
  obtain ⟨_, _, hdc, hco, _⟩ := barrier_deletion_squeeze _ _ _ _ _ _
    (minimal_barrier_le_neg_four G S T hb) (minimal_barrier_erase G S T hb t ht) hp
    (barrier_deletion_identity G S T hb.1 t ht) (Finset.card_filter_le _ _)
    (touched_count_le_degree G S T t)
  exact ⟨hdc.symm, Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)⟩

/-- If the touched-component count equals the degree, any chosen neighbours
exhaust the full neighbourhood outside S. -/
theorem touched_representatives_cover (G : SimpleGraph V) (S T : Finset V) (t : V)
    (he : (touchedComponents G S T t).card = degreeOutside G S t) :
    ∃ f : Finset V → V,
      (∀ C ∈ touchedComponents G S T t, f C ∈ C ∧ G.Adj t (f C)) ∧
      (touchedComponents G S T t).image f = (Finset.univ \ S).filter (G.Adj t) := by
  let Q := touchedComponents G S T t
  have hex : ∀ C ∈ Q, ∃ x ∈ C, G.Adj t x := by
    intro C hC
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hC).2
    exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  let f : Finset V → V := fun C => if h : C ∈ Q then (hex C h).choose else t
  have hf : ∀ C ∈ Q, f C ∈ C ∧ G.Adj t (f C) := by
    intro C hC
    simpa [f, hC] using (hex C hC).choose_spec
  have hinj : Set.InjOn f Q := by
    intro C hC D hD he
    by_contra hn
    have hd := (components_partition G (Finset.univ \ (S ∪ T))).2
      (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hD).1 hn
    exact Finset.disjoint_left.mp hd (hf C hC).1 (he.symm ▸ (hf D hD).1)
  refine ⟨f, hf, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
    have hCC := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.1
    have hout := Finset.mem_sdiff.mp (hCC (hf C hC).1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun hs => hout.2 (Finset.mem_union_left T hs)⟩, (hf C hC).2⟩
  · rw [Finset.card_image_of_injOn hinj]
    exact he.ge

/-- Cover-barrier(T1). All geometry here follows from equality in cover-move. -/
theorem minimal_barrier_structure (G : SimpleGraph V) (S T : Finset V)
    (hb : MinimalStarBarrier G S T) :
    Independent G T ∧
      (∀ t ∈ T, ∀ C ∈ residualComponents G S T, (mask G C t).card ≤ 1) ∧
      (∀ C ∈ residualComponents G S T, 0 < crossEdges G C T → Odd (crossEdges G C T)) := by
  have hrep : ∀ t ∈ T, ∃ f : Finset V → V,
      (∀ C ∈ touchedComponents G S T t, f C ∈ C ∧ G.Adj t (f C)) ∧
      (touchedComponents G S T t).image f = (Finset.univ \ S).filter (G.Adj t) := by
    intro t ht
    exact touched_representatives_cover G S T t
      (minimal_barrier_touch_equalities G S T hb t ht).1
  refine ⟨?_, ?_, ?_⟩
  · intro t ht u hu htu
    obtain ⟨f, hf, he⟩ := hrep t ht
    have huS : u ∉ S := fun h => Finset.disjoint_left.mp hb.1 h hu
    have hum : u ∈ (touchedComponents G S T t).image f := by
      rw [he]
      simp [huS, htu]
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hum
    have hout := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.1 (hf C hC).1
    exact (Finset.mem_sdiff.mp hout).2 (Finset.mem_union_right S hu)
  · intro t ht C hC
    obtain ⟨f, hf, he⟩ := hrep t ht
    have hall : ∀ x ∈ mask G C t, x = f C := by
      intro x hx
      obtain ⟨hxC, htx⟩ := Finset.mem_filter.mp hx
      have hout := (Finset.mem_filter.mp hC).2.1 hxC
      have hxS : x ∉ S := fun h => (Finset.mem_sdiff.mp hout).2 (Finset.mem_union_left T h)
      have hxm : x ∈ (touchedComponents G S T t).image f := by rw [he]; simp [hxS, htx]
      obtain ⟨D, hD, hDx⟩ := Finset.mem_image.mp hxm
      have hDC : D = C := by
        by_contra hn
        have hd := (components_partition G (Finset.univ \ (S ∪ T))).2
          (Finset.mem_filter.mp hD).1 hC hn
        exact Finset.disjoint_left.mp hd (hf D hD).1 (hDx ▸ hxC)
      simpa [hDC] using hDx.symm
    exact (Finset.card_le_card (show mask G C t ⊆ {f C} from
      fun x hx => Finset.mem_singleton.mpr (hall x hx))).trans (by simp)
  · intro C hC hpos
    obtain ⟨⟨x,t⟩, he⟩ := Finset.card_pos.mp hpos
    obtain ⟨hm, hxt⟩ := Finset.mem_filter.mp he
    obtain ⟨hx, ht⟩ := Finset.mem_product.mp hm
    have htouch : C ∈ touchedComponents G S T t :=
      Finset.mem_filter.mpr ⟨hC, x, Finset.mem_filter.mpr ⟨hx, hxt.symm⟩⟩
    have heq := (minimal_barrier_touch_equalities G S T hb t ht).2
    rw [← heq] at htouch
    exact (Finset.mem_filter.mp htouch).2

/-- Cover-barrier(T2), the tight deficiency of every nonempty minimal barrier. -/
theorem minimal_barrier_tight (G : SimpleGraph V) (S T : Finset V)
    (hb : MinimalStarBarrier G S T) (hT : T.Nonempty) : deltaStar G S T = -4 := by
  obtain ⟨t, ht⟩ := hT
  have hp : 0 ≤ componentPenalty (crossEdges G (mergedComponent G S T t) (T.erase t)) := by
    unfold componentPenalty
    split_ifs <;> omega
  exact (barrier_deletion_squeeze _ _ _ _ _ _
    (minimal_barrier_le_neg_four G S T hb) (minimal_barrier_erase G S T hb t ht) hp
    (barrier_deletion_identity G S T hb.1 t ht) (Finset.card_filter_le _ _)
    (touched_count_le_degree G S T t)).1

/-- The zero-contact pieces and the large, positive odd-contact components. -/
def zeroComponents (G : SimpleGraph V) (S T : Finset V) :=
  (residualComponents G S T).filter fun C => crossEdges G C T = 0

def largeComponents (G : SimpleGraph V) (S T : Finset V) :=
  (residualComponents G S T).filter fun C => 3 ≤ crossEdges G C T

/-- D_t consists of t and the one-contact components attached to it. -/
def barrierPiece (G : SimpleGraph V) (S T : Finset V) (t : V) :=
  insert t (((residualComponents G S T).filter fun C =>
    crossEdges G C T = 1 ∧ (mask G C t).Nonempty).biUnion id)

def barrierPieces (G : SimpleGraph V) (S T : Finset V) :=
  T.image (barrierPiece G S T) ∪ zeroComponents G S T

/-- The boundary of a represented component lies in the deleted set. -/
theorem component_boundary_subset (G : SimpleGraph V) (S C : Finset V)
    (hC : C ∈ components G (Finset.univ \ S)) : boundary G C ⊆ S := by
  intro x hx
  obtain ⟨hxC, y, hy, hxy⟩ := (Finset.mem_filter.mp hx).2
  by_contra hxS
  have hxU : x ∈ Finset.univ \ S := by simp [hxS]
  exact hxC ((Finset.mem_filter.mp hC).2.2.2 y hy x hxU hxy.symm)

/-- Zero-contact components have their entire boundary in S (cover-pieces(ii)). -/
theorem zero_component_boundary_subset (G : SimpleGraph V) (S T C : Finset V)
    (hC : C ∈ zeroComponents G S T) : boundary G C ⊆ S := by
  obtain ⟨hcomp, hzero⟩ := Finset.mem_filter.mp hC
  have hsub := component_boundary_subset G (S ∪ T) C hcomp
  intro x hx
  rcases Finset.mem_union.mp (hsub hx) with hs | ht
  · exact hs
  · obtain ⟨_, y, hy, hxy⟩ := (Finset.mem_filter.mp hx).2
    have hpos : 0 < crossEdges G C T := Finset.card_pos.mpr
      ⟨(y,x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, ht⟩, hxy.symm⟩⟩
    omega

/-- Every D_t contains precisely its root among the vertices of T. -/
theorem barrierPiece_inter_right (G : SimpleGraph V) (S T : Finset V)
    (t : V) (ht : t ∈ T) : barrierPiece G S T t ∩ T = {t} := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx, hxT⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
      have hout := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.1 hxC
      exact ((Finset.mem_sdiff.mp hout).2 (Finset.mem_union_right S hxT)).elim
  · intro hx
    have he := Finset.mem_singleton.mp hx
    subst x
    exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, ht⟩

/-- Root intersections show that distinct roots give distinct D_t pieces. -/
theorem barrierPiece_injective (G : SimpleGraph V) (S T : Finset V) :
    Set.InjOn (barrierPiece G S T) T := by
  intro t ht u hu he
  have hh := congrArg (fun C => C ∩ T) he
  rw [barrierPiece_inter_right G S T t ht, barrierPiece_inter_right G S T u hu] at hh
  exact Finset.singleton_injective hh

/-- A component with a single contact has a unique root in T. -/
theorem one_contact_root (G : SimpleGraph V) (C T : Finset V)
    (hc : crossEdges G C T = 1) (t : V) (ht : t ∈ T)
    (hm : (mask G C t).Nonempty) (x : V) (hx : x ∈ C)
    (y : V) (hy : y ∈ T) (hxy : G.Adj x y) : y = t := by
  obtain ⟨z,hz⟩ := hm
  obtain ⟨hz,htz⟩ := Finset.mem_filter.mp hz
  have he : (x,y) = (z,t) := Finset.card_le_one.mp (show
      ((C ×ˢ T).filter fun e => G.Adj e.1 e.2).card ≤ 1 by exact hc.le)
    _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩)
    _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz,ht⟩,htz.symm⟩)
  exact congrArg Prod.snd he

/-- Two represented residual components meeting at a vertex coincide. -/
theorem residual_eq_of_mem (G : SimpleGraph V) (S T C D : Finset V)
    (hC : C ∈ residualComponents G S T) (hD : D ∈ residualComponents G S T)
    (x : V) (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  by_contra hn
  exact Finset.disjoint_left.mp ((components_partition G (Finset.univ \ (S ∪ T))).2 hC hD hn) hxC hxD

/-- Every canonical rooted piece is connected and avoids S. -/
theorem barrierPiece_connected (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (t : V) (ht : t ∈ T) :
    Disjoint (barrierPiece G S T t) S ∧ ConnectedOn G (barrierPiece G S T t) := by
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro x hx hxS
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.disjoint_left.mp hST hxS ht
    · obtain ⟨C,hC,hxC⟩ := Finset.mem_biUnion.mp hx
      have hout := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.1 hxC
      exact (Finset.mem_sdiff.mp hout).2 (Finset.mem_union_left T hxS)
  · exact attached_union_connected G t _
      (fun C hC => (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.2.1)
      (fun C hC => (Finset.mem_filter.mp hC).2.2)

/-- A component with contact count different from one misses every D_t. -/
theorem residual_disjoint_barrierPiece (G : SimpleGraph V) (S T C : Finset V)
    (hC : C ∈ residualComponents G S T) (hc : crossEdges G C T ≠ 1)
    (t : V) (ht : t ∈ T) : Disjoint C (barrierPiece G S T t) := by
  apply Finset.disjoint_left.mpr
  intro x hxC hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · have hout := (Finset.mem_filter.mp hC).2.1 hxC
    exact (Finset.mem_sdiff.mp hout).2 (Finset.mem_union_right S ht)
  · obtain ⟨D,hD,hxD⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hD,hcount,_⟩ := Finset.mem_filter.mp hD
    have he := residual_eq_of_mem G S T C D hC hD x hxC hxD
    exact hc (he ▸ hcount)

/-- Distinct roots have disjoint canonical pieces. -/
theorem barrierPiece_disjoint (G : SimpleGraph V) (S T : Finset V)
    (t : V) (ht : t ∈ T) (u : V) (hu : u ∈ T) (hne : t ≠ u) :
    Disjoint (barrierPiece G S T t) (barrierPiece G S T u) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_insert.mp hx with he | hx
  · subst x
    have hm : t ∈ barrierPiece G S T u ∩ T := Finset.mem_inter.mpr ⟨hy,ht⟩
    rw [barrierPiece_inter_right G S T u hu] at hm
    exact hne (Finset.mem_singleton.mp hm)
  rcases Finset.mem_insert.mp hy with he | hy
  · subst x
    have hm : u ∈ barrierPiece G S T t ∩ T :=
      Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx,hu⟩
    rw [barrierPiece_inter_right G S T t ht] at hm
    exact hne (Finset.mem_singleton.mp hm).symm
  obtain ⟨C,hC,hxC⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨D,hD,hxD⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hC,hcount,hm⟩ := Finset.mem_filter.mp hC
  obtain ⟨hD,_,hmD⟩ := Finset.mem_filter.mp hD
  have he := residual_eq_of_mem G S T C D hC hD x hxC hxD
  subst D
  obtain ⟨z,hz⟩ := hmD
  obtain ⟨hz,huz⟩ := Finset.mem_filter.mp hz
  exact hne (one_contact_root G C T hcount t ht hm z hz u hu huz.symm).symm

/-- Cover-pieces(ii), exact external boundary of D_t. -/
theorem barrierPiece_boundary (G : SimpleGraph V) (S T : Finset V)
    (hT : Independent G T)
    (ho : ∀ C ∈ residualComponents G S T, 0 < crossEdges G C T → Odd (crossEdges G C T))
    (t : V) (ht : t ∈ T) :
    boundary G (barrierPiece G S T t) \ S =
      ((largeComponents G S T).biUnion id).filter (G.Adj t) := by
  ext y
  constructor
  · intro hy
    obtain ⟨hyB,hyS⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hyn,yx,hx,hyx⟩ := (Finset.mem_filter.mp hyB).2
    have hyT : y ∉ T := by
      intro hyT
      rcases Finset.mem_insert.mp hx with he | hx
      · subst yx
        exact hT y hyT t ht hyx
      · obtain ⟨C,hC,hxC⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨hC,hcount,hm⟩ := Finset.mem_filter.mp hC
        have he := one_contact_root G C T hcount t ht hm yx hxC y hyT hyx.symm
        exact hyn (he ▸ Finset.mem_insert_self _ _)
    have hyU : y ∈ Finset.univ \ (S ∪ T) := by simp [hyS,hyT]
    obtain ⟨D,hD,hyD⟩ := component_cover (Finset.univ \ (S ∪ T)) y hyU
    have hyt : G.Adj t y := by
      rcases Finset.mem_insert.mp hx with he | hx
      · simpa [he] using hyx.symm
      · obtain ⟨C,hC,hxC⟩ := Finset.mem_biUnion.mp hx
        have hyC := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.2.2 yx hxC y hyU hyx.symm
        exact (hyn (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨C,hC,hyC⟩))).elim
    have hpos : 0 < crossEdges G D T := Finset.card_pos.mpr
      ⟨(y,t),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyD,ht⟩,hyt.symm⟩⟩
    have hcount : crossEdges G D T ≠ 1 := by
      intro he
      exact hyn (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨D,Finset.mem_filter.mpr ⟨hD,he,y,Finset.mem_filter.mpr ⟨hyD,hyt⟩⟩,hyD⟩))
    obtain ⟨r,hr⟩ := ho D hD hpos
    have hlarge : D ∈ largeComponents G S T := Finset.mem_filter.mpr ⟨hD,by omega⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨D,hlarge,hyD⟩,hyt⟩
  · intro hy
    obtain ⟨hy,hyt⟩ := Finset.mem_filter.mp hy
    obtain ⟨C,hC,hyC⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hC,hlarge⟩ := Finset.mem_filter.mp hC
    have hd := residual_disjoint_barrierPiece G S T C hC (by omega) t ht
    have hout := (Finset.mem_filter.mp hC).2.1 hyC
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (fun hy => Finset.disjoint_left.mp hd hyC hy),t,Finset.mem_insert_self _ _,hyt.symm⟩,?_⟩
    exact fun hy => (Finset.mem_sdiff.mp hout).2 (Finset.mem_union_left T hy)

/-- Cover-pieces(i): the canonical D_t and zero-contact components are distinct
connected anticomplete pieces. This uses only T1, not minimality. -/
theorem barrier_pieces_structure (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (hT : Independent G T)
    (hlocal : ∀ t ∈ T, ∀ C ∈ residualComponents G S T, (mask G C t).card ≤ 1)
    (ho : ∀ C ∈ residualComponents G S T, 0 < crossEdges G C T → Odd (crossEdges G C T)) :
    Pieces G S (barrierPieces G S T) ∧
      (barrierPieces G S T).card = T.card + zeroCount G S T := by
  have hzconn (C : Finset V) (hC : C ∈ zeroComponents G S T) :
      Disjoint C S ∧ ConnectedOn G C := by
    have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2
    refine ⟨Finset.disjoint_left.mpr ?_,hc.2.1⟩
    intro x hx hs
    exact (Finset.mem_sdiff.mp (hc.1 hx)).2 (Finset.mem_union_left T hs)
  have hconn : ∀ C ∈ barrierPieces G S T, Disjoint C S ∧ ConnectedOn G C := by
    intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
      exact barrierPiece_connected G S T hST t ht
    · exact hzconn C hC
  have hzd (C : Finset V) (hC : C ∈ zeroComponents G S T) (t : V) (ht : t ∈ T) :
      Disjoint C (barrierPiece G S T t) :=
    residual_disjoint_barrierPiece G S T C (Finset.mem_filter.mp hC).1
      (by rw [(Finset.mem_filter.mp hC).2]; omega) t ht
  have hdis : ∀ C ∈ barrierPieces G S T, ∀ D ∈ barrierPieces G S T, C ≠ D → Disjoint C D := by
    intro C hC D hD hn
    rcases Finset.mem_union.mp hC with hC | hC <;> rcases Finset.mem_union.mp hD with hD | hD
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hD
      exact barrierPiece_disjoint G S T t ht u hu (fun he => hn (he ▸ rfl))
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
      exact (hzd D hD t ht).symm
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hD
      exact hzd C hC t ht
    · exact (components_partition G (Finset.univ \ (S ∪ T))).2
        (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hD).1 hn
  have havoid : ∀ D ∈ barrierPieces G S T,
      Disjoint ((largeComponents G S T).biUnion id) D := by
    intro D hD
    apply Finset.disjoint_left.mpr
    intro x hx hxD
    obtain ⟨C,hC,hxC⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hC,hlarge⟩ := Finset.mem_filter.mp hC
    rcases Finset.mem_union.mp hD with hD | hD
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hD
      exact Finset.disjoint_left.mp (residual_disjoint_barrierPiece G S T C hC (by omega) t ht) hxC hxD
    · obtain ⟨hD,hzero⟩ := Finset.mem_filter.mp hD
      have he := residual_eq_of_mem G S T C D hC hD x hxC hxD
      subst D
      omega
  refine ⟨⟨hconn,?_⟩,?_⟩
  · intro C hC D hD hn
    refine ⟨hdis C hC D hD hn,?_⟩
    intro x hx y hy hxy
    have hyC : y ∉ C := fun h => Finset.disjoint_left.mp (hdis C hC D hD hn) h hy
    have hyS : y ∉ S := fun h => Finset.disjoint_left.mp (hconn D hD).1 hy h
    have hyB : y ∈ boundary G C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyC,x,hx,hxy.symm⟩
    rcases Finset.mem_union.mp hC with hC | hC
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
      have hy' : y ∈ boundary G (barrierPiece G S T t) \ S := Finset.mem_sdiff.mpr ⟨hyB,hyS⟩
      rw [barrierPiece_boundary G S T hT ho t ht] at hy'
      exact Finset.disjoint_left.mp (havoid D hD) (Finset.mem_filter.mp hy').1 hy
    · exact hyS (zero_component_boundary_subset G S T C hC hyB)
  · have hd : Disjoint (T.image (barrierPiece G S T)) (zeroComponents G S T) := by
      apply Finset.disjoint_left.mpr
      intro C hC hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
      exact Finset.disjoint_left.mp (hzd _ hz t ht)
        (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    rw [barrierPieces,Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injOn (barrierPiece_injective G S T)]
    rfl

/-- Cover-pieces(ii): the external boundaries count precisely the contacts
from T to the large components. The zero-contact pieces contribute zero. -/
theorem barrier_pieces_incidence (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (hT : Independent G T)
    (hlocal : ∀ t ∈ T, ∀ C ∈ residualComponents G S T, (mask G C t).card ≤ 1)
    (ho : ∀ C ∈ residualComponents G S T, 0 < crossEdges G C T → Odd (crossEdges G C T)) :
    (∑ C ∈ barrierPieces G S T, ((boundary G C \ S).card : ℤ)) =
      ∑ C ∈ largeComponents G S T, (crossEdges G C T : ℤ) := by
  have hd : Disjoint (T.image (barrierPiece G S T)) (zeroComponents G S T) := by
    apply Finset.disjoint_left.mpr
    intro C hC hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
    have hsub := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.1
    have hout := hsub (show t ∈ barrierPiece G S T t from Finset.mem_insert_self _ _)
    exact (Finset.mem_sdiff.mp hout).2 (Finset.mem_union_right S ht)
  have hzero : (∑ C ∈ zeroComponents G S T, ((boundary G C \ S).card : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro C hC
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (zero_component_boundary_subset G S T C hC)]
    simp
  rw [barrierPieces,Finset.sum_union hd,hzero,add_zero,
    Finset.sum_image (fun t ht u hu he => barrierPiece_injective G S T ht hu he)]
  have he : (∑ t ∈ T, ((boundary G (barrierPiece G S T t) \ S).card : ℤ)) =
      (crossEdges G T ((largeComponents G S T).biUnion id) : ℤ) := by
    rw [crossEdges_sum,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [barrierPiece_boundary G S T hT ho t ht]
  rw [he,crossEdges_symm,crossEdges_sum]
  have hp : (↑(largeComponents G S T) : Set (Finset V)).PairwiseDisjoint id := by
    intro C hC D hD hn
    exact (components_partition G (Finset.univ \ (S ∪ T))).2
      (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hD).1 hn
  rw [Finset.sum_biUnion hp,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro C hC
  rw [crossEdges_sum]
  rfl

/-- Cover-barrier(T2), the deficiency formula after independence and oddness. -/
theorem barrier_deficiency_formula (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (hT : Independent G T)
    (ho : ∀ C ∈ residualComponents G S T, 0 < crossEdges G C T → Odd (crossEdges G C T)) :
    deltaStar G S T = 2 * ((S.card : ℤ) - T.card - zeroCount G S T +
      ∑ C ∈ largeComponents G S T, ((crossEdges G C T / 2 : ℕ) : ℤ)) := by
  have hTT : crossEdges G T T = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro e he
    exact hT e.1 (Finset.mem_product.mp he).1 e.2 (Finset.mem_product.mp he).2
  have hdeg : (∑ t ∈ T, (degreeOutside G S t : ℤ)) =
      ∑ C ∈ residualComponents G S T, (crossEdges G C T : ℤ) := by
    have hh := degreeOutside_sum G S T hST
    rw [hTT, zero_add] at hh
    exact_mod_cast hh
  have hsum : (∑ C ∈ residualComponents G S T, (crossEdges G C T : ℤ)) - oddCount G S T =
      2 * ∑ C ∈ largeComponents G S T, ((crossEdges G C T / 2 : ℕ) : ℤ) := by
    simp only [oddCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, largeComponents, Finset.sum_filter, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro C hC
    by_cases hz : crossEdges G C T = 0
    · simp [hz]
    · obtain ⟨r, hr⟩ := ho C hC (by omega)
      have hodd := ho C hC (by omega)
      simp only [if_pos hodd]
      split_ifs <;> omega
  unfold deltaStar delta
  rw [hdeg]
  linarith

/-- The summand in pcstar-count; k_C=2r+1 and r≥1. -/
theorem barrier_summand_nonneg (k r : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r) :
    0 ≤ (k : ℤ) * r - (2 * r + 1) := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
  nlinarith [mul_nonneg (show 0 ≤ (k : ℤ) - 3 by omega) (show 0 ≤ (r : ℤ) by omega)]

/-- Components outside S are a family of pieces over S. -/
theorem components_pieces (G : SimpleGraph V) (S : Finset V) :
    Pieces G S (components G (Finset.univ \ S)) := by
  constructor
  · intro C hC
    obtain ⟨hsub, hc, hcl⟩ := (Finset.mem_filter.mp hC).2
    refine ⟨Finset.disjoint_left.mpr (fun x hx hs => (Finset.mem_sdiff.mp (hsub hx)).2 hs), hc⟩
  · intro C hC D hD hne
    have hdis := (components_partition G (Finset.univ \ S)).2 hC hD hne
    refine ⟨hdis, ?_⟩
    intro x hx y hy hxy
    have hDsub := (Finset.mem_filter.mp hD).2.1
    have hyC := (Finset.mem_filter.mp hC).2.2.2 x hx y (hDsub hy) hxy
    exact Finset.disjoint_left.mp hdis hyC hy

/-- A nonempty set anticomplete to another nonempty set has a separating
boundary. This uses the pinned connectivity definition, including its complete
graph convention. -/
theorem connectivity_le_boundary (G : SimpleGraph V) (C D : Finset V)
    (hC : C.Nonempty) (hD : D.Nonempty) (hCD : Anticomplete G C D) :
    vertexConnectivity G ≤ (boundary G C).card := by
  unfold vertexConnectivity
  split_ifs with hn
  · omega
  apply csInf_le'
  refine ⟨boundary G C, rfl, Or.inl ?_⟩
  intro hc
  obtain ⟨x, hx⟩ := hC
  obtain ⟨y, hy⟩ := hD
  have hxB : x ∉ boundary G C := by
    intro h
    exact (Finset.mem_filter.mp h).2.1 hx
  have hyB : y ∉ boundary G C := by
    intro h
    obtain ⟨_, z, hz, hyz⟩ := (Finset.mem_filter.mp h).2
    exact hCD.2 z hz y hy hyz.symm
  let x' : ↥((boundary G C : Set V)ᶜ) := ⟨x, hxB⟩
  let y' : ↥((boundary G C : Set V)ᶜ) := ⟨y, hyB⟩
  obtain ⟨p⟩ := hc x' y'
  have closed : ∀ {a b : ↥((boundary G C : Set V)ᶜ)},
      (G.induce ((boundary G C : Set V)ᶜ)).Walk a b → a.val ∈ C → b.val ∈ C := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hab q ih =>
      intro ha
      apply ih
      by_contra hb
      exact b.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb,
        a.val, ha, hab.symm⟩)
  exact Finset.disjoint_left.mp hCD.1 (closed p hx) hy

/-- Cover-pieces(iii): two pieces make every boundary a separating set. -/
theorem pieces_boundary_lower (G : SimpleGraph V) (k : ℕ)
    (hk : k ≤ vertexConnectivity G) (S : Finset V) (P : Finset (Finset V))
    (hP : Pieces G S P) (hn : 2 ≤ P.card) (C : Finset V) (hC : C ∈ P) :
    k ≤ (boundary G C).card := by
  have hex : ∃ D ∈ P, D ≠ C := by
    by_contra hn'
    push Not at hn'
    have hsub : P ⊆ {C} := fun D hD => Finset.mem_singleton.mpr (hn' D hD)
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega
  obtain ⟨D, hD, hDC⟩ := hex
  have nonempty : ∀ E ∈ P, E.Nonempty := by
    intro E hE
    obtain ⟨x⟩ := (hP.1 E hE).2.nonempty
    exact ⟨x.val, x.property⟩
  exact hk.trans (connectivity_le_boundary G C D (nonempty C hC) (nonempty D hD)
    (hP.2 C hC D hD hDC.symm))

/-- The truncated-boundary incidence estimate, before identifying the external
boundary vertices with contacts to the large residual components. -/
theorem pieces_xi_lower (G : SimpleGraph V) (k : ℕ)
    (hk : k ≤ vertexConnectivity G) (S : Finset V) (P : Finset (Finset V))
    (hP : Pieces G S P) (hn : 2 ≤ P.card) :
    (k : ℤ) * ((P.card : ℤ) - S.card) -
      (∑ C ∈ P, ((boundary G C \ S).card : ℤ)) ≤ xi G k S P := by
  have hs : ∀ C ∈ P, (k : ℤ) - (boundary G C \ S).card ≤
      min ((boundary G C ∩ S).card : ℤ) k := by
    intro C hC
    have hb := pieces_boundary_lower G k hk S P hP hn C hC
    have he := Finset.card_sdiff_add_card_inter (boundary G C) S
    apply le_min <;> omega
  have hsum := Finset.sum_le_sum hs
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  unfold xi
  nlinarith

/-- Final arithmetic of pcstar-count, separated from the component construction.
The list contains r=(k_C-1)/2 for the large components. -/
theorem barrier_incidence_arithmetic (k : ℕ) (p s : ℕ) (R : List ℕ) (X : ℤ)
    (hc : (s : ℤ) + 2 + (R.map fun (r : ℕ) => (r : ℤ)).sum ≤ p)
    (hi : (k : ℤ) * ((p : ℤ) - s) -
      (R.map fun (r : ℕ) => (2 * (r : ℤ) + 1)).sum ≤ X) :
    2 * (k : ℤ) + (R.map fun (r : ℕ) => (k : ℤ) * r - (2 * r + 1)).sum ≤ X := by
  have he : (R.map fun (r : ℕ) => (k : ℤ) * r - (2 * r + 1)).sum =
      (k : ℤ) * (R.map fun (r : ℕ) => (r : ℤ)).sum -
      (R.map fun (r : ℕ) => (2 * (r : ℤ) + 1)).sum := by
    clear hc hi
    induction R with
    | nil => simp
    | cons r R ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
  rw [he]
  have hm := mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg k)
  nlinarith

/-- Empty T counts all residual components twice in the strengthened deficiency. -/
theorem deltaStar_empty_right (G : SimpleGraph V) (S : Finset V) :
    deltaStar G S ∅ = 2 * (S.card : ℤ) - 2 * (components G (Finset.univ \ S)).card := by
  have he : ∀ C : Finset V, crossEdges G C ∅ = 0 := by
    intro C
    simp [crossEdges]
  simp [deltaStar, delta, oddCount, zeroCount, residualComponents, he]

/-- The empty-T branch of pcstar is exactly the component-bound argument.
It does not require minimal-barrier structure or a lower bound on k. -/
theorem barrier_piece_lower_empty (G : SimpleGraph V) (k : ℕ)
    (hk : k ≤ vertexConnectivity G) (S : Finset V)
    (hbad : deltaStar G S ∅ < -2) :
    ∃ P : Finset (Finset V), Pieces G S P ∧ 2 * (k : ℤ) ≤ xi G k S P := by
  let P := components G (Finset.univ \ S)
  have hcount : S.card + 2 ≤ P.card := by
    rw [deltaStar_empty_right] at hbad
    dsimp [P]
    omega
  have hP : Pieces G S P := components_pieces G S
  have hb : ∀ C ∈ P, k ≤ (boundary G C ∩ S).card := by
    intro C hC
    have hex : ∃ D ∈ P, D ≠ C := by
      by_contra hn
      push Not at hn
      have hsub : P ⊆ {C} := by
        intro D hD
        exact Finset.mem_singleton.mpr (hn D hD)
      have := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at this
      omega
    obtain ⟨D, hD, hDC⟩ := hex
    have hbound := connectivity_le_boundary G C D (component_nonempty hC)
      (component_nonempty hD) (hP.2 C hC D hD hDC.symm)
    rw [Finset.inter_eq_left.mpr (component_boundary_subset G S C hC)]
    exact hk.trans hbound
  refine ⟨P, hP, ?_⟩
  unfold xi
  have he : (∑ C ∈ P, (min (boundary G C ∩ S).card k : ℤ)) = (P.card : ℤ) * k := by
    calc
      _ = ∑ C ∈ P, (k : ℤ) := Finset.sum_congr rfl (fun C hC => min_eq_right (by exact_mod_cast hb C hC))
      _ = _ := by simp
  rw [he]
  have hcZ : (S.card : ℤ) + 2 ≤ P.card := by exact_mod_cast hcount
  nlinarith [mul_nonneg (show 0 ≤ (k : ℤ) by omega) (show 0 ≤ (P.card : ℤ) - S.card - 2 by omega)]

/-- Minimal-barrier structure and its pieces, cover-barrier and cover-pieces.
The sum records (k_C-1)/2 for each component with k_C≥3. -/
theorem barrier_piece_lower (G : SimpleGraph V) (k : ℕ)
    (hk : k ≤ vertexConnectivity G) (S T : Finset V)
    (hb : MinimalStarBarrier G S T) :
    ∃ P : Finset (Finset V), Pieces G S P ∧
      ∃ R : List ℕ, (∀ r ∈ R, 1 ≤ r) ∧
        2 * (k : ℤ) + (R.map fun (r : ℕ) => (k : ℤ) * r - (2 * r + 1)).sum ≤ xi G k S P := by
  by_cases hT : T = ∅
  · subst T
    obtain ⟨P, hP, hlo⟩ := barrier_piece_lower_empty G k hk S hb.2.1
    exact ⟨P, hP, [], by simp, by simpa using hlo⟩
  · obtain ⟨hTI, hlocal, ho⟩ := minimal_barrier_structure G S T hb
    obtain ⟨hP, hcard⟩ := barrier_pieces_structure G S T hb.1 hTI hlocal ho
    let R : List ℕ := (largeComponents G S T).toList.map fun C => crossEdges G C T / 2
    have hR : ∀ r ∈ R, 1 ≤ r := by
      intro r hr
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hr
      have hc := (Finset.mem_filter.mp (Finset.mem_toList.mp hC)).2
      omega
    have hsum : (R.map fun (r : ℕ) => (r : ℤ)).sum =
        ∑ C ∈ largeComponents G S T, ((crossEdges G C T / 2 : ℕ) : ℤ) := by
      simp [R, List.map_map, Function.comp_def]
    have hcontacts : (R.map fun (r : ℕ) => 2 * (r : ℤ) + 1).sum =
        ∑ C ∈ largeComponents G S T, (crossEdges G C T : ℤ) := by
      calc
        _ = ∑ C ∈ largeComponents G S T, (2 * ((crossEdges G C T / 2 : ℕ) : ℤ) + 1) := by
          simp [R, List.map_map, Function.comp_def]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro C hC
          obtain ⟨hC, hpos⟩ := Finset.mem_filter.mp hC
          obtain ⟨r, hr⟩ := ho C hC (by omega)
          omega

    have hformula := barrier_deficiency_formula G S T hb.1 hTI ho
    have hcount : (S.card : ℤ) + 2 + (R.map fun (r : ℕ) => (r : ℤ)).sum ≤
        (barrierPieces G S T).card := by
      rw [hsum, hcard]
      rw [Nat.cast_add]
      have := minimal_barrier_le_neg_four G S T hb
      linarith
    have htwo : 2 ≤ (barrierPieces G S T).card := by
      have hn : 0 ≤ (R.map fun (r : ℕ) => (r : ℤ)).sum :=
        List.sum_nonneg (fun z hz => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
          exact Int.natCast_nonneg _)
      omega
    have hlower := pieces_xi_lower G k hk S _ hP htwo
    rw [barrier_pieces_incidence G S T hb.1 hTI hlocal ho, ← hcontacts] at hlower
    exact ⟨_, hP, R, hR, barrier_incidence_arithmetic k _ S.card R _ hcount hlower⟩

/-- Theorem pcstar for k≥3. The empty-T case is included. -/
theorem deltaStar_ge_neg_two (G : SimpleGraph V) (hc : G.Connected)
    (k : ℕ) (hk : 3 ≤ k) (hconn : k ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ k + 2) :
    ∀ S T, Disjoint S T → -2 ≤ deltaStar G S T := by
  intro S T hST
  by_contra hn
  obtain ⟨T', hT'⟩ := minimal_star_barrier_exists G S T hST (by omega)
  obtain ⟨P, hP, R, hR, hlo⟩ := barrier_piece_lower G k hconn S T' hT'
  have hsum : 0 ≤ (R.map fun (r : ℕ) => (k : ℤ) * r - (2 * r + 1)).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    exact barrier_summand_nonneg k r hk (hR r hr)
  have hhi := piece_bound G hc k (by omega) ht S P hP
  omega

/-- Directly from the pinned definition: a neighborhood is a cut unless the
vertex is universal, in which case it has n-1 neighbors. -/
theorem connectivity_le_degreeOutside (G : SimpleGraph V) (v : V) :
    vertexConnectivity G ≤ degreeOutside G ∅ v := by
  classical
  unfold vertexConnectivity
  split_ifs with hn
  · omega
  let N : Finset V := Finset.univ.filter (G.Adj v)
  have hcard : N.card = degreeOutside G ∅ v := by simp [N, degreeOutside]
  apply csInf_le'
  refine ⟨N, hcard, ?_⟩
  by_cases hu : ∀ w, w ≠ v → G.Adj v w
  · right
    have hN : N = Finset.univ.erase v := by
      ext w
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun h => ⟨h.ne.symm, trivial⟩, fun h => hu w h.1⟩
    simp [hN]
  · left
    push Not at hu
    obtain ⟨w, hw, hnw⟩ := hu
    intro hc
    let v' : ↥((N : Set V)ᶜ) := ⟨v, by simp [N]⟩
    let w' : ↥((N : Set V)ᶜ) := ⟨w, by simp [N, hnw]⟩
    have hne : v' ≠ w' := fun h => hw (congrArg Subtype.val h).symm
    obtain ⟨u, hu⟩ := (hc v' w').nonempty_neighborSet_left hne
    have hadj : G.Adj v u.val := hu
    have hnu : u.val ∉ N := u.property
    exact hnu (by simp [N, hadj])

/-- Connectivity bounds degree; stars bound independent neighborhoods.
These are the hypotheses needed to treat pairs not containing the new vertex. -/
theorem cover_local_bounds (G : SimpleGraph V) (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ vertexConnectivity G + 2) :
    2 ≤ Fintype.card V ∧
    (∀ v, vertexConnectivity G ≤ degreeOutside G ∅ v) ∧
    (∀ v A, Independent G A → (∀ a ∈ A, G.Adj v a) →
      A.card ≤ vertexConnectivity G + 1) := by
  refine ⟨?_, connectivity_le_degreeOutside G, independent_neighbors_bound G _ ht⟩
  by_contra hn
  have hcard : Fintype.card V ≤ 1 := by omega
  have hzero : vertexConnectivity G = 0 := by simp [vertexConnectivity, hcard]
  omega

/-- Assembly of pcstar, cover-plus, Tutte, and cycle decomposition. -/
theorem cover_exists (G : SimpleGraph V) (hc : G.Connected)
    (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ vertexConnectivity G + 2) : Nonempty (Cover G) := by
  obtain ⟨hn, hdeg, hstar⟩ := cover_local_bounds G hk ht
  have hd : ∀ S T, Disjoint S T → -2 ≤ delta G S T := by
    intro S T hST
    exact (deltaStar_ge_neg_two G hc _ hk le_rfl ht S T hST).trans (deltaStar_le_delta G S T)
  have hp := plus_deficiency_nonneg G hc hn _ (by omega) hdeg hstar hd
  obtain ⟨F⟩ := (twoFactor_iff (plus G)).mpr hp
  exact cover_of_plus_factor G F

end
end K3.CoverProof

-- Package axiom audit.
#print axioms K3.CoverProof.piece_incidence_count
#print axioms K3.CoverProof.piece_overlap_count
#print axioms K3.CoverProof.piece_deficit_identity
#print axioms K3.CoverProof.counting_chain_bound
#print axioms K3.CoverProof.counting_bound_lt_twice
#print axioms K3.CoverProof.independent_neighbors_tree
#print axioms K3.CoverProof.independent_neighbors_bound
#print axioms K3.CoverProof.tree_attach_independent
#print axioms K3.CoverProof.piece_representatives
#print axioms K3.CoverProof.piece_support_bound
#print axioms K3.CoverProof.piece_mask_crossing
#print axioms K3.CoverProof.saturated_complete
#print axioms K3.CoverProof.piece_slack_budget
#print axioms K3.CoverProof.piece_chain_of_overlap
#print axioms K3.CoverProof.saturated_overlap
#print axioms K3.CoverProof.piece_counting_chain
#print axioms K3.CoverProof.piece_bound
#print axioms K3.CoverProof.minimal_star_barrier_exists
#print axioms K3.CoverProof.barrier_deletion_identity
#print axioms K3.CoverProof.minimal_barrier_erase
#print axioms K3.CoverProof.minimal_barrier_le_neg_four
#print axioms K3.CoverProof.barrier_deletion_squeeze
#print axioms K3.CoverProof.touched_count_le_degree
#print axioms K3.CoverProof.minimal_barrier_touch_equalities
#print axioms K3.CoverProof.touched_representatives_cover
#print axioms K3.CoverProof.minimal_barrier_structure
#print axioms K3.CoverProof.minimal_barrier_tight
#print axioms K3.CoverProof.barrier_pieces_structure
#print axioms K3.CoverProof.barrier_pieces_incidence
#print axioms K3.CoverProof.barrier_deficiency_formula
#print axioms K3.CoverProof.barrier_summand_nonneg
#print axioms K3.CoverProof.components_pieces
#print axioms K3.CoverProof.component_boundary_subset
#print axioms K3.CoverProof.zero_component_boundary_subset
#print axioms K3.CoverProof.barrierPiece_inter_right
#print axioms K3.CoverProof.barrierPiece_injective
#print axioms K3.CoverProof.connectivity_le_boundary
#print axioms K3.CoverProof.pieces_boundary_lower
#print axioms K3.CoverProof.pieces_xi_lower
#print axioms K3.CoverProof.barrier_incidence_arithmetic
#print axioms K3.CoverProof.deltaStar_empty_right
#print axioms K3.CoverProof.barrier_piece_lower_empty
#print axioms K3.CoverProof.barrier_piece_lower
#print axioms K3.CoverProof.deltaStar_ge_neg_two
#print axioms K3.CoverProof.connectivity_le_degreeOutside
#print axioms K3.CoverProof.cover_local_bounds
#print axioms K3.CoverProof.cover_exists

#print axioms K3.CoverProof.double_star_bound

#print axioms K3.CoverProof.joined_star_bound

#print axioms K3.CoverProof.saturated_stars_cohesion

#print axioms K3.CoverProof.attached_union_connected

#print axioms K3.CoverProof.residualComponents_erase

#print axioms K3.CoverProof.untouched_crossEdges_erase

#print axioms K3.CoverProof.componentPenalty_sum

#print axioms K3.CoverProof.one_contact_root

#print axioms K3.CoverProof.residual_eq_of_mem

#print axioms K3.CoverProof.barrierPiece_connected

#print axioms K3.CoverProof.residual_disjoint_barrierPiece

#print axioms K3.CoverProof.barrierPiece_disjoint

#print axioms K3.CoverProof.barrierPiece_boundary
