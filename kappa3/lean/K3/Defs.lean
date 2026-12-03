/-
Architecture for k3hand, sec1_foundations.tex:28–104.
Original implementation; no proof text copied from other formalizations.
The two numerical invariants below are imported from the pinned checkout, not redefined.
-/
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Connectivity
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic

open SimpleGraph
namespace K3
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section
open scoped Classical

def Traceable (G : SimpleGraph V) : Prop :=
  ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian

def Counterexample (G : SimpleGraph V) : Prop :=
  G.Connected ∧ vertexConnectivity G = 3 ∧ largestInducedTreeSize G ≤ 5 ∧ ¬ Traceable G

-- Quantification over Fin n avoids a universe-dependent notion of minimum order.
def MinimumOrder (G : SimpleGraph V) : Prop :=
  Counterexample G ∧ ∀ n < Fintype.card V, ∀ H : SimpleGraph (Fin n), ¬ Counterexample H

def TreeOn (G : SimpleGraph V) (S : Finset V) : Prop := (G.induce (S : Set V)).IsTree

def ConnectedOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected

def Anticomplete (G : SimpleGraph V) (S T : Finset V) : Prop :=
  Disjoint S T ∧ ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y

def CompleteTo (G : SimpleGraph V) (S T : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, G.Adj x y

def Clique (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y

def Independent (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

def IsJoin (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧ CompleteTo G A B

def mask (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
  S.filter (G.Adj x)

def boundary (G : SimpleGraph V) (S : Finset V) : Finset V :=
  Finset.univ.filter fun x => x ∉ S ∧ ∃ y ∈ S, G.Adj x y

-- A component is represented by its vertex set. No arbitrary numbering is needed.
def IsComponent (G : SimpleGraph V) (S H : Finset V) : Prop :=
  H ⊆ S ∧ ConnectedOn G H ∧ ∀ x ∈ H, ∀ y ∈ S, G.Adj x y → y ∈ H

def components (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  Finset.univ.filter (IsComponent G S)

-- The root condition counts roots lying IN the selected forest, not all vertices of U.
def RootedForest (G : SimpleGraph V) (U E : Finset V) : Prop :=
  (G.induce (E : Set V)).IsAcyclic ∧
    ∀ K ∈ components G E, (K ∩ U).card = 1

def PairForest (G : SimpleGraph V) (U W E : Finset V) : Prop :=
  (G.induce (E : Set V)).IsAcyclic ∧
    ∀ K ∈ components G E, (K ∩ U).card + (K ∩ W).card = 1

def forestNumber (G : SimpleGraph V) (H U : Finset V) : ℕ :=
  (H.powerset.filter (RootedForest G U)).sup Finset.card

-- A total choice; optimality is established in Forest.optimalForest_spec.
def optimalForest (G : SimpleGraph V) (H U : Finset V) : Finset V :=
  Classical.epsilon fun E => E ⊆ H ∧ RootedForest G U E ∧ E.card = forestNumber G H U

def pairNumber (G : SimpleGraph V) (H U W : Finset V) : ℕ :=
  (H.powerset.filter (PairForest G U W)).sup Finset.card

def treeNumber (G : SimpleGraph V) (H : Finset V) : ℕ :=
  largestInducedTreeSize (G.induce (H : Set V))

def weight (G : SimpleGraph V) (H : Finset V) : ℕ := (treeNumber G H + 1) / 2

def independenceNumber (G : SimpleGraph V) (H : Finset V) : ℕ :=
  (H.powerset.filter (Independent G)).sup Finset.card

def attachment (G : SimpleGraph V) (H : Finset V) (x : V) : ℕ :=
  forestNumber G H (mask G H x)

def PathList (G : SimpleGraph V) (q : List V) : Prop :=
  q ≠ [] ∧ q.Nodup ∧ q.IsChain G.Adj

def Ends (q : List V) (x y : V) : Prop := q.head? = some x ∧ q.getLast? = some y

def CycleList (G : SimpleGraph V) (q : List V) : Prop :=
  3 ≤ q.length ∧ PathList G q ∧ ∀ x y, Ends q x y → G.Adj y x

def InducedPath (G : SimpleGraph V) (q : List V) : Prop :=
  PathList G q ∧ ∀ (i j : Fin q.length), G.Adj q[i] q[j] ↔
    i.val + 1 = j.val ∨ j.val + 1 = i.val

-- Prefix includes pivot; suffix reversal implements the stated Pósa move exactly.
def rotate (q : List V) (i : ℕ) : List V := q.take (i + 1) ++ (q.drop (i + 1)).reverse

inductive Move (G : SimpleGraph V) : List V → List V → Prop
  | reverse (q) : Move G q q.reverse
  | rotation (q) (i : ℕ) (h : i + 2 < q.length)
      (edge : G.Adj q[i] q[q.length - 1]) : Move G q (rotate q i)

inductive Closure (G : SimpleGraph V) (q₀ : List V) : List V → Prop
  | base : Closure G q₀ q₀
  | step {q r} : Closure G q₀ q → Move G q r → Closure G q₀ r

def endSet (G : SimpleGraph V) (q₀ : List V) : Finset V :=
  Finset.univ.filter fun x => ∃ q, Closure G q₀ q ∧
    (q.head? = some x ∨ q.getLast? = some x)

-- Universal extension; none is z.
def plus (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | none, none => False
    | some x, some y => G.Adj x y
    | _, _ => True
  symm := ⟨by intro a b h; cases a <;> cases b <;> simp_all; exact h.symm⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

structure TwoFactor (G : SimpleGraph V) where
  graph : SimpleGraph V
  subgraph : graph ≤ G
  regular : ∀ v, Nat.card {w // graph.Adj v w} = 2

def TwoFactor.count {G : SimpleGraph V} (F : TwoFactor G) : ℕ :=
  Nat.card F.graph.ConnectedComponent

def TwoFactor.Minimum {G : SimpleGraph V} (F : TwoFactor G) : Prop :=
  ∀ F' : TwoFactor G, F.count ≤ F'.count

structure Cover (G : SimpleGraph V) where
  path : List V
  cycles : List (List V)
  path_valid : PathList G path
  cycles_valid : ∀ c ∈ cycles, CycleList G c
  partition : (path ++ cycles.flatten).Nodup
  spanning : ∀ v, v ∈ path ++ cycles.flatten

-- Undirected edges of a list, useful for both rigidity and cycle surgery.
def ListEdge (q : List V) (x y : V) : Prop :=
  (x, y) ∈ q.zip q.tail ∨ (y, x) ∈ q.zip q.tail

def CycleEdge (q : List V) (x y : V) : Prop :=
  ListEdge q x y ∨ Ends q x y ∨ Ends q y x

structure Setup (G : SimpleGraph V) where
  bad : Counterexample G
  factor : TwoFactor (plus G)
  minimal : factor.Minimum
  cover : Cover G
  path_long : 2 ≤ cover.path.length
  residual : cover.cycles ≠ []
  factor_edges : ∀ x y, factor.graph.Adj x y ↔
    CycleEdge (none :: cover.path.map some) x y ∨
      ∃ c ∈ cover.cycles, CycleEdge (c.map some) x y

namespace Setup
variable {G : SimpleGraph V} (s : Setup G)
def Q₀ := s.cover.path
def W : Finset V := s.Q₀.toFinset
def P : Finset V := endSet G s.Q₀

-- Maximal runs as index ranges; the same definition counts H-blocks on any q.
def IsRun (q : List V) (H : Finset V) (i j : ℕ) : Prop :=
  i < j ∧ j ≤ q.length ∧
  (∀ k (hk : k < q.length), i ≤ k → k < j → q[k] ∈ H) ∧
  (∀ k (hk : k < q.length), k + 1 = i → q[k] ∉ H) ∧
  (∀ hj : j < q.length, q[j] ∉ H)

def runs (q : List V) (H : Finset V) : Finset (ℕ × ℕ) :=
  ((Finset.range (q.length + 1)).product (Finset.range (q.length + 1))).filter
    fun ij => IsRun q H ij.1 ij.2

def intervals : Finset (ℕ × ℕ) := runs s.Q₀ (s.W \ s.P)
def interval (t : ℕ × ℕ) : List V := (s.Q₀.drop t.1).take (t.2 - t.1)
def portals (t : ℕ × ℕ) : Finset V :=
  ((s.interval t).head?.toList ++ (s.interval t).getLast?.toList).toFinset
def Sall : Finset V := s.intervals.biUnion s.portals
def type1 (t : ℕ × ℕ) : Prop := t ∈ s.intervals ∧ (s.interval t).length = 1
def type2 (t : ℕ × ℕ) : Prop := t ∈ s.intervals ∧ 2 ≤ (s.interval t).length

def Hs : Finset (Finset V) := components G s.P
def blocks (H : Finset V) (q : List V) : ℕ := (runs q H).card
def b (H : Finset V) : ℕ := blocks H s.Q₀

def support (x : V) : Finset (Finset V) := s.Hs.filter fun H => (mask G H x).Nonempty
def wt (_s : Setup G) (A : Finset (Finset V)) : ℕ := ∑ H ∈ A, weight G H
def F (x : V) : ℕ := ∑ H ∈ s.Hs, attachment G H x
def intervalSupport (t : ℕ × ℕ) : Finset (Finset V) := (s.portals t).biUnion s.support

def common (w u : V) := s.support w ∩ s.support u
def exclusive (w u : V) := s.support w \ s.support u
def deficit (t : ℕ × ℕ) : ℤ := 3 - (s.wt (s.intervalSupport t) : ℤ)
def full (t : ℕ × ℕ) : Prop := s.type2 t ∧ s.deficit t = 0

def ShortestPortalPath (t : ℕ × ℕ) (w u : V) (R : List V) : Prop :=
  Ends (s.interval t) w u ∧ PathList G R ∧ Ends R w u ∧
  R.toFinset ⊆ (s.interval t).toFinset ∧
  ∀ R', PathList G R' → Ends R' w u →
    R'.toFinset ⊆ (s.interval t).toFinset → R.length ≤ R'.length

-- D is a parameter satisfying this predicate, avoiding a premature choice of C₁.
def ResidualComponent (D : Finset V) : Prop :=
  D ∈ components G (Finset.univ \ (s.P ∪ s.Sall)) ∧
    ∃ c ∈ s.cover.cycles, c.toFinset ⊆ D

def X₂ (_s : Setup G) (D : Finset V) : Finset V :=
  (boundary G D).filter fun x => 2 ≤ attachment G D x

def saturated : Finset V := s.Sall.filter fun x =>
  (∃ t, s.type1 t ∧ x ∈ s.portals t) ∧ s.wt (s.support x) = 4

def equalityComponents := s.Hs.filter fun H => s.b H = weight G H

-- Signed counting quantities, sec2_structure.tex:17–112.
def B₁ := s.intervals.filter fun t => s.type1 t ∧ s.wt (s.intervalSupport t) ≠ 4
def B₂ := s.intervals.filter s.type2
def lowDeficit (t : ℕ × ℕ) : ℤ := 3 - (s.wt (s.intervalSupport t) : ℤ)
def Dlow : ℤ := (∑ t ∈ s.B₁, s.lowDeficit t) + ∑ t ∈ s.B₂, s.deficit t
def portalIncidence (H : Finset V) : ℕ := (boundary G H ∩ s.Sall).card
def commonAt (t : ℕ × ℕ) : Finset (Finset V) :=
  s.Hs.filter fun H => ∀ x ∈ s.portals t, H ∈ s.support x
def commonCount (H : Finset V) : ℕ := (s.B₂.filter fun t => H ∈ s.commonAt t).card
def sigma (H : Finset V) : ℤ := (s.portalIncidence H : ℤ) - 3
def incidence (H : Finset V) : ℤ := (s.portalIncidence H : ℤ) - s.commonCount H
def phi (H : Finset V) : ℤ := (weight G H : ℤ) * s.incidence H - 3 * s.b H
def net (t : ℕ × ℕ) : ℤ :=
  (s.wt (s.commonAt t ∩ s.equalityComponents) : ℤ) - s.deficit t
def positiveIntervals := s.B₂.filter fun t => 0 < s.net t
def Nplus : ℤ := ∑ t ∈ s.positiveIntervals, s.net t
def Delta : ℤ := (∑ t ∈ s.B₁, s.lowDeficit t) +
  ∑ t ∈ s.B₂ \ s.positiveIntervals, -s.net t
def Omega (u : V) : ℤ := ∑ H ∈ s.support u, ((weight G H : ℤ) - s.b H)
def rowCost (u : V) (t : ℕ × ℕ) : ℤ :=
  2 * (s.wt (s.support u ∩ s.intervalSupport t) : ℤ) + 2 * s.deficit t -
    2 * (s.wt ((s.commonAt t ∩ s.equalityComponents) \ s.support u) : ℤ)

-- Complete boundary classification, thm:s-lockdown, sec2_structure.tex:671–694.
def BoundaryClassification (D H₁ : Finset V) : Prop :=
  (∀ H ∈ s.Hs, weight G H ≤ 2) ∧
  H₁ ∈ s.Hs ∧ 3 ≤ s.b H₁ ∧ treeNumber G H₁ = 4 ∧
  3 ≤ independenceNumber G H₁ ∧ ¬ IsJoin G H₁ ∧
  (s.X₂ D).Nonempty ∧
  (∀ x ∈ s.X₂ D, (∃ t, s.type2 t ∧ x ∈ s.portals t) ∧
    attachment G D x = 2 ∧
    (if (mask G H₁ x).Nonempty then
      attachment G H₁ x = 2 ∧ s.F x = 2 ∧ mask G s.P x = mask G H₁ x ∧
      (∀ U ⊆ H₁, U.Nonempty → forestNumber G H₁ U = 2 → U = mask G H₁ x)
    else s.F x = 1 ∧ ∃ K ∈ s.Hs, Clique G K ∧ mask G s.P x = K)) ∧
  (∀ x ∈ s.X₂ D, ∀ y ∈ s.X₂ D,
    (mask G H₁ x).Nonempty → (mask G H₁ y).Nonempty → x = y) ∧
  (∀ x ∈ s.X₂ D, ∀ y ∈ s.X₂ D, s.F x = 1 → s.F y = 1 →
    mask G s.P x = mask G s.P y → x = y) ∧
  (∀ x ∈ s.X₂ D, s.F x = 1 → ∀ t, s.type2 t → x ∈ s.portals t →
    ∀ u ∈ s.portals t, u ≠ x → (mask G D u).Nonempty) ∧
  ((∃ x ∈ s.X₂ D, (mask G H₁ x).Nonempty) →
    ∀ H ∈ s.Hs, H ≠ H₁ → Clique G H)

def TrueTwins (a b : V) : Prop :=
  a ≠ b ∧ G.Adj a b ∧ ∀ x, x ≠ a → x ≠ b → (G.Adj a x ↔ G.Adj b x)
end Setup
end
end K3
