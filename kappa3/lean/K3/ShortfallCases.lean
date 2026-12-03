/- Finite arithmetic for k3hand/sec2_structure.tex.  The hypotheses of the
classification are numerical budgets; their geometric derivation is separate. -/
import Mathlib.Tactic
namespace K3.ShortfallCases

set_option maxHeartbeats 2000000 in
/-- The six rows of the positive-net table, up to exchanging portals.
`e,o,c` count common equality noncliques, other common noncliques, and
common cliques. `h₀,k₀,h₁,k₁` count exclusive noncliques and cliques.
All noncliques here have weight two. -/
theorem positive_types (e o c h₀ k₀ h₁ k₁ : ℕ)
    (union_budget : 2 * (e + o + h₀ + h₁) + c + k₀ + k₁ ≤ 3)
    (left_budget : 2 * (e + o + c + h₀) + k₀ ≤ 4)
    (right_budget : 2 * (e + o + c + h₁) + k₁ ≤ 4)
    (forest_budget : 5 * (e + o) + 4 * c + 2 * (h₀ + h₁) + k₀ + k₁ ≤ 8)
    (positive : 3 < 2 * e + c + (2 * (e + o + h₀ + h₁) + c + k₀ + k₁)) :
    o = 0 ∧ (
      (e = 1 ∧ c = 0 ∧ h₀ = 0 ∧ h₁ = 0 ∧ k₀ + k₁ = 1) ∨
      (e = 1 ∧ c = 0 ∧ h₀ = 0 ∧ h₁ = 0 ∧ k₀ = 0 ∧ k₁ = 0) ∨
      (e = 0 ∧ c = 2 ∧ h₀ = 0 ∧ h₁ = 0 ∧ k₀ = 0 ∧ k₁ = 0) ∨
      (e = 0 ∧ c = 1 ∧ h₀ + h₁ = 1 ∧ k₀ = 0 ∧ k₁ = 0) ∨
      (e = 0 ∧ c = 1 ∧ h₀ = 0 ∧ h₁ = 0 ∧
        ((k₀ = 2 ∧ k₁ = 0) ∨ (k₀ = 0 ∧ k₁ = 2))) ∨
      (e = 0 ∧ c = 1 ∧ h₀ = 0 ∧ h₁ = 0 ∧ k₀ = 1 ∧ k₁ = 1)) := by
  omega

/-- Nonnegative strict-excess terms in GEN-ROW, including weight three. -/
theorem strict_surplus (b w n r : ℤ) (hb : 1 ≤ b) (hbw : b < w)
    (hw : w ≤ 3) (hn : 3 ≤ n) (hr : 2 * r ≤ n) :
    0 ≤ w * (n - r) - 3 * b := by
  have cases : (b = 1 ∧ w = 2) ∨ (b = 1 ∧ w = 3) ∨ (b = 2 ∧ w = 3) := by omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Final contradiction in the weight-three exclusion. -/
theorem weight_three_impossible (a f c l : ℕ)
    (boundary : 3 ≤ a + f + 2 * c) (hits : 3 ≤ f + c + l)
    (net : 2 * a + 3 * f + 3 * c + 2 * l ≤ 6) : False := by omega

/-- The half-row bounds the number of S intervals by two. -/
theorem at_most_two_S (a s₀ s₁ rest : ℕ) (ha : 1 ≤ a)
    (row : 2 * (a - 1) + 3 * (s₀ + s₁) + rest ≤ 6) : s₀ + s₁ ≤ 2 := by omega

/-- No S intervals in the saturated-root case. -/
theorem saturated_no_S (a f g z bf bl h₀ h₁ : ℕ) (ha : 1 ≤ a)
    (hh₀ : h₀ ≤ f) (hh₁ : h₁ ≤ g)
    (row : 2 * (a - 1) + 3 * (f + g) + 2 * (z + bf) + bl ≤ 6)
    (net : 3 + h₀ + h₁ + z + bl ≤ a + f + g)
    (hits : 3 ≤ 2 * h₀ + 2 * h₁ + 2 * z + bf + bl) : False := by omega

/-- Two S intervals use the entire row budget. -/
theorem saturated_two_S (a s₀ s₁ f g z bf bl : ℕ) (ha : 1 ≤ a)
    (hs : s₀ + s₁ = 2)
    (row : 2 * (a - 1) + 3 * (s₀ + s₁) + 3 * (f + g) + 2 * (z + bf) + bl ≤ 6) :
    a = 1 ∧ f = 0 ∧ g = 0 ∧ z = 0 ∧ bf = 0 ∧ bl = 0 := by omega

/-- A single S interval, once the common-component surplus is counted. -/
theorem saturated_one_S (a s₀ s₁ f g z bf bl h₀ h₁ E : ℕ)
    (ha : 1 ≤ a) (hs : s₀ + s₁ = 1) (hh₀ : h₀ ≤ f) (hh₁ : h₁ ≤ g)
    (surplus : 2 * a + 4 + 2 * f ≤ E + 6)
    (row : 2 * (a - 1) + 3 * (s₀ + s₁) + 3 * (f + g) + 2 * (z + bf) + bl ≤ 6)
    (net : 3 + E + h₀ + h₁ + z + bl ≤ a + 2 * s₀ + s₁ + f + g)
    (hits : 3 ≤ 2 * s₁ + 2 * h₀ + 2 * h₁ + 2 * z + bf + bl) : False := by omega

/-- S₀ anchor: equality forced by its incidence comparison. -/
theorem zero_S₀_equality (N E D : ℕ) (net : 3 + E + D = N)
    (comparison : 2 * N ≤ E + 6) : N = 3 ∧ E = 0 ∧ D = 0 := by omega

/-- Mixed S₁ and other positive types. -/
theorem zero_mixed_S₁ (N E D b : ℕ) (net : 3 + E + D = N)
    (hb : 1 ≤ b) (comparison : 2 * N + 2 * b ≤ E + 6) : False := by omega

/-- Endpoint correction for components with one S₁ interval. -/
theorem single_S₁_correction (h : ℤ) (hh : 0 ≤ h) : h - 2 * max 0 (h - 2) ≤ 2 := by omega

/-- Delta-nonclique and alpha anchors. -/
theorem zero_anchor_impossible (N E D : ℕ) (net : 3 + E + D = N)
    (comparison : 2 * N ≤ E + 4) : False := by omega

/-- Delta-clique and beta anchors leave exactly three or four intervals. -/
theorem zero_anchor_three_or_four (N E D : ℕ) (net : 3 + E + D = N)
    (comparison : 2 * N ≤ E + 7) : N = 3 ∨ N = 4 := by omega

/-- Three positive intervals leave no surplus; four leave at most one. -/
theorem zero_small_surplus (N E D : ℕ) (net : 3 + E + D = N) :
    (N = 3 → E = 0 ∧ D = 0) ∧ (N = 4 → E ≤ 1) := by omega

/-- The beta three-vertex-backbone inequality forces both support components
at its end into the anchor support. -/
theorem beta_path_forces_two (r f eta : ℕ) (hr : r ≤ 2)
    (heta : eta ≤ 1) (single : r ≤ 1 → f ≤ 2)
    (path_budget : 4 + eta ≤ r + f) : r = 2 := by omega

end K3.ShortfallCases

-- Arithmetic audit: no upstream graph obligations.
#print axioms K3.ShortfallCases.positive_types
#print axioms K3.ShortfallCases.strict_surplus
#print axioms K3.ShortfallCases.weight_three_impossible
#print axioms K3.ShortfallCases.at_most_two_S
#print axioms K3.ShortfallCases.saturated_no_S
#print axioms K3.ShortfallCases.saturated_two_S
#print axioms K3.ShortfallCases.saturated_one_S
#print axioms K3.ShortfallCases.zero_S₀_equality
#print axioms K3.ShortfallCases.zero_mixed_S₁
#print axioms K3.ShortfallCases.single_S₁_correction
#print axioms K3.ShortfallCases.zero_anchor_impossible
#print axioms K3.ShortfallCases.zero_anchor_three_or_four
#print axioms K3.ShortfallCases.zero_small_surplus
#print axioms K3.ShortfallCases.beta_path_forces_two
