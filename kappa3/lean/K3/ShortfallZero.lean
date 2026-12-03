/- Assembly of the zero-saturated case from the base and clique-anchor proofs. -/
import K3.ShortfallZeroBase
import K3.ShortfallZeroB
namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

-- sec2_structure.tex, proof of thm:s-shortfall, the case a = 0.
theorem shortfall_zero_case (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅) : False := by
  have hi := zero_accounting s hb ha
  have hd := zero_delta_nonneg s
  have h₀ : zeroAbsent s .S₀ := by
    intro t ht
    have hc := zero_S₀_comparison s hb ha t ht
      (fun H hH hnc v hv => zero_S₀_meets s hb t v ht hv H hH hnc)
    exact zero_S₀_equality_hits s hb ha t ht (by omega) (by omega) (by omega)
  have h₁ : zeroAbsent s .S₁ := by
    intro t ht
    by_cases hall : ∀ v ∈ s.positiveIntervals, zeroRow s v .S₁
    · obtain ⟨h, hh, hc⟩ := zero_all_S₁_flanking s hb ha hall
      have he := ShortfallCases.single_S₁_correction h hh
      omega
    · push Not at hall
      obtain ⟨v, hv, hv₁⟩ := hall
      have hc := zero_mixed_S₁_comparison s hb ha h₀ t v ht hv hv₁
      omega
  have hnc : zeroAbsent s .deltaNC := by
    intro t ht
    have hc := ZeroB.zero_deltaNC_comparison s hb ha h₀ h₁ t ht
    omega
  have hα : zeroAbsent s .alpha := by
    intro t ht
    have hc := ZeroB.zero_alpha_comparison s hb ha h₀ h₁ t ht
    omega
  have hcl : zeroAbsent s .deltaCL := by
    intro t ht
    have hc := ZeroB.zero_deltaCL_comparison s hb ha h₀ h₁ hnc hα t ht
    exact ZeroB.zero_deltaCL_small s hb ha h₀ h₁ hnc hα t ht (by omega)
  have hall : ∀ t ∈ s.positiveIntervals, zeroRow s t .beta := by
    intro t ht
    obtain ⟨r, hr⟩ := zero_row_exhaustive s hb t ht
    cases r
    · exact (h₀ t hr).elim
    · exact (h₁ t hr).elim
    · exact (hα t hr).elim
    · exact (hnc t hr).elim
    · exact (hcl t hr).elim
    · exact hr
  have hc := ZeroB.zero_beta_comparison s hb ha hall
  exact ZeroB.zero_beta_small s hb ha hall (by omega)


end K3

#print axioms K3.shortfall_zero_case
