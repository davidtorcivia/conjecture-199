/- k3hand/sec2_structure.tex: the shortfall theorem, assembled from the two cases. -/
import K3.ShortfallCore
import K3.ShortfallSat
import K3.ShortfallZero
namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

-- thm:s-shortfall, sec2_structure.tex:133–137.
theorem component_weight_shortfall (s : Setup G) :
    ∃ H ∈ s.Hs, weight G H < s.b H := by
  by_contra hn
  have hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H := by
    intro H hH
    by_contra hlt
    exact hn ⟨H, hH, by omega⟩
  by_cases ha : s.saturated = ∅
  · exact shortfall_zero_case s hb ha
  · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr ha
    exact shortfall_saturated_case s hb u hu
end K3

#print axioms K3.component_weight_shortfall
