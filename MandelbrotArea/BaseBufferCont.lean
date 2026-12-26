module

public import MandelbrotArea.BaseBufferBasic

/-!
# Continuity of the cumulative outer length of a base
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {V : Set ℝ}

public theorem left_cont (m : volume V ≠ ⊤) :
    Continuous (fun a : ℝ => volume.real (V ∩ Iic a)) := by
  refine (LipschitzWith.of_le_add ?_).continuous
  intro a b
  have sub : V ∩ Iic a ⊆ (V ∩ Iic b) ∪ Ioc b a := by
    rintro x ⟨v, h⟩
    rcases le_or_gt x b with e | e
    · exact .inl ⟨v, e⟩
    · exact .inr ⟨e, h⟩
  have fin : volume ((V ∩ Iic b) ∪ Ioc b a) ≠ ⊤ :=
    measure_union_ne_top (measure_ne_top_of_subset inter_subset_left m)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  refine (measureReal_mono sub fin).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  rw [Real.volume_real_Ioc, Real.dist_eq]
  exact max_le (le_abs_self _) (abs_nonneg _)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
