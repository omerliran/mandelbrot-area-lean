module

public import MandelbrotArea.OpenCapBasic

/-!
# Continuity of the radial straightening of a cap

The factor multiplying the path has norm at most one, including at
the corner where the denominator vanishes.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {γ : C(I,ℂ)}

public theorem cap_deform_cont (a : γ 0 = 0) : Continuous (capDeform γ) := by
  have m : Continuous (fun q : I × I => max q.1 q.2) := continuous_fst.max continuous_snd
  have c : Continuous (fun q : I × I => γ (max q.1 q.2)) := γ.continuous.comp m
  refine continuous_iff_continuousAt.mpr fun q => ?_
  by_cases e : (max q.1 q.2).val = 0
  · have h : max q.1 q.2 = 0 := Subtype.ext e
    have z : capDeform γ q = 0 := by rw [capDeform,h,a,mul_zero]
    have l := c.tendsto q
    rw [h,a] at l
    rw [ContinuousAt,z,tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun u => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp l)
    rw [capDeform,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg u.2.property.1 (max u.1 u.2).property.1)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (div_le_one_of_le₀ (show u.2 ≤ max u.1 u.2 from le_max_right _ _) (max u.1 u.2).property.1)
  have r : ContinuousAt (fun u : I × I => u.2.val / (max u.1 u.2).val) q :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.div
      (continuous_subtype_val.comp m).continuousAt e
  exact (Complex.continuous_ofReal.continuousAt.comp r).mul c.continuousAt

end MandelbrotArea.Periods.Renorm.Coverage.Surface
