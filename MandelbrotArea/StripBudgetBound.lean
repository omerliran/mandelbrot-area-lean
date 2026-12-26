module

public import MandelbrotArea.StripBudgetBasic
import MandelbrotArea.ColumnBudgetBound

/-!
# A common bound for the strip weights over each physical point
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {H Q : ℂ → ℂ} {z : ℂ}

public theorem StripMap.physical_bound (h : StripMap H) (X : Side S)
    (c : Differentiable ℂ Q) (e : ∀ z ∈ band 1, Q (H z) = X.chart z)
    (p : z ∈ band 1) :
    stripWeight H z ≤ (density S.proj (Q (H z)) * ‖deriv Q (H z)‖ / π)^2 := by
  have eq : Q ∘ H =ᶠ[𝓝 z] X.chart := ((band_open 1).eventually_mem p).mono e
  have b := X.metric p
  rw [← e z p,← eq.deriv_eq,deriv_comp z (c _) (h.reg _ p).differentiableAt,
    norm_mul,← mul_assoc] at b
  rw [← mul_le_mul_iff_left₀ (h.positive p),h.cancel p,stripJac_in H p,div_pow,
    div_mul_eq_mul_div,← mul_pow,b]
  exact (one_le_div (sq_pos_of_pos Real.pi_pos)).mpr (bandDensity_ge p)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
