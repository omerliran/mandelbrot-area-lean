module

public import MandelbrotArea.LeafMassBasic

/-!
# An integral bound for the outer mass of selected leaves
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {J K : Set ℝ} {k : ℝ}

/-- The selected set need not be measurable. Compare its outer measure
with that of the superlevel set in the restricted measure. -/
public theorem outer_integral {f : ℝ → ℝ} (p : K ⊆ J) (m : volume J ≠ ⊤)
    (i : IntegrableOn f J) (a : ∀ t, 0 ≤ f t)
    (q : ∀ᵐ t ∂volume.restrict J, t ∈ K → k ≤ f t) :
    volume.real K * k ≤ ∫ t in J, f t := by
  rcases le_total k 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg h).trans (integral_nonneg a)
  have : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr m
  have c : volume.restrict J K ≤ volume.restrict J {t | k ≤ f t} := measure_mono_ae q
  rw [Measure.restrict_eq_self volume p] at c
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) c) h).trans
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall a) i k)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
