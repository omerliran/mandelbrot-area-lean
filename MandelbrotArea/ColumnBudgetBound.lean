module

public import MandelbrotArea.ColumnBudgetBasic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A uniform lower bound for the hyperbolic area of a strip region
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {z : ℂ} {U : Set ℂ}

public theorem bandDensity_ge (m : z ∈ band 1) : π^2 ≤ bandDensity z ^ 2 := by
  have s := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos m.1)
    (mul_lt_of_lt_one_right Real.pi_pos m.2)
  exact pow_le_pow_left₀ Real.pi_pos.le ((le_div_iff₀ s).mpr
    (mul_le_of_le_one_right Real.pi_pos.le (Real.sin_le_one _))) 2

/-- Integrability of the squared strip density also controls the
constant lower bound on the same measurable region. -/
public theorem band_mass (b : U ⊆ band 1)
    (h : IntegrableOn (fun z => bandDensity z ^ 2) U) (m : MeasurableSet U) :
    π^2 * volume.real U ≤ ∫ z in U, bandDensity z ^ 2 := by
  have c : IntegrableOn (fun _ => π^2) U := by
    refine Integrable.mono' h aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem m] with z i
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact bandDensity_ge (b i)
  have lower := setIntegral_mono_on c h m fun _ i => bandDensity_ge (b i)
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at lower

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
