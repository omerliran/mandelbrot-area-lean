module

public import MandelbrotArea.RadialSumLogDiskMass
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The slope of a summed log potential gives the exact radial sum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}

/-- One-sided derivative at the full multiplier radius, with
integration and the sum over every period already performed. -/
public theorem endpoint : HasDerivWithinAt total (volume.real attracting/π) (Iic 1) 1 := by
  have j (i : ℕ × ℕ) : Tendsto (fun t ↦ secant t i) (𝓝[Iic 1 \ {1}] 1) (𝓝 (mass i)) := by
    have u : Continuous fun t ↦ secant t i := by
      unfold secant
      fun_prop
    have v : secant 1 i = mass i := by simp [secant,mass]
    rw [← v]
    exact u.continuousWithinAt
  have a : ∀ᶠ t : ℝ in 𝓝[Iic 1 \ {1}] 1, 0 ≤ t ∧ t < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t h g
    exact ⟨le_of_lt g,lt_of_le_of_ne h.1 h.2⟩
  rw [hasDerivWithinAt_iff_tendsto_slope,← sum_mass.tsum_eq]
  refine (tendsto_tsum_of_dominated_convergence (f:=secant) sum_mass.summable j
    (a.mono fun t e ↦ secant_norm e.1 e.2.le)).congr' ?_
  exact a.mono fun t e ↦ (secant_sum e.1 e.2).tsum_eq

public theorem attracting_area :
    π * derivWithin total (Iic 1) 1 = volume.real attracting := by
  rw [endpoint.derivWithin (uniqueDiffWithinAt_Iic 1)]
  exact mul_div_cancel₀ _ Real.pi_pos.ne'

public theorem radial_sum :
    ∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w =
      ((-2 * (π * derivWithin total (Iic 1) 1) : ℝ) : ℂ) := by
  have h := moment_zero
  simp only [Periods.moment,pow_zero,one_mul] at h
  rw [attracting_area]
  push_cast
  exact h

end
end MandelbrotArea.Periods.RadialSum.LogDisk
