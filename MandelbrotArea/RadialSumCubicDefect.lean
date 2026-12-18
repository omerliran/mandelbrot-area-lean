module

public import MandelbrotArea.RadialSumCubicBounds
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
/-!
# A strict negative satellite correction at period three
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

open Three Reversion

public theorem cubic_upper : Periods.area 3 < π/54 - π/15000 := by
  have h := (Label.certified 4).2
  have e (a : Label) {b : ℝ} (t : ‖a.u‖ ≤ b) :
      (∑ i ∈ Finset.range 4, a.mass i) ≤ π*b^2 + 2*π*(b/24+1/200)^2 +
        3*π*(1/900)^2 + π/40000 := by
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,
      mass_zero]
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) t 2) Real.pi_pos.le)
      (mass_one a t)) (mass_two a)) (mass_three a)
  obtain ⟨r,g⟩ := real_label
  have a : (∑ i ∈ Finset.range 4, r.mass i) ≤ 18 * π / 100000 := by
    linarith [e r g,Real.pi_pos]
  let T := Finset.univ.erase r
  have b : (∑ a ∈ T, ∑ i ∈ Finset.range 4, a.mass i) ≤ 2*(912*π/100000) := by
    have m : T.card = 2 := by
      rw [show T = Finset.univ.erase r from rfl,
        Finset.card_erase_of_mem (Finset.mem_univ r),Finset.card_univ,three_labels]
    rw [← show (T.card:ℝ) = 2 by exact_mod_cast m,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun l _ ↦ by linarith [e l (center_bound l),Real.pi_pos]
  rw [Label.partialArea,← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at h
  change Periods.area 3 - ((∑ i ∈ Finset.range 4, r.mass i) +
    ∑ a ∈ T, ∑ i ∈ Finset.range 4, a.mass i) ≤ π*(16/225)^4 at h
  linarith [Real.pi_pos]

public theorem cubic_defect :
    (∑ U ∈ Collar.block 3, correction U) < -π/15000 := by
  rw [three_correction,← third_eq]
  linarith [cubic_upper]

end Affine

end
end MandelbrotArea.Periods.RadialSum
