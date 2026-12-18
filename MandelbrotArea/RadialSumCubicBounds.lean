module

public import MandelbrotArea.RadialSumCubicSlope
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
# The first three Taylor coefficients and a small uniform fourth bound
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

public lemma coeff_zero (a : Label) : cubicCoeff a.x a.y a.u a.v 0 = a.u := by
  norm_num [cubicCoeff,part,trinomial,Finset.sum_range_succ]

public lemma coeff_one (a : Label) :
    cubicCoeff a.x a.y a.u a.v 1 = a.u*a.x + a.v/2 := by
  norm_num [cubicCoeff,part,trinomial,Finset.sum_range_succ,Nat.choose]
  ring

public lemma coeff_two (a : Label) :
    cubicCoeff a.x a.y a.u a.v 2 = a.u*(2*a.x^2+a.y) + a.v*a.x := by
  norm_num [cubicCoeff,part,trinomial,Finset.sum_range_succ,Nat.choose]
  ring

public lemma mass_zero (a : Label) : a.mass 0 = π * ‖a.u‖^2 := by
  simp [Label.mass,coeff_zero]

public lemma mass_one (a : Label) {b : ℝ} (u : ‖a.u‖ ≤ b) :
    a.mass 1 ≤ 2*π*(b/24 + 1/200)^2 := by
  rw [Label.mass,coeff_one]
  have h : ‖a.u*a.x+a.v/2‖ ≤ b/24 + 1/200 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_div,show ‖(2:ℂ)‖=2 by norm_num]
    linarith [mul_le_mul u a.x_bound (norm_nonneg _) ((norm_nonneg _).trans u),a.v_bound]
  norm_num
  rw [mul_comm π 2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)

public lemma mass_two (a : Label) : a.mass 2 ≤ 3*π*(1/900)^2 := by
  rw [Label.mass,coeff_two]
  have g : ‖2*a.x^2+a.y‖ ≤ 2*(1/24)^2+1/300 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow,show ‖(2:ℂ)‖=2 by norm_num]
    linarith [pow_le_pow_left₀ (norm_nonneg _) a.x_bound 2,a.small.2]
  have h : ‖a.u*(2*a.x^2+a.y) + a.v*a.x‖ ≤ 1/900 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    linarith [mul_le_mul (center_bound a) g (norm_nonneg _) (by norm_num),
      mul_le_mul a.v_bound a.x_bound (norm_nonneg _) (by norm_num)]
  norm_num
  rw [mul_comm π 3]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  convert (pow_le_pow_left₀ (norm_nonneg _) h 2) using 1
  norm_num

public lemma mass_three (a : Label) : a.mass 3 ≤ π/40000 := by
  rw [Label.mass]
  have e := a.coefficient_bound 3
  have h : ‖cubicCoeff a.x a.y a.u a.v 3‖ ≤ 1/400 := by norm_num at e; linarith
  have t := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h 2) Real.pi_pos.le
  norm_num
  linarith

end Affine

end
end MandelbrotArea.Periods.RadialSum
