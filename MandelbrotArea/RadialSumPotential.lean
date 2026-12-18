module

public import MandelbrotArea.RadialSumSource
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
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A geometrically convergent correction without any summability assumption on the derivative boundary values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine.Flow

@[expose] public def impulse := signal charts

@[expose] public def localTerm := ‖errors‖^2 + 2*inner ℝ errors seed

public lemma local_eq : localTerm = ‖impulse‖^2 - π*base := by
  rw [localTerm,errors,norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq,seed_norm,impulse]
  ring

public theorem correction_potential :
    (∑' U, correction U) = localTerm + 2*∑' n, correlation impulse n := by
  rw [local_eq,correction_total.tsum_eq,← charts_norm,Flow.potential,impulse]
  ring

public lemma norm_limit : ‖charts‖^2 ≤ 5*π/8 := by
  rw [charts_norm]
  have e : volume.real attracting ≤ volume.real M := measureReal_mono all_subset Interior.finite_M
  have p : 0 ≤ F 1 := by
    rw [F,Damped.series]
    exact tsum_nonneg fun i ↦ by unfold MandelbrotArea.weight; positivity
  rw [area_endpoint] at e
  linarith [mul_nonneg Real.pi_pos.le p]

public lemma impulse_bound : ‖impulse‖ ≤ 3/2 * ‖charts‖ := by
  apply (norm_sub_le _ _).trans
  rw [shift_size]
  linarith [mul_le_mul_of_nonneg_right ratio_half.le (norm_nonneg charts)]

@[expose] public def firstLags (n : ℕ) :=
  localTerm + 2*∑ i ∈ Finset.range n, correlation impulse i

public theorem lags_bound (n : ℕ) :
    ‖(∑' U, correction U) - firstLags n‖ ≤ 15*π/8 * ratio^(n+1) := by
  have a : (∑' U, correction U) - firstLags n =
      (1-factor)*‖charts‖^2 -
        (‖signal charts‖^2 + 2*∑ i ∈ Finset.range n, correlation (signal charts) i) := by
    rw [correction_total.tsum_eq,← charts_norm,firstLags,local_eq,impulse]
    ring
  rw [a]
  refine (lag_error charts n).trans ?_
  have b : ‖signal charts‖ * ‖charts‖ ≤ 15*π/16 := by
    apply (mul_le_mul_of_nonneg_right impulse_bound (norm_nonneg charts)).trans
    linarith only [norm_limit]
  linarith only [mul_le_mul_of_nonneg_right b (pow_nonneg ratio_nonneg (n+1))]

@[expose] public def approximation (n : ℕ) :=
  constantPart + firstLags n/(1-factor)

public theorem approximate (n : ℕ) :
    ‖volume.real attracting - approximation n‖ ≤ 5*π/2 * ratio^(n+1) := by
  have l : 0 < 1-factor := sub_pos.mpr factor_lt_one
  have b : fourth/(2*fourth-apery) = 1/(1-factor) := by
    have h := denominator
    have v := positive
    rw [div_eq_div_iff h.ne' l.ne',factor]
    field_simp
    ring
  rw [approximation,finite_part,b,one_div,inv_mul_eq_div,add_sub_add_left_eq_sub,
    ← sub_div,norm_div,Real.norm_of_nonneg l.le,div_le_iff₀ l]
  apply (lags_bound n).trans
  have h := mul_le_mul_of_nonneg_left factor_quarter.le
    (mul_nonneg Real.pi_pos.le (pow_nonneg ratio_nonneg (n+1)))
  linarith only [h]

public theorem unweighted :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((constantPart + fourth/(2*fourth-apery) *
        (localTerm + 2*∑' n, correlation impulse n) : ℝ) : ℂ) := by
  rw [Affine.unweighted,correction_potential]

end Affine.Flow

end
end MandelbrotArea.Periods.RadialSum
