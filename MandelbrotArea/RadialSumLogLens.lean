module

public import MandelbrotArea.RadialSumLogDouble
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
# A quadratic rational test adapted to the exterior of the main cardioid
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

public lemma cardioid_constraint (h : c ∉ Interior.cardioid) :
    2 * ‖1-4*c‖ ≤ ‖4*c‖^2 - 1 := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (1-4*c) zero_lt_two
  have a : 1 ≤ ‖1-v‖ := by
    by_contra! r
    apply h
    refine ⟨1-v,mem_ball_zero_iff.mpr r,?_⟩
    rw [Interior.parameter]
    linear_combination -hv/4
  have b : 1 ≤ ‖1+v‖ := by
    by_contra! r
    apply h
    refine ⟨1+v,mem_ball_zero_iff.mpr r,?_⟩
    rw [Interior.parameter]
    linear_combination -hv/4
  have z : 0 ≤ (‖1-v‖^2-1)*(‖1+v‖^2-1) := mul_nonneg
    (by nlinarith) (by nlinarith)
  rw [← hv,show 4*c=1-v^2 by linear_combination hv,norm_pow]
  rw [Complex.sq_norm,Complex.sq_norm]
  rw [Complex.sq_norm,Complex.sq_norm] at z
  norm_num [Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im] at z ⊢
  linarith

public lemma lens_small (e : 2 * ‖1-z‖ ≤ ‖z‖^2 - 1) (b : ‖z‖ ≤ 3) :
    9 * ‖2-3*z‖ ≤ 11 * ‖z‖^2 := by
  have t : ‖2-3*z‖^2 = 3*‖z‖^2 - 2 + 6*‖1-z‖^2 := by
    norm_num [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  have y : ‖z‖^4 ≤ 81 := by
    exact (pow_le_pow_left₀ (norm_nonneg _) b 4).trans_eq (by norm_num)
  have s := pow_le_pow_left₀ (by positivity) e 2
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith

public lemma lens_large (b : 3 ≤ ‖z‖) : 9 * ‖2-3*z‖ ≤ 11 * ‖z‖^2 := by
  have t := norm_sub_le (2:ℂ) (3*z)
  norm_num [norm_mul] at t
  nlinarith

/-- A quadratic in 1/c bounded by one outside the main cardioid. -/
@[expose] public def lens (c : ℂ) := 27/44 * pole 0 c + 9/88 * doublePole 0 c

public theorem lens_bound (h : c ∉ Interior.cardioid) : ‖lens c‖ ≤ 1 := by
  have a := cardioid_constraint h
  have u : c ≠ 0 := by intro e; norm_num [e] at a
  have t : 9 * ‖2-3*(4*c)‖ ≤ 11 * ‖4*c‖^2 :=
    (le_total _ _).elim (lens_small a) lens_large
  have d : 4*c ≠ 0 := mul_ne_zero (by norm_num) u
  rw [show lens c = 9*(2-3*(4*c))/(11*(4*c)^2) by
    unfold lens doublePole pole; rw [zero_sub]; field_simp; ring,
    norm_div,div_le_iff₀ (norm_pos_iff.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ d))),
    one_mul,norm_mul,norm_mul (11:ℂ),norm_pow]
  simpa only [Complex.norm_ofNat] using t

public theorem lens_schur (t : 1 < period U) :
    Schur (fun w ↦ lens (extended U w)) := by
  constructor
  · intro w r
    have v := mem_ball_zero_iff.mp r
    have b := (pole_analytic (chart_ne t v).symm).comp (analyticChart U v)
    exact ((analyticAt_const.fun_mul b).fun_add
      (analyticAt_const.fun_mul (b.fun_mul b))).differentiableAt.differentiableWithinAt
  exact fun _ h ↦ lens_bound (not_cardioid t (mem_ball_zero_iff.mp h))

end LogMean

end
end MandelbrotArea.Periods.RadialSum
