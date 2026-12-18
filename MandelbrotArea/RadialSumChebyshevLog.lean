module

public import MandelbrotArea.RadialSumChebyshevRate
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
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# A logarithmic primitive of the multiplier trace on the closed disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Chebyshev

open Susceptibility
open Lauricella (K)

open LogMean.Post (logLine line_coeff)

public lemma slit (h : ‖a‖ < 1) (l : ‖w‖ ≤ 1) : 1-a*w ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_neg,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) l).trans_lt h

public lemma line_sum (h : ‖a‖ < 1) (l : ‖w‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ -(a*w)^(k+1)/(k+1:ℂ)) (logLine a w) := by
  have v : AnalyticOnNhd ℂ (logLine a) (closedBall 0 1) := by
    intro z e
    exact (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)).clog
      (slit h (mem_closedBall_zero_iff.mp e))
  obtain ⟨δ,t,b⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open
    (isOpen_analyticAt ℂ (logLine a)) (fun z e ↦ v z e)
  rw [thickening_closedBall t zero_le_one] at b
  have g : AnalyticOnNhd ℂ (logLine a) (ball 0 (δ+1)) := fun _ e ↦ b e
  have e : HasSum (fun k ↦ coeff (logLine a) k * w^k) (logLine a w) := by
    refine (Complex.hasSum_taylorSeries_on_ball g.differentiableOn
      (mem_ball_zero_iff.mpr (l.trans_lt (lt_add_of_pos_left _ t)))).congr_fun fun i ↦ ?_
    simp only [coeff,sub_zero,smul_eq_mul]
    ring
  have y := (hasSum_nat_add_iff' 1).mpr e
  rw [Finset.sum_range_one,Reversion.zero,show logLine a 0 = 0 by simp [logLine],
    zero_mul,sub_zero] at y
  refine y.congr_fun fun i ↦ ?_
  rw [div_eq_iff (by exact_mod_cast Nat.succ_ne_zero i),mul_pow]
  linear_combination -w^(i+1)*line_coeff a i

public lemma line_derivative (h : 1 < ‖a‖) (l : ‖w‖ ≤ 1) :
    HasDerivAt (logLine a⁻¹) (-(a-w)⁻¹) w := by
  have t : ‖a⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  have b : a ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h)
  have d : a-w ≠ 0 := sub_ne_zero.mpr fun e ↦ l.not_gt (e ▸ h)
  refine ((((hasDerivAt_id' w).const_mul a⁻¹).const_sub 1).clog (slit t l)).congr_deriv ?_
  rw [mul_one,show 1-a⁻¹*w = (a-w)/a by field_simp]
  field_simp

@[expose] public def primitive (p : ℕ) (c w : ℂ) :=
  (∑ z ∈ exactPoints c p, logLine (mulAt c z p)⁻¹ w) / (p:ℂ)

public theorem primitive_deriv (h : Repelling c) (t : 0 < p) (l : ‖w‖ ≤ 1) :
    HasDerivAt (primitive p c) (-Exterior.block p c w) w := by
  have e (z : ℂ) (d : z ∈ exactPoints c p) := line_derivative (repels h t (exact_fixed d)) l
  refine ((HasDerivAt.fun_sum e).div_const (p:ℂ)).congr_deriv ?_
  rw [Finset.sum_neg_distrib,← Exterior.resolvent,← formula h t l,
    neg_div,mul_div_cancel_left₀ _ (by exact_mod_cast t.ne')]

public theorem primitive_series (h : Repelling c) (t : 0 < p) (l : ‖w‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ -exactPower p (k+1) c * w^(k+1)/(k+1:ℂ) / (p:ℂ))
      (primitive p c w) := by
  have e (z : ℂ) (d : z ∈ exactPoints c p) :=
    line_sum (a:=(mulAt c z p)⁻¹) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (repels h t (exact_fixed d))) l
  refine ((hasSum_sum e).div_const (p:ℂ)).congr_fun fun k ↦ ?_
  simp only [exactPower,mul_pow,neg_mul,Finset.sum_mul,← Finset.sum_div,Finset.sum_neg_distrib]

end TracePair.Chebyshev

end
end MandelbrotArea.Periods.RadialSum
