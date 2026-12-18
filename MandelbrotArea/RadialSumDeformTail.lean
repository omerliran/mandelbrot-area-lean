module

public import MandelbrotArea.RadialSumDeformCoarse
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
# Eliminating the cutoff in the hypergeometric limit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Deform

open Susceptibility
open Lauricella (K)
open Rotation

@[expose] public def Wide (q : ℕ) (z : ℂ) := 0 < q ∧ base/(q:ℝ)^2 * ‖z‖ ≤ 1/2

public theorem wide_eventual (z : ℂ) : ∀ᶠ q in atTop, Wide q z := by
  have y : Tendsto (fun q : ℕ ↦ (q:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have u := ((y.pow 2).const_mul base).mul_const ‖z‖
  rw [zero_pow (by decide : 2≠0),mul_zero,zero_mul] at u
  filter_upwards [eventually_gt_atTop 0,u.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with q t h
  refine ⟨t,?_⟩
  rw [div_eq_mul_inv,← inv_pow]
  exact le_of_lt h

public lemma wide_small (y : Wide q z) : ‖z‖/(q:ℝ)^2 * 4 < 1 := by
  have b : (4:ℝ) ≤ base := by norm_num [base]
  have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right b
    (sq_nonneg (q:ℝ))) (norm_nonneg z)
  rw [div_mul_eq_mul_div,mul_comm 4,← div_mul_eq_mul_div] at h
  exact lt_of_le_of_lt (h.trans y.2) (by norm_num)

@[expose] public def tail (q : ℕ) (z : ℂ) (m : ℕ) :=
  if 2*m < q then 0 else scaledMoment m q * z^m

public lemma tail_bound (h : Wide q z) (m : ℕ) :
    ‖tail q z m‖ ≤ (1/2:ℝ)^m := by
  rw [tail]
  split
  · rw [norm_zero]; positivity
  next y =>
    rw [norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_right (upper_tail h.1 (Nat.not_lt.mp y))
      (by positivity : 0 ≤ ‖z‖^m)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by unfold base; positivity) h.2 _

public lemma summable_tail (h : Wide q z) : Summable (tail q z) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)) (tail_bound h)

public lemma tail_limit (z : ℂ) :
    Tendsto (fun n ↦ ∑' m, tail (prime n) z m) atTop (𝓝 0) := by
  have h : ∀ m, Tendsto (fun n ↦ tail (prime n) z m) atTop (𝓝 0) := by
    intro m
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [prime_tendsto.eventually (eventually_gt_atTop (2*m))] with _ e
    rw [tail,ite_eq_left e]
  have y := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have u := tendsto_tsum_of_dominated_convergence y h
    ((prime_tendsto.eventually (wide_eventual z)).mono fun _ e ↦ tail_bound e)
  simpa only [tsum_zero] using u

@[expose] public def generating (q : ℕ) (z : ℂ) :=
  ∑' m : ℕ, scaledMoment m q * z^m

public theorem generating_sum (h : Wide q z) :
    HasSum (fun m : ℕ ↦ scaledMoment m q * z^m) (sumWindow q z + ∑' m, tail q z m) := by
  refine ((packet_sum q z).add (summable_tail h).hasSum).congr_fun fun m ↦ ?_
  unfold tail
  split <;> simp

public theorem generating_limit (z : ℂ) :
    Tendsto (fun n ↦ generating (prime n) z) atTop
      (𝓝 (Complex.regularizedHGFun 0 {1} z - 2)) := by
  have t := (window_limit z).add (tail_limit z)
  rw [add_zero] at t
  refine t.congr' ?_
  filter_upwards [prime_tendsto.eventually (wide_eventual z)] with n h
  exact (generating_sum h).tsum_eq.symm

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
