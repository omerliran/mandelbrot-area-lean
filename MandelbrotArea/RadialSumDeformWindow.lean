module

public import MandelbrotArea.RadialSumDeformHypergeometric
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
# Hypergeometric evaluation of the growing prime window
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

public lemma bessel_sum (z : ℂ) : HasSum (fun m : ℕ ↦ z^m / (m.factorial:ℂ)^2)
    (Complex.regularizedHGFun 0 {1} z) := by
  rw [bessel_formula]
  suffices h : Summable (fun m : ℕ ↦ z^m / (m.factorial:ℂ)^2) from h.hasSum
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z‖) fun m ↦ ?_
  rw [norm_div,norm_pow,norm_pow,Complex.norm_natCast]
  have d : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_self_pow₀ d (by decide))

@[expose] public def packet (q : ℕ) (z : ℂ) (m : ℕ) :=
  if 2*(m+1) < q then scaledMoment (m+1) q * z^(m+1) else 0

@[expose] public def sumWindow (q : ℕ) (z : ℂ) :=
  scaled q + ∑' m : ℕ, packet q z m

public lemma packet_limit (z : ℂ) (m : ℕ) :
    Tendsto (fun n ↦ packet (prime n) z m) atTop
      (𝓝 (z^(m+1)/((m+1).factorial:ℂ)^2)) := by
  have h := (band_limit m).mul_const (z^(m+1))
  rw [one_div,mul_comm,← div_eq_mul_inv] at h
  refine h.congr' ?_
  filter_upwards [prime_tendsto.eventually (eventually_gt_atTop (2*(m+1)))] with n t
  rw [packet,ite_eq_left t]

public lemma packet_bound (z : ℂ) (t : q.Prime) (u : Odd q) (m : ℕ) :
    ‖packet q z m‖ ≤ (constant*‖z‖) * ((constant*‖z‖)^m / m.factorial) := by
  have y : 0 < constant := by unfold constant; positivity
  rw [packet]
  split
  next h =>
    rw [norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_right (uniform_bound t u h) (by positivity :
      0 ≤ ‖z‖^(m+1))).trans_eq ?_
    ring
  rw [norm_zero]
  positivity

public theorem window_limit (z : ℂ) :
    Tendsto (fun n ↦ sumWindow (prime n) z) atTop
      (𝓝 (Complex.regularizedHGFun 0 {1} z - 2)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (bessel_sum z)
  rw [Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,div_one] at h
  have v := (Real.summable_pow_div_factorial (constant*‖z‖)).mul_left (constant*‖z‖)
  have u := tendsto_tsum_of_dominated_convergence v (packet_limit z)
    (show ∀ᶠ n in atTop, ∀ m, ‖packet (prime n) z m‖ ≤
      (constant*‖z‖)*((constant*‖z‖)^m/m.factorial) from by
        filter_upwards [prime_tendsto.eventually (eventually_gt_atTop 2)] with n t
        exact packet_bound z (is_prime n) ((is_prime n).odd_of_ne_two t.ne'))
  rw [h.tsum_eq] at u
  have e := scaled_limit.add u
  rw [show -1+(Complex.regularizedHGFun 0 {1} z-1)=Complex.regularizedHGFun 0 {1} z-2 by ring] at e
  exact e

public theorem packet_sum (q : ℕ) (z : ℂ) :
    HasSum (fun m : ℕ ↦ if 2*m < q then scaledMoment m q * z^m else 0)
      (sumWindow q z) := by
  rcases Nat.eq_zero_or_pos q with rfl|b
  · simp [sumWindow,scaled,packet]
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one,mul_zero,ite_eq_left b,pow_zero,mul_one,
    show scaledMoment 0 q = scaled q by simp [scaledMoment,scaled],
    sumWindow,add_sub_cancel_left]
  have t : Summable (packet q z) := by
    refine summable_of_ne_finset_zero (s:=Finset.range q) fun m e ↦ ?_
    rw [Finset.mem_range] at e
    rw [packet,ite_eq_right (by omega)]
  exact t.hasSum

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
