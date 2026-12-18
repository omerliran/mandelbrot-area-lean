module

public import MandelbrotArea.RadialSumBandTail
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
# An exponential at inverse distance proportional to the prime
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Band

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

@[expose] public def allowance (z : ℂ) (r : ℕ) :=
  2 * ((16*‖z‖)^r / r.factorial) + 52*(1/2:ℝ)^r

public lemma allowance_sum (z : ℂ) : Summable (allowance z) :=
  ((Real.summable_pow_div_factorial (16*‖z‖)).mul_left 2).add
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 52)

public lemma term_limit (z : ℂ) (r : ℕ) :
    Tendsto (fun n ↦ normalized (Deform.prime n) r * z^r) atTop
      (𝓝 ((9/2 * z)^r / r.factorial)) := by
  have h := (coefficient_limit r).mul_const (z^r)
  rwa [div_mul_eq_mul_div,←mul_pow] at h

public lemma allowance_bound (z : ℂ) :
    ∀ᶠ n in atTop, ∀ r, ‖normalized (Deform.prime n) r * z^r‖ ≤ allowance z r := by
  filter_upwards [prime_tendsto.eventually small_event,
    prime_tendsto.eventually (large_event z),prime_tendsto.eventually (eventually_ge_atTop 5)]
    with n e l u r
  rw [norm_mul,norm_pow,allowance]
  by_cases h : 4*r ≤ Deform.prime n
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_right (small_bound ⟨is_prime n,u,h⟩ e)
      (by positivity : 0 ≤ ‖z‖^r)).trans_eq ?_
    rw [mul_pow]
    ring
  refine le_add_of_nonneg_of_le (by positivity) ?_
  refine (mul_le_mul_of_nonneg_right (large_bound (is_prime n) (Nat.le_of_not_ge h))
    (by positivity : 0 ≤ ‖z‖^r)).trans ?_
  rw [mul_assoc,←mul_pow]
  have a : 0 < base := by unfold base; positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l r) (by norm_num)

public theorem generating_limit (z : ℂ) :
    Tendsto (fun n ↦ ∑' r, normalized (Deform.prime n) r * z^r) atTop
      (𝓝 (Complex.exp (9/2*z))) := by
  rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
  exact tendsto_tsum_of_dominated_convergence (allowance_sum z) (term_limit z) (allowance_bound z)

public theorem generating_eq (q : ℕ) (z : ℂ) :
    ∑' r, normalized q r * z^r = Inner.core q (z/q) := by
  rw [Inner.core,Inner.shifted,←tsum_mul_left,←tsum_div_const]
  refine tsum_congr fun r ↦ ?_
  rw [normalized,div_pow]
  ring

public theorem exponential_limit (z : ℂ) :
    Tendsto (fun n ↦ Inner.core (Deform.prime n) (z / Deform.prime n)) atTop
      (𝓝 (Complex.exp (9/2*z))) := by
  simpa only [generating_eq] using generating_limit z

public theorem inner_limit (h : z ≠ 0) :
    Tendsto (fun n ↦ Inner.normalized (Deform.prime n) (z / Deform.prime n)) atTop
      (𝓝 (Complex.exp (9/2*z))) := by
  have a := (((inverse_nat.comp prime_tendsto).const_mul z).norm).mul_const (256:ℝ)
  rw [mul_zero,norm_zero,zero_mul] at a
  refine (exponential_limit z).congr' ?_
  filter_upwards [a.eventually_lt_const zero_lt_one] with n e
  have b : (Deform.prime n:ℂ) ≠ 0 := by exact_mod_cast (is_prime n).ne_zero
  have d := div_ne_zero h b
  have y : ‖z / Deform.prime n‖ * 256 < 1 := by rw [div_eq_mul_inv];exact e
  have i := Inner.transform_eq (is_prime n) y
  have u : (Forward.choose (Deform.prime n):ℂ) ≠ 0 := by exact_mod_cast (choose_pos _).ne'
  rw [Inner.core,Inner.normalized,neg_mul,neg_mul,←mul_neg,i]
  field_simp

end TracePair.Band

end
end MandelbrotArea.Periods.RadialSum
