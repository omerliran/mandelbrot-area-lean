module

public import MandelbrotArea.RadialSumHyperNear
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
# Absolute bounds beyond the hypergeometric window
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Hyper

open Susceptibility Rotation Forward Transfer Deform Band
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

@[expose] public def Ready (q : ℕ) := q.Prime ∧ 5 ≤ q ∧ Disk.rate q ≤ 65/4 ∧
  (6:ℝ)^q ≤ Forward.choose q ∧ size q ≤ 1

public theorem ready : ∀ᶠ n in atTop, Ready (Deform.prime n) := by
  have b := prime_tendsto.eventually ((relative_tendsto 0).eventually_lt_const zero_lt_one)
  filter_upwards [prime_tendsto.eventually (eventually_ge_atTop 5),b,
    prime_tendsto.eventually (Disk.rate_limit.eventually_lt_const (by norm_num : (16:ℝ)<65/4)),
    prime_tendsto.eventually (size_limit.eventually_lt_const zero_lt_one)] with n t e l h
  rw [Forward.relative,pow_zero,one_mul,div_lt_one (choose_pos _)] at e
  exact ⟨is_prime n,t,l.le,e.le,h.le⟩

public lemma rate_bound (t : Ready q) (h : q ≤ 4*r) (l : ‖b‖ ≤ 1/1024) :
    Disk.rate q^(q+r) / Forward.choose q * ‖b‖^r ≤ (9/10:ℝ)^r := by
  have u := Disk.rate_pos t.1.pos
  refine (mul_le_mul (div_le_div₀ (by positivity) (pow_le_pow_left₀ u.le t.2.2.1 _)
    (by positivity) t.2.2.2.1) (pow_le_pow_left₀ (norm_nonneg b) l _) (by positivity)
    (by positivity)).trans ?_
  rw [pow_add,mul_div_right_comm,←div_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ (65/4)/6) h) (by positivity)) (by positivity)).trans ?_
  rw [pow_mul,←mul_pow,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

@[expose] public def price : ℝ := 452*4^5*5^10

public lemma far_actual (t : Ready q) (h : q ≤ 4*r) (l : ‖b‖ ≤ 1/1024) :
    ‖actual q r * b^r‖ ≤ price * (r:ℝ)^15 * (9/10:ℝ)^r := by
  have y : (q:ℝ) ≤ 4*r := by exact_mod_cast h
  have a : (↑(q+r):ℝ) ≤ 5*r := by exact_mod_cast (show q+r ≤ 5*r by omega)
  have u := Disk.rate_pos t.1.pos
  have d := choose_pos q
  rw [norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right (actual_bound t.1 _) (by positivity)).trans ?_
  rw [mul_div_assoc,mul_assoc (452 * _ * _)]
  refine mul_le_mul ?_ (rate_bound t h l) (by positivity) (by unfold price;positivity)
  calc
    _ ≤ 452*(4*(r:ℝ))^5 * (5*(r:ℝ))^10 := by gcongr
    _ = _ := by rw [price];ring

public lemma far_target (t : 0 < q) (h : q ≤ 4*r) (l : ‖b‖ ≤ 1/1024) :
    ‖target q r * b^r‖ ≤ (1/2:ℝ)^r := by
  have y : D q r ≤ 64^r := by
    have u : D q r ≤ 2^(q+r-1+r) := by rw [D_eq];exact_mod_cast Nat.choose_le_two_pow _ _
    rw [show (64:ℝ)=2^6 by norm_num,←pow_mul]
    exact u.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [norm_mul,norm_pow]
  refine (mul_le_mul ((target_bound t _).trans (mul_le_mul_of_nonneg_left y (by positivity)))
    (pow_le_pow_left₀ (norm_nonneg b) l _) (by positivity) (by positivity)).trans ?_
  rw [←mul_pow,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

@[expose] public def allowance (r : ℕ) := price * (r:ℝ)^15 * (9/10:ℝ)^r + (1/2:ℝ)^r

public lemma allowance_sum : Summable allowance := by
  have h : ‖(9/10:ℝ)‖ < 1 := by norm_num
  have y := ((summable_pow_mul_geometric_of_norm_lt_one 15 h).mul_left price).add
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  exact y.congr fun _ ↦ by rw [allowance,mul_assoc]

public theorem dominated (t : Ready q) (l : ‖b‖ ≤ 1/1024) (r : ℕ) :
    ‖gap q r * b^r‖ ≤ allowance r := by
  rw [allowance]
  rcases le_total (4*r) q with a|a
  · refine le_add_of_nonneg_of_le (by unfold price;positivity) ?_
    exact (near_bound ⟨t.1,t.2.1,a⟩ l).trans (mul_le_of_le_one_left (by positivity) t.2.2.2.2)
  rw [gap,sub_mul]
  exact (norm_sub_le _ _).trans (add_le_add (far_actual t a l) (far_target t.1.pos a l))

public theorem gap_limit {z : ℕ → ℂ} (l : ∀ᶠ n in atTop, ‖z n‖ ≤ 1/1024) :
    Tendsto (fun n ↦ ∑' r, gap (Deform.prime n) r * z n ^ r) atTop (𝓝 0) := by
  have h (r : ℕ) : Tendsto (fun n ↦ gap (Deform.prime n) r * z n ^ r) atTop (𝓝 0) := by
    have y := (size_limit.comp prime_tendsto).mul_const ((1/2:ℝ)^r)
    rw [zero_mul] at y
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ y)
    filter_upwards [l,Band.window r] with n a e
    exact near_bound e a
  have u := tendsto_tsum_of_dominated_convergence allowance_sum h
    (show ∀ᶠ n in atTop, ∀ r, ‖gap (Deform.prime n) r * z n ^ r‖ ≤ allowance r from by
      filter_upwards [l,ready] with n a e
      exact dominated e a)
  rwa [tsum_zero] at u

end TracePair.Hyper

end
end MandelbrotArea.Periods.RadialSum
