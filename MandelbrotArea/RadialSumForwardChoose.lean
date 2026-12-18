module

public import MandelbrotArea.RadialSumForwardResponse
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
# A lower bound on the binomial scale of the inner expansion
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Forward

open Susceptibility
open Lauricella (K)

public lemma factorials (t : 0 < q) :
    choose q * (q-1).factorial * (2*q).factorial = ((3*q-1).factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial
    (show q-1 ≤ q+2*(q-1)+1 by omega)
  rw [show q+2*(q-1)+1-(q-1)=2*q by omega,show q+2*(q-1)+1=3*q-1 by omega] at h
  rw [choose,show q+2*(q-1)+1=3*q-1 by omega]
  exact_mod_cast h

public theorem choose_recurrence (t : 0 < q) :
    choose (q+1) * ((2*(q:ℝ)+2)*(2*q+1)) =
      choose q * (3*(3*q+2)*(3*q+1)) := by
  have h := factorials (Nat.succ_pos q)
  have y := factorials t
  have u : q.factorial = q*(q-1).factorial := by
    simpa only [Nat.sub_add_cancel t] using Nat.factorial_succ (q-1)
  have a : (3*q).factorial = (3*q)*(3*q-1).factorial := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 3*q)] using Nat.factorial_succ (3*q-1)
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,show 3*(q+1)-1=3*q+1+1 by omega,
    show 2*(q+1)=2*q+1+1 by omega,Nat.factorial_succ (3*q+1),Nat.factorial_succ (3*q),
    Nat.factorial_succ (2*q+1),Nat.factorial_succ (2*q),a,u] at h
  push_cast at h
  rw [← y] at h
  apply mul_right_cancel₀ (show (q:ℝ)*(q-1).factorial*(2*q).factorial ≠ 0 by positivity)
  linear_combination h

public lemma growth_step (t : 10 ≤ q) : choose q * (25/4:ℝ) ≤ choose (q+1) := by
  have b : (10:ℝ) ≤ q := by exact_mod_cast t
  apply le_of_mul_le_mul_right _ (show 0 < (2*(q:ℝ)+2)*(2*q+1) by positivity)
  rw [choose_recurrence (by omega),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (choose_pos _).le
  nlinarith [sq_nonneg ((q:ℝ)-10)]

public theorem power_bound (t : 10 ≤ q) :
    choose 10 * (25/4:ℝ)^q ≤ choose q * (25/4:ℝ)^10 := by
  induction q,t using Nat.le_induction with
  | base => exact le_rfl
  | succ q t ih =>
    rw [pow_succ,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ih (by norm_num)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (growth_step t) (by positivity)

@[expose] public def relative (n q : ℕ) : ℝ := (q:ℝ)^n * (6:ℝ)^q / choose q

public theorem relative_tendsto (n : ℕ) : Tendsto (relative n) atTop (𝓝 0) := by
  have y := (tendsto_pow_const_mul_const_pow_of_lt_one n (by norm_num : (0:ℝ) ≤ 24/25)
    (by norm_num)).mul_const ((25/4:ℝ)^10 / choose 10)
  rw [zero_mul] at y
  refine squeeze_zero' (Eventually.of_forall fun q ↦ div_nonneg (by positivity)
    (choose_pos _).le) ?_ y
  filter_upwards [eventually_ge_atTop 10] with q t
  have h := choose_pos q
  have e := choose_pos 10
  rw [relative,show (24/25:ℝ)=6/(25/4) by norm_num,div_pow]
  field_simp
  have z := power_bound t
  linarith only [z]

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
