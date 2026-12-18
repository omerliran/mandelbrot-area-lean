module

public import MandelbrotArea.RadialSumLogCubicTangent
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
# A trilogarithm for the principal part of the cubic projection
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

namespace Cubic

@[expose] public def third (x : ℝ) (n : ℕ) := x^n/(n:ℝ)^3

/-- The classical real trilogarithm on the open unit interval. -/
@[expose] public def trilog (x : ℝ) := ∑' n, third x n

public lemma trilog_sum (a : 0 ≤ x) (b : x < 1) : HasSum (third x) (trilog x) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ (summable_geometric_of_lt_one a b)
  · intro n; unfold third; positivity
  intro n
  cases n with
  | zero => simp [third]
  | succ n =>
    exact div_le_self (by positivity) (one_le_pow₀ (by simp))

public lemma twice_injective : Injective (fun n : ℕ ↦ 2*n) :=
  fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left zero_lt_two h

public lemma even_third :
    HasSum (fun n ↦ if 2 ∣ n then third (1/8) n else 0) (trilog (1/64)/8) := by
  apply (twice_injective.hasSum_iff ?_).mp
  · refine ((trilog_sum (show (0:ℝ) ≤ 1/64 by norm_num) (by norm_num)).div_const 8).congr_fun
      fun i ↦ ?_
    rw [comp_apply,ite_eq_left (dvd_mul_right _ _),third,third,pow_mul,
      show (1/8:ℝ)^2 = 1/64 by norm_num]
    push_cast
    ring
  intro n h
  exact ite_eq_right (fun d ↦ h (by obtain ⟨i,e⟩ := d; exact ⟨i,e.symm⟩))

public lemma cube_scale (n : ℕ) : ((2:ℝ)⁻¹^n)^3 = (1/8:ℝ)^n := by
  rw [← pow_mul,mul_comm n,pow_mul]; norm_num

public lemma projected (n : ℕ) : principal n =
    (27/22)^3 * (third (1/4) n / 2 - third (1/8) n -
      (if 2 ∣ n then third (1/8) n else 0)) := by
  by_cases t : n = 0
  · simp [t,principal,main,mean,third]
  have a := count_formula (Nat.pos_of_ne_zero t)
  have e : ((row n).card:ℝ) + 1 + (if 2 ∣ n then 1 else 0) = 2^(n-1) := by
    split_ifs at * <;> exact_mod_cast a
  have d : (2:ℝ)^(n-1) = 2^n/2 := by
    rw [eq_div_iff (by norm_num),← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero t)]
  have f : (2:ℝ)^n*(1/8)^n = (1/4)^n := by rw [← mul_pow]; norm_num
  have u : ((row n).card:ℝ) = 2^n/2 - 1 - (if 2 ∣ n then 1 else 0) := by linarith
  rw [principal,main,mean,mul_pow,div_pow,div_pow,mul_pow (3:ℝ),cube_scale,u]
  simp only [third,← f]
  split_ifs <;> ring

@[expose] public def base := (27/22:ℝ)^3 * (trilog (1/4)/2 - trilog (1/8) - trilog (1/64)/8)

public theorem principal_sum : HasSum principal base := by
  have x := trilog_sum (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
  have y := trilog_sum (show (0:ℝ) ≤ 1/8 by norm_num) (by norm_num)
  exact ((((x.div_const 2).sub y).sub even_third).mul_left ((27/22)^3)).congr_fun projected

end Cubic

end LogMean

end
end MandelbrotArea.Periods.RadialSum
