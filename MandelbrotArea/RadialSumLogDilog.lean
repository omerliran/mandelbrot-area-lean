module

public import MandelbrotArea.RadialSumLogRows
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
# Closed dilogarithm evaluation of the complete projected mass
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

/-- Terms of the classical dilogarithm series. The term at zero is zero. -/
@[expose] public def term (x : ℝ) (n : ℕ) := x^n/(n:ℝ)^2

/-- Classical real dilogarithm on the open unit disk. -/
@[expose] public def dilog (x : ℝ) := ∑' n, term x n

public lemma dilog_sum (a : 0 ≤ x) (b : x < 1) : HasSum (term x) (dilog x) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ (summable_geometric_of_lt_one a b)
  · intro n; unfold term; positivity
  intro n
  cases n with
  | zero => simp [term]
  | succ n =>
    exact div_le_self (by positivity) (one_le_pow₀ (by simp))

public lemma even_dilog :
    HasSum (fun n ↦ if 2 ∣ n then term (1/4) n else 0) (dilog (1/16) / 4) := by
  have t : Injective (fun n : ℕ ↦ 2*n) := by intro i j h; exact Nat.eq_of_mul_eq_mul_left zero_lt_two h
  apply (t.hasSum_iff ?_).mp
  · refine ((dilog_sum (show (0:ℝ) ≤ 1/16 by norm_num) (by norm_num)).div_const 4).congr_fun
      fun i ↦ ?_
    rw [comp_apply,ite_eq_left (dvd_mul_right _ _),term,term,pow_mul,
      show (1/4:ℝ)^2 = 1/16 by norm_num]
    push_cast
    ring
  intro n h
  exact ite_eq_right (fun d ↦ h (by obtain ⟨i,e⟩ := d; exact ⟨i,e.symm⟩))

@[expose] public def mass (n : ℕ) := ((row n).card:ℝ) * mean n ^ 2

public lemma projected (n : ℕ) : mass n =
    9/64 * (2*term (1/2) n - 4*term (1/4) n -
      4*(if 2 ∣ n then term (1/4) n else 0)) := by
  by_cases t : n = 0
  · simp [t,mass,mean,term]
  have a := count_formula (Nat.pos_of_ne_zero t)
  have e : ((row n).card:ℝ) + 1 + (if 2 ∣ n then 1 else 0) = 2^(n-1) := by
    split_ifs at * <;> exact_mod_cast a
  have d : (2:ℝ)^(n-1) = 2^n/2 := by
    rw [eq_div_iff (by norm_num),← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero t)]
  have f : (2:ℝ)^n*(1/4)^n = (1/2)^n := by rw [← mul_pow]; norm_num
  have u : ((row n).card:ℝ) = 2^n/2 - 1 - (if 2 ∣ n then 1 else 0) := by linarith
  have v : ((2:ℝ)⁻¹^n)^2 = (1/4)^n := by rw [← pow_mul,mul_comm n,pow_mul]; norm_num
  rw [mass,mean,div_pow,mul_pow,v,u]
  simp only [term,← f]
  split_ifs <;> ring

/-- Normalized area of the projection, without the factor π. -/
@[expose] public def value := 9/64 * (2*dilog (1/2) - 4*dilog (1/4) - dilog (1/16))

public theorem masses : HasSum mass value := by
  have x := dilog_sum (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have y := dilog_sum (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
  have d := (((x.mul_left 2).sub (y.mul_left 4)).sub (even_dilog.mul_left 4)).mul_left (9/64)
  rw [show 4*(dilog (1/16)/4) = dilog (1/16) by ring] at d
  exact d.congr_fun projected

end LogMean

end
end MandelbrotArea.Periods.RadialSum
