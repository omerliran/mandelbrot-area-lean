module

public import MandelbrotArea.RadialSumLogCommonShrink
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
# Möbius inversion for every shifted reciprocal power and every exact period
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

namespace Common

open Gap

@[expose] public def aggregate (j n m : ℕ) :=
  ∑ p ∈ n.divisors.erase 1, row j p (m/p)

public lemma aggregate_eq (h : n ∣ m+1) (j : ℕ) :
    aggregate j n (m+1) =
      (j+1:ℂ) * coeff (filtered n m) (j+1) / (m+1:ℂ) := by
  have f (p : ℕ) (a : p ∈ n.divisors.erase 1) :
      row j p ((m+1)/p) =
        (-(j+1:ℂ) * (-1:ℂ)^j) * ∑ U ∈ Collar.block p, Test.channel (Gap.test j) (m+1) U := by
    obtain ⟨u,b⟩ := Finset.mem_erase.mp a
    have l := divisor_pos b
    exact row_eq (by omega) ((Nat.dvd_of_mem_divisors b).trans h) (Nat.succ_pos m) j
  rw [aggregate,Finset.sum_congr rfl f,← Finset.mul_sum,coefficient h,
    pow_succ (-1:ℂ),eq_div_iff (Post.Inverted.number m)]
  ring

public theorem aggregate_bound (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n m, n ∣ m → 0 < m →
      ‖aggregate j n m‖ ≤ B * (3/4:ℝ)^m := by
  obtain ⟨B,u,a⟩ := bound (Nat.succ_pos j)
  refine ⟨(j+1:ℝ) * B,by positivity,fun n m d t ↦ ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  rw [aggregate_eq d,norm_div,norm_mul,
    show ‖(j+1:ℂ)‖ = (j+1:ℝ) by simpa using Complex.norm_natCast (j+1),
    show ‖(m+1:ℂ)‖ = (m+1:ℝ) by simpa using Complex.norm_natCast (m+1),
    mul_assoc]
  exact (div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg m))).trans
    (mul_le_mul_of_nonneg_left (a n m d) (by positivity))

public theorem exact_rows (j : ℕ) (d : p ∣ m) (h : 1 < p) :
    row j p (m/p) = ∑ n ∈ p.divisors, mu (p/n) * aggregate j n m := by
  let f := fun i ↦ if i = 1 then 0 else row j i (m/i)
  let g := fun n ↦ aggregate j n m
  have a (n : ℕ) (t : 0 < n) (_ : n ∈ {q | q ∣ m}) :
      ∑ i ∈ n.divisors, f i = g n := by
    have b : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,t.ne'⟩
    have e : f 1 = 0 := by simp [f]
    rw [← sub_zero (∑ i ∈ n.divisors, f i),← e,← Finset.sum_erase_eq_sub b]
    exact Finset.sum_congr rfl fun i l ↦ ite_eq_right (Finset.mem_erase.mp l).1
  have s := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f:=f) (g:=g) {q | q ∣ m} (fun _ _ b d ↦ b.trans d)).mp a p (by omega) d
  rw [Nat.sum_divisorsAntidiagonal' (fun i l ↦ (ArithmeticFunction.moebius i:ℂ) * g l)] at s
  simpa only [f,g,mu,ite_eq_right (show p ≠ 1 by omega)] using s.symm

public lemma mu_le (n : ℕ) : ‖mu n‖ ≤ 1 := by
  rw [mu,Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

public theorem row_bound (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p k, 1 < p → 0 < k →
      ‖row j p k‖ ≤ p * (B * (3/4:ℝ)^(p*k)) := by
  obtain ⟨B,t,y⟩ := aggregate_bound j
  refine ⟨B,t,fun p k u v ↦ ?_⟩
  have h := exact_rows j (dvd_mul_right p k) u
  rw [Nat.mul_div_cancel_left _ (by omega : 0 < p)] at h
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  have a (n : ℕ) (l : n ∈ p.divisors) :
      ‖mu (p/n) * aggregate j n (p*k)‖ ≤ B * (3/4:ℝ)^(p*k) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mu_le _)).trans
      (y n _ ((Nat.dvd_of_mem_divisors l).trans (dvd_mul_right _ _))
        (Nat.mul_pos (by omega) v))
  refine (Finset.sum_le_sum a).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.card_divisors_le_self _)) (by positivity)

public theorem no_small_divisors (j : ℕ) (u : 1 < p) (v : 0 < k)
    (h : ∀ n ∈ p.divisors, n ≤ j+1 → mu (p/n) = 0) :
    row j p k = 0 := by
  have d := exact_rows j (dvd_mul_right p k) u
  rw [Nat.mul_div_cancel_left _ (by omega : 0 < p)] at d
  have f (n : ℕ) (a : n ∈ p.divisors) :
      mu (p/n) * aggregate j n (p*k) =
        mu (p/n) * (-(2:ℂ)⁻¹^(p*k) * ((p*k+2*j+1).choose j:ℂ)) := by
    by_cases b : n ≤ j+1
    · rw [h n a b,zero_mul,zero_mul]
    rw [aggregate,powers ((Nat.dvd_of_mem_divisors a).trans (dvd_mul_right _ _))
      (Nat.mul_pos (by omega) v) (lt_of_not_ge b)]
  have e : ∑ n ∈ p.divisors, mu (p/n) = 0 := by
    rw [← Nat.sum_divisorsAntidiagonal' (fun i _ ↦ mu i),Nat.sum_divisorsAntidiagonal (fun i _ ↦ mu i),
      mu_divisors,ite_eq_right (show p ≠ 1 by omega)]
  rw [d,Finset.sum_congr rfl f,← Finset.sum_mul,e,zero_mul]

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
