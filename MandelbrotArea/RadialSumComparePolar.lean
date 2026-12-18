module

public import MandelbrotArea.RadialSumComparePair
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
# Exponential suppression of the principal polar terms
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Compare

open Susceptibility Rotation Forward Transfer Deform Disk
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

public lemma entry (u : 0 < n) (k : ℕ) :
    coeff (Rotation.regular (n+k-1) 1) k = (Band.main n k:ℂ) := by
  rw [Rotation.main_coeff,Nat.sub_add_cancel (by omega : 1 ≤ n+k),Band.main,Band.D_eq,
    add_comm k (n+k-1),Nat.choose_symm_add]
  push_cast
  rw [pow_add]
  field_simp

public lemma entry_bound (t : Frame q r) (e : k ≤ q+r) (h : q ≤ q+r-k) :
    ‖coeff (Rotation.regular (q+r-1) 1) k‖ ≤ size q r := by
  have a := t.pos.trans_le h
  have b := entry a k
  rw [Nat.sub_add_cancel e] at b
  rw [b,Complex.norm_real,Real.norm_of_nonneg (positive_main _ _).le]
  have y := (stair_bounds a k).1
  rw [Nat.sub_add_cancel e] at y
  exact (y.trans (stair_antitone t.total h)).trans (le_mul_of_one_le_left
    (stair_nonneg _ _) (one_le_pow₀ (by exact_mod_cast t.total)))

public lemma scale_bound (t : 0 < q) (e : m ≤ L*q) (k : ℕ) :
    ‖scaleAt q ^ k / scaleAt q ^ m‖ ≤ (q:ℝ)^(4*L) := by
  have a := (scale_inside t).2
  have b := norm_pos_iff.mpr (scale_inside t).1
  have c := (one_le_inv₀ b).mpr a
  rw [norm_div,norm_pow,norm_pow,div_eq_mul_inv,←inv_pow]
  refine ((mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (norm_nonneg _) a)).trans (pow_le_pow_right₀ c e)).trans_eq ?_
  rw [Nat.mul_comm L q,pow_mul,inv_pow,←norm_pow,scale_power t,norm_pow,norm_inv,
    Complex.norm_natCast,←inv_pow,inv_inv,pow_mul]

public lemma polar_entry (t : Frame q r) (l : q+r ≤ L*q) (n : ℕ) (y : q ∣ n)
    (e : k ∈ Finset.range (q+r+1)) :
    ‖scaleAt q^k / scaleAt q^(q+r) * selected n (q+r) (Rotation.regular (q+r-1) 1) k‖ ≤
      (q:ℝ)^(4*L) * (↑(q+r):ℝ) * size q r ^ 2 := by
  have u := Nat.le_of_lt_succ (Finset.mem_range.mp e)
  have b := size_nonneg q r
  rw [selected]
  split
  next v =>
    by_cases a : k=q+r
    · rw [a,Rotation.energy,sub_self,zero_mul,zero_mul,mul_zero,norm_zero]
      positivity
    have h : q ≤ q+r-k := by
      rw [Rotation.separation] at v
      have z := Nat.le_of_dvd (by omega : 0 < q+r-k) (show q ∣ q+r-k by
        exact y.trans (by simpa only [Nat.sub_eq_zero_of_le u,add_zero] using v))
      exact z
    have g : ‖(k:ℂ)-↑(q+r)‖ ≤ (↑(q+r):ℝ) := by
      rw [norm_sub_rev,←Nat.cast_sub u,Complex.norm_natCast]
      exact Nat.cast_le.mpr (Nat.sub_le _ _)
    rw [norm_mul,Rotation.energy,norm_mul,norm_mul,Complex.norm_conj]
    have d := entry_bound t u h
    exact (mul_le_mul (scale_bound t.pos l k)
      (mul_le_mul (mul_le_mul g d (norm_nonneg _) (by positivity)) d (norm_nonneg _)
      (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)
  rw [mul_zero,norm_zero]
  positivity

public lemma polar_bound (t : Frame q r) (l : q+r ≤ L*q) (n : ℕ) (y : q ∣ n) :
    ‖Deform.polar (q+r-1) 1 n (scaleAt q)‖ ≤
      72*(q:ℝ)^(4*L) * (↑(q+r):ℝ)^2 * cost q r := by
  rw [Deform.polar,Rotation.shift,ite_eq_left rfl,Nat.sub_add_cancel t.total,Deform.principal]
  refine ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun _ h ↦ polar_entry t l n y h)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add_one]
  have h : (1:ℝ) ≤ ↑(q+r) := by exact_mod_cast t.total
  have b : (↑(q+r):ℝ)+1 ≤ 2*↑(q+r) := by linarith
  exact (mul_le_mul b (mul_le_mul_of_nonneg_left (square_bound t)
    (by positivity : 0 ≤ (q:ℝ)^(4*L)*↑(q+r))) (by positivity) (by positivity)).trans_eq (by ring)

public lemma boundary_bound (t : Frame q r) (l : q+r ≤ L*q) (y : q ∣ n) (e : 0 < n) :
    ‖Deform.boundary (q+r-1) n (scaleAt q)‖ ≤
      π * (72*(q:ℝ)^(4*L) * (↑(q+r):ℝ)^2 * cost q r) := by
  rw [Deform.boundary,Finset.sum_eq_single_of_mem 1
    (Nat.mem_divisors.mpr ⟨one_dvd _,e.ne'⟩),Nat.div_one,pow_one,norm_mul]
  · have b := (Rotation.coefficient_bound 1 n).trans (div_le_self zero_le_one (by exact_mod_cast e))
    refine (mul_le_of_le_one_left (norm_nonneg _) b).trans ?_
    rw [norm_mul]
    exact mul_le_mul (Inner.scale_bound _) (polar_bound t l n y) (norm_nonneg _) Real.pi_pos.le
  intro p _ h
  rw [off_main_polar h,mul_zero,mul_zero]

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
