module

public import MandelbrotArea.RadialSumProductMoments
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
# Exact multiplier power traces at the Chebyshev parameter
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

open scoped Classical

public theorem metric (z : ℂ) (n : ℕ) :
    mulAt (-2) z n ^ 2 * (z^2-4) =
      4^n * (Periods.point (-2) z n ^ 2-4) := by
  induction n with
  | zero => simp [mulAt,Periods.point,orbit]
  | succ n ih =>
    rw [mulAt_step,point_step,quad,pow_succ (4:ℂ)]
    linear_combination 4 * Periods.point (-2) z n ^ 2 * ih

public lemma two_fixed (n : ℕ) : Periods.point (-2) 2 n = 2 :=
  iterate_fixed (show quad (-2) 2 = 2 by norm_num [quad]) n

public lemma two_weight (n : ℕ) : mulAt (-2) 2 n = 4^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mulAt_step,two_fixed,ih,pow_succ']; norm_num

public lemma squared (t : 0 < n) (h : z ∈ fixed (-2) n) (e : z ≠ 2) :
    mulAt (-2) z n ^ 2 = 4^n := by
  have d : z ≠ -2 := by
    intro a
    subst z
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
    have b := (fixed_iff t).mp h
    rw [iterate_succ_apply,show quad (-2) (-2) = 2 by norm_num [quad]] at b
    have q := (two_fixed n).symm.trans b
    norm_num at q
  have u : z^2 - 4 ≠ 0 := by
    rw [show z^2-4 = (z-2)*(z-(-2)) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr e) (sub_ne_zero.mpr d)
  apply mul_right_cancel₀ u
  rw [metric,show Periods.point (-2) z n = z from (fixed_iff t).mp h]

public theorem weight_cases (t : 0 < n) (h : z ∈ fixed (-2) n) :
    mulAt (-2) z n = 4^n ∨ mulAt (-2) z n = 2^n ∨ mulAt (-2) z n = -(2^n) := by
  by_cases e : z = 2
  · subst z; exact Or.inl (two_weight n)
  right
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [squared t h e,pow_right_comm (2:ℂ),show (2:ℂ)^2=4 by norm_num]

public theorem lower (t : 0 < n) (h : z ∈ fixed (-2) n) :
    (2:ℝ)^n ≤ ‖mulAt (-2) z n‖ := by
  rcases weight_cases t h with e|e|e
  · rw [e,norm_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · simp [e]
  simp [e]

public theorem repelling : Repelling (-2) := by
  intro n t z e
  have h : z ∈ fixed (-2) n := (fixed_iff t).mpr ((state _ _ _).1.symm.trans e)
  exact (one_lt_pow₀ (by norm_num : (1:ℝ)<2) t.ne').trans_le (lower t h)

public theorem first_power (t : 0 < n) :
    powerTrace n 1 (-2) = (4:ℂ)⁻¹^n - (2:ℂ)⁻¹^n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  exact (power_one repelling n).trans (LogMean.Post.Potential.tip_trace n)

public lemma even_point (t : 0 < n) (h : z ∈ fixed (-2) n) (e : z ≠ 2) (j : ℕ) :
    (mulAt (-2) z n)⁻¹^(2*j) = (2:ℂ)⁻¹^(n*(2*j)) := by
  rw [pow_mul,inv_pow,squared t h e,pow_mul,pow_mul]
  have b : (4:ℂ) = 2^2 := by norm_num
  rw [b,pow_right_comm (2:ℂ) 2 n]
  simp only [inv_pow]

public theorem even_power (t : 0 < n) (j : ℕ) :
    powerTrace n (2*j) (-2) =
      (4:ℂ)⁻¹^(n*(2*j)) + (2^n - 1) * (2:ℂ)⁻¹^(n*(2*j)) := by
  have h : (2:ℂ) ∈ fixed (-2) n := (fixed_iff t).mpr (two_fixed n)
  rw [powerTrace,← Finset.add_sum_erase _ _ h,two_weight,← inv_pow,← pow_mul]
  congr 1
  rw [Finset.sum_congr (s₂:=(fixed (-2) n).erase 2) rfl
    (fun z e ↦ even_point t (Finset.mem_erase.mp e).2 (Finset.mem_erase.mp e).1 j),
    Finset.sum_const,Finset.card_erase_of_mem h,nsmul_eq_mul,fixed_card repelling t,
    Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))]
  push_cast; rfl

public theorem odd_power (t : 0 < n) (j : ℕ) :
    powerTrace n (2*j+1) (-2) =
      (4:ℂ)⁻¹^(n*(2*j+1)) - (2:ℂ)⁻¹^(n*(2*j+1)) := by
  have h : (2:ℂ) ∈ fixed (-2) n := (fixed_iff t).mpr (two_fixed n)
  have b := first_power t
  rw [powerTrace,← Finset.add_sum_erase _ _ h,two_weight,pow_one,← inv_pow] at b
  rw [powerTrace,← Finset.add_sum_erase _ _ h,two_weight,← inv_pow,← pow_mul]
  rw [Finset.sum_congr (s₂:=(fixed (-2) n).erase 2) (g:=fun z ↦
    (2:ℂ)⁻¹^(n*(2*j)) * (mulAt (-2) z n)⁻¹^1) rfl (by
      intro z e
      rw [pow_succ,even_point t (Finset.mem_erase.mp e).2 (Finset.mem_erase.mp e).1,pow_one]),
    ← Finset.mul_sum,eq_sub_of_add_eq' b]
  rw [Nat.mul_add,Nat.mul_one,pow_add]
  ring

@[expose] public def fourth (q : ℕ) := (4:ℂ)⁻¹^q
@[expose] public def second (q : ℕ) := (2:ℂ)⁻¹^q
@[expose] public def extra (q : ℕ) := if Even q then 2 * second q else 0

public theorem power (t : 0 < n) (q : ℕ) :
    powerTrace n q (-2) = fourth q ^ n - second q ^ n + extra q ^ n := by
  rw [extra,fourth]
  split_ifs with e
  · obtain ⟨j,rfl⟩ := e
    rw [← two_mul,even_power t,second,mul_pow,Nat.mul_comm n (2*j),pow_mul,pow_mul]
    ring
  obtain ⟨j,d⟩ := Nat.not_even_iff_odd.mp e
  rw [d,odd_power t,second,zero_pow t.ne',add_zero,Nat.mul_comm n (2*j+1),pow_mul,pow_mul]

end TracePair.Chebyshev

end
end MandelbrotArea.Periods.RadialSum
