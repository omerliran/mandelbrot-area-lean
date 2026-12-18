module

public import MandelbrotArea.RadialSumCuspSplit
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
# A summable regular error and divergence at the critical argument
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

public lemma count_bound (t : 0 < m) : (Nat.cast (m^2+1):ℝ) ≤ 2*(m:ℝ)^2 := by
  rw [Nat.cast_add_one,Nat.cast_pow]
  linarith [one_le_pow₀ (by exact_mod_cast t : (1:ℝ) ≤ m) (n:=2)]

public lemma remainder_bound (t : q.Prime) (m : ℕ) :
    ‖remainder q m‖ ≤ 900*π*(m:ℝ)^10*(16*level q)^m := by
  rcases Nat.eq_zero_or_pos m with rfl|u
  · simp [remainder_zero t]
  have a := level_pos t.pos
  rw [remainder_eq t u]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ e ↦
    atom_error t u (Nat.le_of_lt_succ (Finset.mem_range.mp e))))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (count_bound u) (by positivity)).trans_eq (by ring)

public theorem remainder_summable (t : q.Prime) : Summable (remainder q) := by
  have a := level_pos t.pos
  have h : ‖16*level q‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)];exact level_small t
  have b := (summable_pow_mul_geometric_of_norm_lt_one 10 h).mul_left (900*π)
  refine Summable.of_norm_bounded b fun m ↦ ?_
  rw [←mul_assoc]
  exact remainder_bound t m

public theorem critical (t : q.Prime) :
    ¬ Summable (fun m ↦ (level q:ℂ)^m * Deform.test q (Inner.power m)) := by
  intro h
  have a := Complex.ofReal_ne_zero.mpr (normal_pos t.pos).ne'
  have b := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have y := ((remainder_summable t).sub (h.div_const (normal q:ℂ))).div_const (π:ℂ)
  refine divergence t (Complex.summable_ofReal.mp (y.congr fun m ↦ ?_))
  rw [split t]
  field_simp
  ring

public lemma atom_bound (t : q.Prime) (u : 0 < m) (e : n ≤ m^2) :
    ‖atom q m n‖ ≤ 452*π*(m:ℝ)^8 := by
  have b := norm_le_norm_sub_add (atom q m n) (part q m n)
  have a := level_pos t.pos
  have y := (atom_error t u e).trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) (level_small t).le))
  have z := (part_bound t u n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by exact_mod_cast u : 1 ≤ (m:ℝ)) (by decide : 2 ≤ 8)) (by positivity))
  exact b.trans ((add_le_add y z).trans_eq (by ring))

public theorem atom_sum (t : q.Prime) (m : ℕ) :
    ∑' n, ‖atom q m n‖ ≤ 904*π*(m:ℝ)^10 := by
  rcases Nat.eq_zero_or_pos m with rfl|u
  · simp [atom_zero t]
  rw [tsum_eq_sum (s:=Finset.range (m^2+1)) (fun n e ↦ by rw [atom_cut t
    (Nat.lt_of_succ_le (Nat.not_lt.mp (mt Finset.mem_range.mpr e)) : m^2 < n),norm_zero])]
  refine (Finset.sum_le_sum (fun _ e ↦ atom_bound t u
    (Nat.le_of_lt_succ (Finset.mem_range.mp e)))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (count_bound u) (by positivity)).trans_eq (by ring)

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
