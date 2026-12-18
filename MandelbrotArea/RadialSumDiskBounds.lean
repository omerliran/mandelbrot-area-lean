module

public import MandelbrotArea.RadialSumDiskBoundary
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
# Uniform inverse moments approaching the critical reciprocal radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Disk

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

public lemma main_cost (j : ℕ) (e : n ≤ (j+1)^2) (t : 0 < q) :
    cost j n ≤ 225*π*(↑(j+1):ℝ)^8 * rate q^(j+1) := by
  have u : (n:ℝ) ≤ (↑(j+1):ℝ)^2 := by exact_mod_cast e
  have y := rate_lower t
  rw [cost]
  calc
    _ ≤ π * (((↑(j+1):ℝ)^2)^2 * (225*(↑(j+1):ℝ)^4 * rate q^(j+1))) := by gcongr
    _ = _ := by ring

public lemma bound (j : ℕ) (t : q.Prime) (e : n ≤ (j+1)^2) :
    ‖channelAt q n (Inner.power (j+1))‖ ≤ 452*π*(↑(j+1):ℝ)^8 * rate q^(j+1) := by
  have := rate_pos t.pos
  rw [channelAt]
  split
  next h =>
    obtain ⟨d,rfl⟩ := h
    rcases Nat.eq_zero_or_pos d with a|u
    · simp only [Deform.moment,a,mul_zero,Nat.divisors_zero,Finset.sum_empty,norm_zero]
      positivity
    have y := (interior_bound j t u).trans
      (mul_le_mul_of_nonneg_left (main_cost j e t.pos) (by norm_num : (0:ℝ) ≤ 2))
    have a : (↑(j+1):ℝ)^2 ≤ (↑(j+1):ℝ)^8 :=
      pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos j) (by decide)
    have l := (boundary_bound j t.pos (Nat.mul_pos t.pos u)).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2))
          (by positivity)) Real.pi_pos.le)
    exact ((norm_le_norm_sub_add _ _).trans (add_le_add y l)).trans_eq (by ring)
  rw [norm_zero]
  positivity

public theorem sum_bound (t : q.Prime) (m : ℕ) :
    ∑' n, ‖channelAt q n (Inner.power m)‖ ≤ 904*π*(m:ℝ)^10 * rate q^m := by
  have := rate_pos t.pos
  cases m with
  | zero => simp [Inner.zero t]
  | succ j =>
    rw [tsum_eq_sum (s:=Finset.range ((j+1)^2+1)) (fun n e ↦ by rw [Inner.cut t
      (Nat.lt_of_succ_le (Nat.not_lt.mp (mt Finset.mem_range.mpr e)) : (j+1)^2 < n),norm_zero])]
    refine (Finset.sum_le_sum (fun _ e ↦ bound j t (Nat.le_of_lt_succ (Finset.mem_range.mp e)))).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have h : (Nat.cast ((j+1)^2+1):ℝ) ≤ 2*(↑(j+1):ℝ)^2 := by
      rw [Nat.cast_add_one,Nat.cast_pow]
      linarith [one_le_pow₀ (by exact_mod_cast Nat.succ_pos j : 1 ≤ (↑(j+1):ℝ)) (n:=2)]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
    ring

public lemma test_bound (t : q.Prime) (m : ℕ) :
    ‖Deform.test q (Inner.power m)‖ ≤ 27120/π * (q:ℝ)^2 * (m:ℝ)^10 * rate q^m := by
  rw [Deform.test,norm_mul,norm_mul,norm_div,norm_pow,norm_pow,Complex.norm_natCast,
    Complex.norm_real,Complex.norm_ofNat,Real.norm_of_nonneg Real.pi_pos.le]
  refine (mul_le_mul_of_nonneg_left
    ((norm_tsum_le_tsum_norm (Inner.summable t m).norm).trans (sum_bound t m))
    (by positivity : 0 ≤ 30/π^2*(q:ℝ)^2)).trans_eq ?_
  field_simp
  ring

end TracePair.Disk

end
end MandelbrotArea.Periods.RadialSum
