module

public import MandelbrotArea.RadialSumInnerSeries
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
# Interiority and a geometric estimate above the first nonzero moment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Inner

open Susceptibility Rotation Deform Forward
open Real (circleAverage)
open Product (particle)
variable {u v : ℂ}

public theorem vanish_bound (d : ℕ) (t : q.Prime) (l : ‖b‖ ≤ r) (e : r*256 < 1) :
    ‖(q:ℂ)^d * transform q b‖ ≤
      ∑' m : ℕ, 3120/π * (↑(m+q):ℝ)^(10+d) * (r*256)^(m+q) := by
  have u : 0 ≤ r := (norm_nonneg _).trans l
  have h : ‖r*256‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact e
  have y := (summable_pow_mul_geometric_of_norm_lt_one (10+d) h).mul_left (3120/π)
  have a := (series_offset t ((mul_le_mul_of_nonneg_right l (by norm_num : (0:ℝ) ≤ 256)).trans_lt e)).mul_left
    ((q:ℂ)^d)
  rw [mul_neg] at a
  rw [←norm_neg,←a.tsum_eq]
  refine (norm_tsum_le_tsum_norm a.summable.norm).trans
    (a.summable.norm.tsum_le_tsum ?_ ?_)
  · intro m
    rw [norm_mul,norm_pow,Complex.norm_natCast,norm_mul,norm_pow,add_comm m q]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) l _)
      (test_bound t _) (norm_nonneg _) (by positivity)) (by positivity : 0 ≤ (q:ℝ)^d)).trans ?_
    have i : (q:ℝ) ≤ ↑(q+m) := Nat.cast_le.mpr (Nat.le_add_right _ _)
    calc
      _ ≤ (↑(q+m):ℝ)^d * (r^(q+m)*(3120/π * (↑(q+m):ℝ)^2 * (↑(q+m):ℝ)^8 * 256^(q+m))) := by
        gcongr
      _ = _ := by rw [mul_pow,pow_add];ring
  · have o := (summable_nat_add_iff q).mpr y
    refine o.congr fun m ↦ ?_
    ring

public theorem vanish (d : ℕ) {z : ℕ → ℂ} (l : ∀ᶠ n in atTop, ‖z n‖ ≤ r) (e : r*256 < 1) :
    Tendsto (fun n ↦ (Deform.prime n:ℂ)^d * transform (Deform.prime n) (z n)) atTop (𝓝 0) := by
  have y := tendsto_sum_nat_add (fun m : ℕ ↦ 3120/π * (m:ℝ)^(10+d) * (r*256)^m)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (y.comp prime_tendsto))
  filter_upwards [l] with n u
  exact vanish_bound _ (is_prime n) u e

@[expose] public def control (q : ℕ) := 3120/π * (q:ℝ)^10 * 256^q

public lemma coefficient_bound (t : q.Prime) (m : ℕ) :
    ‖Deform.test q (power (q+m))‖ ≤ control q * 65536^m := by
  have y : (↑(q+m):ℝ) ≤ (q:ℝ) * 2^m := by
    have b : m+1 ≤ 2^m := Nat.lt_two_pow_self
    have a := Nat.mul_le_mul_left q b
    rw [Nat.mul_add,mul_one] at a
    exact_mod_cast (show q+m ≤ q*2^m from (show q+m ≤ q*m+q by
      rw [add_comm q]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left m t.pos) _).trans a)
  refine (test_bound t _).trans ?_
  calc
    _ ≤ 3120/π * (q:ℝ)^2 * ((q:ℝ)*2^m)^8 * 256^(q+m) := by gcongr
    _ = _ := by
      rw [control,mul_pow,pow_right_comm (2:ℝ),pow_add,show (65536:ℝ) = 2^8*256 by norm_num,mul_pow]
      ring

public lemma shifted_tail (t : q.Prime) (e : ‖b‖*65536 ≤ 1/2) :
    ‖shifted q b - Deform.test q (power q)‖ ≤ 2 * (control q * (‖b‖*65536)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (shifted_sum t (b:=b) (by linarith [norm_nonneg b]))
  rw [Finset.sum_range_one,pow_zero,one_mul,add_zero] at h
  have a := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right (control q * (‖b‖*65536))
  rw [← h.tsum_eq]
  refine (norm_tsum_le_tsum_norm h.summable.norm).trans
    ((h.summable.norm.tsum_le_tsum (fun m ↦ ?_) a.summable).trans_eq ?_)
  · rw [norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_left (coefficient_bound t _) (by positivity)).trans ?_
    rw [mul_left_comm,← mul_pow,pow_succ]
    have u : 0 ≤ control q := by unfold control; positivity
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e m) (by positivity)) u).trans_eq
      (by ring)
  rw [a.tsum_eq]
  norm_num

end TracePair.Inner

end
end MandelbrotArea.Periods.RadialSum
