module

public import MandelbrotArea.RadialSumOffsetGrowth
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
# Absolute convergence of the projected moments at infinity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Offset

open Susceptibility
open LogMean.Post.Laurent (First Double)
open LogMean.Post
open Project (channel allPairs)

public theorem majorant (n j : ℕ) : ‖allPairs n j‖ ≤ 4^(n+1) * radius^j := by
  rw [Project.allPairs,Project.mix]
  refine (norm_sum_le _ _).trans ?_
  let B := ‖Split.weight‖^j * 4^(n+1) * 2^j
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*B := by
      refine Finset.sum_le_sum fun i e ↦ ?_
      have d := Nat.le_of_lt_succ (Finset.mem_range.mp e)
      simp only [norm_mul,norm_pow,Complex.norm_natCast,weight_eq]
      rw [mul_assoc _ (‖Split.weight‖^i),← pow_add,Nat.add_sub_of_le d]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (channel_bound n i)
        (by positivity)) (channel_bound n (j-i)) (by positivity) (by positivity)).trans_eq ?_
      unfold B
      rw [show (4:ℝ)^(n+1)=(2:ℝ)^(n+1)*2^(n+1) by rw [← mul_pow]; norm_num,
        show (2:ℝ)^j=2^i*2^(j-i) by rw [← pow_add,Nat.add_sub_of_le d]]
      ring
    _ = _ := by
      rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,radius]
      unfold B
      rw [mul_pow,show (4:ℝ)^j=2^j*2^j by rw [← mul_pow]; norm_num]
      ring

public theorem tail_bound (n m : ℕ) :
    ‖allPairs n (2*n+m)‖ ≤ 4*128^n*radius^m := by
  refine (majorant n _).trans_eq ?_
  rw [pow_add radius,pow_mul,radius_sq,pow_succ,show (128:ℝ)=4*32 by norm_num,mul_pow]
  ring

public lemma sum_power (n i : ℕ) (h : radius*‖z‖ < 1) :
    Summable (fun j ↦ allPairs n (j+i) * z^j) := by
  have t := summable_geometric_of_lt_one (mul_nonneg positive.le (norm_nonneg z)) h
  refine (t.mul_left ((4:ℝ)^(n+1)*radius^i)).of_norm_bounded fun j ↦ ?_
  rw [norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right (majorant n _) (by positivity)).trans_eq ?_
  rw [pow_add,mul_pow]
  ring

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
