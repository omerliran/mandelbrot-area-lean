module

public import MandelbrotArea.RadialSumPairWeights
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
# The tangent-line estimate for a rational logarithmic derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

public lemma joint_pos (n j : ℕ) : 0 < joint n j := by
  have h := average_one n j
  rw [average,le_div_iff₀ (by exact_mod_cast count_pos n),one_mul] at h
  exact lt_of_lt_of_le (by exact_mod_cast count_pos n) h

@[expose] public def slope (n j : ℕ) := joint n j / joint n (j+1)

public lemma slope_pos (n j : ℕ) : 0 < slope n j := div_pos (joint_pos _ _) (joint_pos _ _)

public lemma exp_support (x t : ℝ) (k : ℕ) :
    Real.exp x * ((k:ℝ)*t - x + 1) ≤ (Real.exp t)^k := by
  rw [← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos x).le).trans_eq ?_
  rw [← Real.exp_add,add_sub_cancel]

public lemma first_support (n j : ℕ) (t : ℝ) :
    let y := (j+1:ℝ)*(t * slope n j)
    ∑ k ∈ Finset.range (j+1+1), weightAt n (j+1) k * ((k:ℝ)*t - y + 1)
      = (joint n (j+1) : ℝ) := by
  intro y
  simp only [mul_add,mul_sub,← mul_assoc,mul_one,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.sum_mul,weight_sum,weight_first]
  have b : (joint n (j+1):ℝ) ≠ 0 := by exact_mod_cast (joint_pos n (j+1)).ne'
  unfold y slope
  push_cast
  field_simp
  ring

public theorem comparison (n j : ℕ) (t : ℝ) :
    (Real.exp (t*slope n j))^(j+1) * (average n (j+1):ℝ) ≤
      (Real.exp t + volume.real attracting / π)^(j+1) := by
  have p : (0:ℝ) < count n := by exact_mod_cast count_pos n
  rw [average,Rat.cast_div,Rat.cast_natCast,← mul_div_assoc,div_le_iff₀ p,
    mul_comm _ (count n:ℝ),← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ (translate_le n (j+1) (Real.exp_pos t).le)
  rw [expansion,← first_support n j t,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (exp_support _ t k) (weight_pos _ _ _)

@[expose] public def rationalSlope (j : ℕ) := slope (j+1) j

@[expose] public def productSlope (j : ℕ) := (rationalSlope j:ℝ) * growth (j+1)

public theorem tangent_line (j : ℕ) (t : ℝ) :
    t * productSlope j + growth (j+1) ≤ Real.exp t + volume.real attracting / π := by
  have h := comparison (j+1) j t
  have a := diagonal_pos (j+1)
  have b : 0 ≤ growth (j+1) := Real.rpow_nonneg a.le _
  have u : Real.exp (t*rationalSlope j) * growth (j+1) ≤
      Real.exp t + volume.real attracting / π := by
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero j) (by positivity)
    rw [mul_pow,growth,Real.rpow_inv_natCast_pow a.le (Nat.succ_ne_zero j)]
    exact h
  rw [productSlope,← mul_assoc,← add_one_mul]
  exact (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) b).trans u

end TracePair

end
end MandelbrotArea.Periods.RadialSum
