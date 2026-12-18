module

public import MandelbrotArea.RadialSumTransferInterpolation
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
# Exact reciprocal moments as differences of adjacent positive transfer traces
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Transfer

open Susceptibility Rotation Forward
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ}

variable (M : Motion n)

public lemma value (k m : ℕ) :
    valued M k m 0 = ∑ z ∈ phases n, coeff (weight M z k) m := by
  simp only [valued,pow_zero,one_mul]

public lemma value_zero (m : ℕ) : valued M 0 m 0 = coeff (index M 0) m := by
  unfold index
  rw [value,Post.Laurent.sum_coeff _ (fun z c ↦ eigen M z c^0 * pole (eigen M z c))
    (fun _ e ↦ ((eigen_analytic M e).fun_pow _).fun_mul (analytic_pole M e))]
  unfold weight
  simp only [pow_zero,one_mul]

public lemma balance (e : z ∈ phases n) (k : ℕ) :
    (fun c ↦ (2:ℂ)^n * weight M z k c)
      =ᶠ[𝓝 0] fun c ↦ ((2:ℂ)^n)^(k+1) * M.reciprocal z c ^ k + weight M z (k+1) c := by
  filter_upwards [(eigen_analytic M e).continuousAt.eventually_ne (nonunit M e),
    (eigen_analytic M e).continuousAt.eventually_ne
      (by rw [eigen_zero M e];exact pow_ne_zero _ (by norm_num) : eigen M z 0 ≠ 0)] with c h l
  have b : M.reciprocal z c = (eigen M z c)⁻¹ := rfl
  have a := sub_ne_zero.mpr h
  rw [weight,weight,normalized_inv,b,pole,pow_succ (((2:ℂ)^n)*(eigen M z c)⁻¹),
    mul_pow,pow_succ ((2:ℂ)^n)]
  field_simp
  ring

public lemma value_diff (k m : ℕ) :
    (2:ℂ)^n * valued M k m 0 =
      ((2:ℂ)^n)^(k+1) * coeff (Common.total M k) m + valued M (k+1) m 0 := by
  unfold Common.total
  rw [value,value,Post.Laurent.sum_coeff _ (fun z c ↦ M.reciprocal z c ^ k)
    (fun _ e ↦ (M.reciprocal_analytic _ e).fun_pow _),Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z e ↦ ?_
  have y := coeff_congr (balance M e k) m
  have a := (M.reciprocal_analytic _ e).fun_pow k
  rwa [Reversion.scale (weight_analytic M e k),
    coeff_add (analyticAt_const.fun_mul a) (weight_analytic M e (k+1)),
    Reversion.scale a] at y

public theorem reciprocal (e : 0 < m) (v : 3*m < 2^n) (k : ℕ) :
    (2:ℂ)^(n*k) * coeff (Common.total M k) m =
      (2:ℂ)^n * closed k n m - closed (k+1:ℂ) n m := by
  have y := value_diff M k m
  rw [inverse_index M e v,inverse_index M e v,Nat.cast_add_one,pow_succ' ((2:ℂ)^n)] at y
  rw [pow_mul]
  apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2:ℂ) ≠ 0))
  linear_combination -y

include M in
public theorem short_formula (e : 0 < m) (v : 3*m < 2^n) (u : 0 < k) :
    Rotation.short (m-1) n (n*k) =
      (m:ℂ) * ((2:ℂ)^n * closed k n m - closed (k+1:ℂ) n m) /
        ((n:ℂ)*k*2^(n*k)) := by
  rw [short_coeff M u,show (↑(m-1):ℂ)+1=m by exact_mod_cast Nat.sub_add_cancel e,
    Nat.sub_add_cancel e,←reciprocal M e v k,Nat.cast_mul]
  have a : (n:ℂ) ≠ 0 := by exact_mod_cast M.pos.ne'
  have b : (k:ℂ) ≠ 0 := by exact_mod_cast u.ne'
  field_simp

end TracePair.Transfer

end
end MandelbrotArea.Periods.RadialSum
