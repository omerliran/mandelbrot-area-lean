module

public import MandelbrotArea.RadialSumForwardDifference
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
# A two-exponential closed form for every inverse multiplier power at the first nonzero order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Forward

open Susceptibility
open Lauricella (K)

open LogMean Gap Rotation

variable (M : Motion n)

@[expose] public def weighted (k i : ℕ) := ∑ z ∈ phases n,
  coeff (fun c ↦ normalized M z c^i * (normalized M z c)⁻¹^k) n

public lemma weighted_bound (k : ℕ) : Degree n (weighted M k) :=
  Degree.sum _ (fun _ e ↦ weighted_degree (normalized_analytic M e)
    (normalized_zero M e) _ _)

public lemma forward_value (k : ℕ) (e : i ≤ n) :
    weighted M k (i+k) = model n i := by
  have b := scaled M (e.trans_lt Nat.lt_two_pow_self)
  rw [Post.Laurent.sum_coeff _ (fun z c ↦ normalized M z c^i)
    (fun z h ↦ (normalized_analytic M h).fun_pow _)] at b
  rw [← b,weighted]
  refine Finset.sum_congr rfl fun z h ↦ coeff_congr ?_ _
  filter_upwards [(normalized_analytic M h).continuousAt.eventually_ne
    (show normalized M z 0 ≠ 0 by rw [normalized_zero M h]; norm_num)] with c l
  rw [pow_add,mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ l),mul_one]

public theorem backward_value (k : ℕ) : weighted M k 0 = model n (-k) := by
  have d := (weighted_bound M k).sub (model_degree n k)
  have y := regress (k:=k) d (fun i e ↦ by
    rw [forward_value M k e,Nat.cast_add,add_sub_cancel_right,sub_self])
  simpa only [Nat.cast_zero,zero_sub,sub_eq_zero] using y

public lemma normalized_inv (z c : ℂ) :
    (normalized M z c)⁻¹ = (2:ℂ)^n * M.reciprocal z c := by
  rw [normalized,eigen,Motion.reciprocal,inv_div,div_eq_mul_inv]

public theorem reciprocal_trace (k : ℕ) :
    (2:ℂ)^(n*k) * coeff (Common.total M k) n = (2+2*(k:ℂ))^n - (2+k:ℂ)^n := by
  have b := backward_value M k
  rw [model,mul_neg,sub_neg_eq_add,sub_neg_eq_add] at b
  unfold Common.total
  rw [←b,weighted,Post.Laurent.sum_coeff _ (fun z c ↦ M.reciprocal z c^k)
    (fun z e ↦ (M.reciprocal_analytic z e).fun_pow k),Finset.mul_sum,pow_mul]
  refine Finset.sum_congr rfl fun z e ↦ ?_
  simp only [pow_zero,one_mul,normalized_inv,mul_pow,Reversion.scale
    ((M.reciprocal_analytic z e).fun_pow k)]

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
