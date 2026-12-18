module

public import MandelbrotArea.RadialSumDeformNumerator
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
# Leading coefficient of the polynomial model in each offset
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Deform

open Susceptibility
open Lauricella (K)
open Rotation

open Polynomial

public theorem inverse_nat :
    Tendsto (fun q : ℕ ↦ (q:ℂ)⁻¹) atTop (𝓝 0) := by
  have a : Tendsto (fun q : ℕ ↦ (q:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_zero]
    using Complex.continuous_ofReal.continuousAt.tendsto.comp a

public lemma relative (a : ℂ) :
    Tendsto (fun q : ℕ ↦ ((q:ℂ)+a)/q) atTop (𝓝 1) := by
  have h := (inverse_nat.const_mul a).const_add 1
  rw [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q u
  have d : (q:ℂ) ≠ 0 := by exact_mod_cast u.ne'
  rw [add_div,div_self d,div_eq_mul_inv]

@[expose] public def factor (i j q : ℕ) :=
  ((↑(q-1):ℂ) + (2-i+j:ℂ)) / q

public theorem factor_limit (i j : ℕ) : Tendsto (factor i j) atTop (𝓝 1) := by
  refine (relative (1-i+j:ℂ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q u
  rw [factor,Nat.cast_sub u,Nat.cast_one]
  ring

@[expose] public def sample (m q : ℕ) :=
  2*(↑((Offset.model m).eval ((q-1:ℕ):ℚ)):ℂ) / (q:ℂ)^m

public theorem sample_eq (m q : ℕ) :
    sample m q = -(↑(m+1).factorial:ℂ)⁻¹ *
      ∑ i ∈ Finset.range (2*(m+1)+1), (Offset.num (m+1) i:ℂ) *
        ∏ j ∈ Finset.range m, factor i j q := by
  simp only [sample,Offset.model,Offset.binomial,eval_mul,eval_C,eval_finsetSum,eval_prod,
    eval_add,eval_X,Rat.cast_mul,Rat.cast_inv,Rat.cast_sum,Rat.cast_natCast,Rat.cast_add,
    Rat.cast_prod,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_sub,factor,Finset.prod_div_distrib,
    Finset.prod_const,Finset.card_range,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.factorial_succ,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv,inv_neg]
  ring

public theorem sample_limit (m : ℕ) :
    Tendsto (sample m) atTop (𝓝 ((-1:ℂ)^(m+1) / (m+1).factorial)) := by
  have v (i : ℕ) (_ : i ∈ Finset.range (2*(m+1)+1)) :
      Tendsto (fun q ↦ (Offset.num (m+1) i:ℂ)*∏ j ∈ Finset.range m, factor i j q)
        atTop (𝓝 (Offset.num (m+1) i:ℂ)) := by
    simpa only [Finset.prod_const_one,mul_one] using
      (tendsto_finsetProd (Finset.range m) (fun j _ ↦ factor_limit i j)).const_mul
        (Offset.num (m+1) i:ℂ)
  have h := (tendsto_finsetSum _ v).const_mul (-(↑(m+1).factorial:ℂ)⁻¹)
  rw [← Rat.cast_sum,numerator_rat,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,
    show -(↑(m+1).factorial:ℂ)⁻¹ * (-1)^m = (-1:ℂ)^(m+1) / (m+1).factorial by ring] at h
  exact h.congr' (Eventually.of_forall fun q ↦ (sample_eq m q).symm)

public lemma first_as_sample (t : q.Prime) (u : Odd q) (h : 2*(m+1)<q) :
    Means.chartPower q 1 (q+m+1) =
      (q:ℂ)^m * (↑(q+m)+1:ℂ) * sample m q / 2^q := by
  have e : Even (q-1) := by obtain ⟨k,e⟩ := u; exact ⟨k,by omega⟩
  rw [prime_polynomial t h.le,e.neg_pow,sample]
  have b : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  have y : (2:ℂ)^q = 2 * 2^(q-1) := by rw [← pow_succ',Nat.sub_add_cancel t.pos]
  rw [y]
  field_simp

public theorem first_limit (m : ℕ) :
    Tendsto (fun n ↦ (2:ℂ)^(prime n) / (prime n:ℂ)^(m+1) *
      Means.chartPower (prime n) 1 (prime n+m+1)) atTop
      (𝓝 ((-1:ℂ)^(m+1) / (m+1).factorial)) := by
  have b := ((relative (m+1:ℂ)).mul (sample_limit m)).comp prime_tendsto
  rw [one_mul] at b
  refine b.congr' ?_
  filter_upwards [prime_tendsto.eventually (eventually_gt_atTop (2*(m+1)))] with n e
  have t := is_prime n
  have h : Odd (prime n) := t.odd_of_ne_two (by omega)
  have y : (prime n:ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  rw [comp_apply,first_as_sample t h e,Nat.cast_add,pow_succ]
  field_simp
  ring

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
