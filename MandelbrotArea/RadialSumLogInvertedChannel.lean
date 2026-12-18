module

public import MandelbrotArea.RadialSumLogInvertedTrace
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
# Negative powers of the moving centers from the trace after the gap
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Post.Inverted

@[expose] public def primitive (m : ℕ) (z : ℂ) := -(z⁻¹^(m+1))/(m+1:ℂ)

@[expose] public def model (m : ℕ) (U : ↑components) (t : ℂ) :=
  primitive m (deformed U t)
@[expose] public def standard (m : ℕ) (U : ↑components) (w : ℂ) :=
  primitive m (extended U w)

public lemma number (m : ℕ) : (m+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m

public lemma primitive_analytic (m : ℕ) (h : z ≠ 0) : AnalyticAt ℂ (primitive m) z :=
  (((analyticAt_id.fun_inv h).fun_pow _).fun_neg).fun_div analyticAt_const (number m)

public lemma model_analytic (m : ℕ) (d : 1 < period U) :
    AnalyticAt ℂ (model m U) 0 :=
  (primitive_analytic m (origin_ne d)).comp_of_eq (deformed_analytic d) (deformed_zero d)

public lemma primitive_deriv (m : ℕ) (a : HasDerivAt f z w) (t : f w ≠ 0) :
    HasDerivAt (fun v ↦ primitive m (f v)) (z * (f w)⁻¹^(m+2)) w := by
  convert (((a.fun_inv t).fun_pow (m+1)).neg.div_const (m+1:ℂ)) using 1
  · rfl
  rw [Nat.cast_succ,Nat.add_sub_cancel,pow_add]
  have u := number m
  field_simp

public lemma standard_deriv (m : ℕ) (d : 1 < period U) (e : period U*(k+1) = n+1) :
    (fun w ↦ deriv (standard m U) w * (density U w)⁻¹^(k+1)) =ᶠ[𝓝 0]
      fun w ↦ (-1:ℂ)^(n+1+m) * Test.rate (Gap.test (n+1+m)) U w := by
  have a := analyticChart U (by simp : ‖(0:ℂ)‖ < 1)
  filter_upwards [a.eventually_analyticAt,a.continuousAt.eventually_ne (origin_ne d)] with w u t
  have v := primitive_deriv m u.differentiableAt.hasDerivAt t
  unfold standard
  rw [v.deriv,density,← inv_pow,← pow_mul,e,Test.rate,Gap.test,pole,zero_sub,
    inv_neg,neg_eq_neg_one_mul ((extended U w)⁻¹),mul_pow]
  have s : ((-1:ℂ)^(n+1+m))^2 = 1 := by
    rw [← pow_mul,mul_comm (n+1+m),pow_mul,neg_one_sq,one_pow]
  rw [mul_assoc,← pow_add,show m+2+(n+1)=n+1+m+1+1 by omega,
    pow_succ (-1:ℂ) (n+1+m+1),pow_succ (-1:ℂ) (n+1+m)]
  linear_combination -deriv (extended U) w * (extended U w)⁻¹^(n+1+m+1+1) * s

public theorem model_coeff (m : ℕ) (d : 1 < period U) (e : period U*(k+1) = n+1) :
    coeff (model m U) (k+1) = (-1:ℂ)^(n+1+m) * Test.entry (Gap.test (n+1+m)) U k := by
  have a : (fun w ↦ model m U (w*density U w)) =ᶠ[𝓝 0] standard m U := by
    filter_upwards [substitution d] with w h
    rw [model,h,standard]
  have b := Reversion.invert (density_analytic U) (density_nonzero d) (model_analytic m d) a k
  have h := analyticChart U (by simp : ‖(0:ℂ)‖ < 1)
  have v : AnalyticAt ℂ (Test.rate (Gap.test (n+1+m)) U) 0 :=
    (((pole_analytic (origin_ne d).symm).comp h).fun_pow _).fun_mul h.deriv
  rw [coeff_congr (standard_deriv m d e),Reversion.scale v] at b
  rw [Test.entry,← mul_div_assoc,eq_div_iff (number k),mul_comm]
  exact b

@[expose] public def total (m n : ℕ) :=
  ∑ p ∈ n.divisors.erase 1, ∑ U ∈ Collar.block p, coeff (model m U) (n/p)

public lemma entry_sum (m : ℕ) (d : p ∈ (n+1).divisors.erase 1) (b : U ∈ Collar.block p) :
    coeff (model m U) ((n+1)/p) = (-1:ℂ)^(n+1+m) *
      Test.channel (Gap.test (n+1+m)) (n+1) U := by
  obtain ⟨u,t⟩ := Finset.mem_erase.mp d
  have z := Nat.dvd_of_mem_divisors t
  have v := divisor_pos t
  have a := Collar.mem_block.mp b
  have s := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) z) v
  have e : period U * ((n+1)/p-1+1) = n+1 := by
    rw [a,Nat.sub_add_cancel s,Nat.mul_div_cancel' z]
  have r := model_coeff m (by omega : 1 < period U) e
  rwa [Nat.sub_add_cancel s,← show (n+1)/period U-1 = (n+1)/p-1 by rw [a]] at r

public theorem full_channel (m n : ℕ) :
    coeff (Gap.combined n) (n+1+m+1) = -(n+1:ℂ) * total m (n+1) := by
  rw [Gap.combined_laurent,pow_succ,total,Finset.mul_sum,Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p t ↦ Finset.sum_congr rfl fun U b ↦ ?_
  rw [entry_sum m t b]
  ring

public theorem first_channel (n : ℕ) :
    total 0 (n+1) = 2*coeff (corePower 2) (n+1)-correction (n+1) := by
  have h := full_channel 0 n
  rw [Nat.add_zero,combined_coeff] at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr (number n)) h.symm

end Post.Inverted

end LogMean

end
end MandelbrotArea.Periods.RadialSum
