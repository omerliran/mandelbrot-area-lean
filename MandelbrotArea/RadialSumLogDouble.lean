module

public import MandelbrotArea.RadialSumLogLinear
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
# The first difference of the Cauchy kernel at the main center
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

@[expose] public def pole (c z : ℂ) := (c-z)⁻¹

public lemma pole_analytic (u : c ≠ z) : AnalyticAt ℂ (pole c) z :=
  (analyticAt_const.fun_sub analyticAt_id).fun_inv (sub_ne_zero.mpr u)

public lemma test_equality {a : ↑centers} (u : a ∈ Susceptibility.roots n)
    (h : AnalyticAt ℂ f a.val) : tested n a.val f = kernel n a f :=
  tested_root a u h

public theorem weighted_pole {a : ↑centers} (u : a ∈ Susceptibility.roots n)
    (h : AnalyticAt ℂ f a.val) (b : c ≠ a.val) :
    ContinuousAt (fun t ↦ kernel n a (fun z ↦ f z * pole t z)) c := by
  let A := fun w ↦ numerator (n+1) a.val w * f (a.val+w)
  have d : AnalyticAt ℂ A 0 := (numerator_analytic _ _).fun_mul
    (h.comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero _))
  have z := (polar_analytic (n+1) A (sub_ne_zero.mpr b)).continuousAt
  apply (z.comp_of_eq (show ContinuousAt (fun t : ℂ ↦ t-a.val) c from
    continuousAt_id.sub continuousAt_const) rfl).congr
  filter_upwards [eventually_ne_nhds b] with w v
  rw [comp_apply,polar_coeff d (sub_ne_zero.mpr v),← test_equality u
    (h.fun_mul (pole_analytic v)),tested]
  simp only [A,pole,sub_add_eq_sub_sub,mul_assoc]

public theorem pole_difference {a : ↑centers} (u : a ∈ Susceptibility.roots n)
    (h : AnalyticAt ℂ f a.val) (b : 0 ≠ a.val) (v : c ≠ a.val) :
    kernel n a (fun z ↦ f z * pole c z) =
      kernel n a (fun z ↦ f z * pole 0 z) +
      (-c) * kernel n a (fun z ↦ (f z * pole 0 z) * pole c z) := by
  have s := h.fun_mul (pole_analytic b)
  have r := s.fun_mul (pole_analytic v)
  have t := h.fun_mul (pole_analytic v)
  let X := fun w ↦ numerator (n+1) a.val w
  have d : AnalyticAt ℂ (fun w ↦ X w * (f (a.val+w) * pole 0 (a.val+w))) 0 :=
    (numerator_analytic _ _).fun_mul
      (s.comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero _))
  have e : AnalyticAt ℂ (fun w ↦
      X w * (f (a.val+w) * pole 0 (a.val+w) * pole c (a.val+w))) 0 :=
    (numerator_analytic _ _).fun_mul
      (r.comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero _))
  rw [← test_equality u t,← test_equality u s,← test_equality u r,tested,tested,tested,
    ← Reversion.scale e,← coeff_add d (analyticAt_const.fun_mul e)]
  apply coeff_congr
  have p : ContinuousAt (fun w ↦ a.val+w) 0 := continuousAt_const.add continuousAt_id
  have k := p.eventually_ne (show (a.val+0) ≠ c by rwa [add_zero,ne_comm])
  have l := p.eventually_ne (show (a.val+0) ≠ 0 by rwa [add_zero,ne_comm])
  filter_upwards [k,l] with w i j
  have z : c-(a.val+w) ≠ 0 := sub_ne_zero.mpr i.symm
  dsimp only [X,pole]
  rw [zero_sub]
  field_simp
  ring

@[expose] public def doublePole (c z : ℂ) := pole 0 z * pole c z

public theorem double_limit (t : 1 < p) (v : p ∣ n+1) :
    Tendsto (fun c ↦ (exactPower p ((n+1)/p) c -
        2*(count p:ℂ)*(2:ℂ)⁻¹^(n+1)) / c)
      (𝓝[≠] (0:ℂ)) (𝓝 (-(∑ a ∈ exactCenters p, kernel n a (doublePole 0)))) := by
  have d (a : ↑centers) (l : a ∈ exactCenters p) : a ∈ Susceptibility.roots n :=
    root_iff.mpr (show duration a.val ∣ n+1 by rwa [exactCenter_iff.mp l])
  have b : Tendsto (fun c ↦ ∑ a ∈ exactCenters p, kernel n a (doublePole c))
      (𝓝[≠] (0:ℂ)) (𝓝 (∑ a ∈ exactCenters p, kernel n a (doublePole 0))) := by
    refine tendsto_finsetSum _ fun a l ↦ ?_
    have h := (center_ne t l).symm
    exact (weighted_pole (d a l) (pole_analytic h) h).continuousWithinAt
  refine b.neg.congr' ?_
  have h : ∀ᶠ c : ℂ in 𝓝[≠] (0:ℂ), ∀ a ∈ exactCenters p, c ≠ (a:↑centers).val :=
    (eventually_all_finset _).mpr (fun _ l ↦
      (eventually_ne_nhds (center_ne t l).symm).filter_mono nhdsWithin_le_nhds)
  filter_upwards [eventually_allowed (by omega : 0 < p),h,self_mem_nhdsWithin] with c u e z
  have y : c ≠ 0 := z
  rw [regular_kernel u v,← sum_kernel t v,← Finset.sum_sub_distrib,Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a l ↦ ?_
  have m := pole_difference (d a l) (analyticAt_const (v:=(1:ℂ)))
    (center_ne t l).symm (e a l)
  simp only [one_mul] at m
  change -kernel n a (doublePole c) = (kernel n a (pole c) - kernel n a (pole 0))/c
  rw [m,add_sub_cancel_left,eq_div_iff y]
  unfold doublePole
  ring

public theorem sum_double (t : 1 < p) (v : p ∣ n+1) :
    ∑ a ∈ exactCenters p, kernel n a (doublePole 0) =
      -(n+1:ℂ) * (2:ℂ)⁻¹^(n+1) * mu p := by
  have y := (double_limit t v).const_mul ((2:ℂ)^(n+1))
  have b := linear_expansion t ((n+1)/p)
  rw [Nat.mul_div_cancel' v] at b
  have e := tendsto_nhds_unique_of_eventuallyEq y b (by
    filter_upwards with c
    rw [← mul_div_assoc,mul_sub,inv_pow,
      mul_left_comm ((2:ℂ)^(n+1)) (2*(count p:ℂ)),mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)),
      mul_one])
  apply mul_left_cancel₀ (show (2:ℂ)^(n+1) ≠ 0 from pow_ne_zero _ (by norm_num))
  rw [mul_neg,neg_eq_iff_eq_neg] at e
  rw [e,inv_pow]
  push_cast
  field_simp

@[expose] public def doubleRate (U : ↑components) (w : ℂ) :=
  doublePole 0 (extended U w) * deriv (extended U) w

public theorem double_sum (t : 1 < p) (v : 0 < k) :
    ∑ U ∈ Collar.block p, coeff (doubleRate U) (k-1) =
      -(k:ℂ) * (2:ℂ)⁻¹^(p*k) * mu p := by
  have a : 0 < p := by omega
  have u := Nat.mul_pos a v
  have e : p ∣ p*k-1+1 := by rw [Nat.sub_add_cancel u]; exact dvd_mul_right _ _
  have h := sum_double t e
  rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel u,TracePair.Means.centers_eq,
    Finset.sum_image Tip.inject_central.injOn] at h
  apply mul_left_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast a.ne')
  rw [show (p:ℂ) * (-(k:ℂ) * (2:ℂ)⁻¹^(p*k) * mu p) =
      -((p*k:ℕ):ℂ) * (2:ℂ)⁻¹^(p*k) * mu p by push_cast; ring,
    ← h,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro U l
  rw [kernel,Tip.length_eq,Collar.mem_block.mp l,Nat.sub_add_cancel u,
    Nat.mul_div_cancel_left _ a]
  congr 1
  apply coeff_congr
  filter_upwards [Tip.near_center U,(Tip.near_center U).deriv] with w x y
  rw [doubleRate,x,y]

end LogMean

end
end MandelbrotArea.Periods.RadialSum
