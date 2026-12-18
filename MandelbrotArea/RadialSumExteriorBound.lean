module

public import MandelbrotArea.RadialSumExteriorPolar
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
# Power trace bounds with the exact exponential rate in the parameter variable
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Exterior

open Susceptibility
open Lauricella (K)

open Real (circleAverage)
open Means

public lemma param (b : 1 < B) : 2 < B*(B+1) := by nlinarith

public lemma identification (b : 1 < B) (h : ‖c‖ = B*(B+1)) (t : 0 < p) (u : 0 < k) :
    exactPower p k c = mixed (p*k-1) p 0 c := by
  have y := Nat.mul_pos t u
  have d : p ∣ p*k-1+1 := by rw [Nat.sub_add_cancel y]; exact dvd_mul_right _ _
  have l := exact_kernel (repelling b h) d
  rw [Nat.sub_add_cancel y,Nat.mul_div_cancel_left _ t] at l
  rw [l,mixed]
  refine Finset.sum_congr rfl fun a e ↦ ?_
  have r : a ∈ Susceptibility.roots (p*k-1) := root_iff.mpr (by rwa [exactCenter_iff.mp e])
  have v : c ≠ a.val := fun q ↦ (param b).not_ge (by rw [← h,q]; exact location _)
  have w : AnalyticAt ℂ (fun z ↦ (c-z)⁻¹) a.val :=
    (analyticAt_const.fun_sub analyticAt_id).fun_inv (sub_ne_zero.mpr v)
  simp only [pow_zero,one_mul,tested_root a r w,kernel]

public theorem row_bound (b : 1 < B) (t : 0 < p) (u : 0 < k) (m : ℕ) :
    ‖Means.row (p*k-1) p m‖ ≤
      (B*(B+1))^(m+1) * (2^p * ((2*B)^p)⁻¹^k) := by
  have y := coefficient (param b) (p*k-1) p 0 m
  rw [Nat.zero_add] at y
  rw [← y]
  refine Real.norm_circleAverage_le_circleAverage_norm.trans
    (Real.circleAverage_mono_on_of_le_circle ?_ ?_)
  · apply ContinuousOn.circleIntegrable zero_le_one
    exact ((show Continuous (fun w : ℂ ↦ ((↑(B*(B+1)):ℂ)*w)^(m+1)) by
      fun_prop).continuousOn.mul (mixed_cont (param b) _ _ _)).norm
  intro w l
  have h : ‖(↑(B*(B+1)):ℂ)*w‖ = B*(B+1) := by
    rw [norm_mul,show ‖w‖ = 1 by simpa using l,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (by linarith [param b])]
  rw [norm_mul,norm_pow,h,← identification b h t u]
  exact mul_le_mul_of_nonneg_left (exact_bound b h t k) (pow_nonneg (by linarith [param b]) _)

public theorem term_bound (b : 1 < B) (t : 0 < p) (u : 0 < k) (v : 0 < j) :
    ↑p * (k:ℝ) * ‖(Moving.term p j k:ℂ)‖ ≤
      j * ((B*(B+1))^j * (2^p * ((2*B)^p)⁻¹^k)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  have d := congrArg norm (Means.row_eq t u m)
  rw [← Nat.cast_succ,norm_mul,Complex.norm_natCast,norm_mul,norm_mul,Complex.norm_natCast,
    Complex.norm_natCast,← Moving.term_trace] at d
  rw [← d]
  exact mul_le_mul_of_nonneg_left (row_bound b t u m) (Nat.cast_nonneg _)

public theorem at_two (t : 0 < p) (u : 0 < k) (v : 0 < j) :
    ↑p * (k:ℝ) * ‖(Moving.term p j k:ℂ)‖ ≤
      j * 2^j * ((2:ℝ)⁻¹)^(p*(k-1)) := by
  let F := fun B : ℝ ↦ (j:ℝ) * ((B*(B+1))^j * (2^p * ((2*B)^p)⁻¹^k))
  have d : ContinuousAt F 1 := by unfold F; fun_prop (disch:=norm_num)
  have e := ge_of_tendsto (d.continuousWithinAt (s:=Ioi 1)).tendsto
    (show ∀ᶠ B in 𝓝[>] (1:ℝ), ↑p * (k:ℝ) * ‖(Moving.term p j k:ℂ)‖ ≤ F B from
      by filter_upwards [self_mem_nhdsWithin] with B b; exact term_bound b t u v)
  refine e.trans_eq ?_
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  simp only [F,one_add_one_eq_two,one_mul,mul_one,Nat.succ_sub_one,pow_mul,inv_pow]
  field_simp
  rw [pow_succ']

public theorem coarse (t : 0 < p) (u : 0 < k) (v : 0 < j) :
    ↑p * (k:ℝ) * ‖(Moving.term p j k:ℂ)‖ ≤ j * 2^j := by
  refine (at_two t u v).trans (mul_le_of_le_one_right (by positivity) ?_)
  exact pow_le_one₀ (by norm_num) (by norm_num)

end TracePair.Exterior

end
end MandelbrotArea.Periods.RadialSum
