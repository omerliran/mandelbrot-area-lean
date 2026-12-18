module

public import MandelbrotArea.DynamicalCurvature
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A sharp bound on the reciprocal coefficient of a univalent disk
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open MeasureTheory

@[expose] public def ratio (f : ℂ → ℂ) (z : ℂ) :=
  deriv f 0 / dslope f 0 z

@[expose] public def first (f : ℂ → ℂ) := deriv (ratio f) 0

@[expose] public def second (f : ℂ → ℂ) := deriv (deriv (ratio f)) 0 / 2

public structure Sheet (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f disk
  inj : InjOn f disk

namespace Sheet
variable (s : Sheet f)
include s

public lemma regular : deriv f 0 ≠ 0 :=
  s.inj.deriv_ne_zero isOpen_ball Charts.center_mem (s.analytic _ Charts.center_mem)

public lemma slope_ne (p : z ∈ disk) : dslope f 0 z ≠ 0 := by
  by_cases e : z = 0
  · rw [e,dslope_same]; exact s.regular
  rw [dslope_of_ne f e,slope_def_field,sub_zero]
  exact div_ne_zero (sub_ne_zero.mpr fun h ↦ e (s.inj p Charts.center_mem h)) e

public lemma one : ratio f 0 = 1 := by
  rw [ratio,dslope_same,div_self s.regular]

public lemma along : AnalyticOnNhd ℂ (ratio f) disk :=
  fun _ p ↦ analyticAt_const.div (s.analytic _ p).dslope (s.slope_ne p)

public lemma out (p : z ∈ norm_Ioi 1) : z * ratio f z⁻¹ = deriv f 0 / (f z⁻¹ - f 0) := by
  have t : 1 < ‖z‖ := p
  have e : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have a : z⁻¹ ∈ disk := mem_ball_zero_iff.mpr (by rw [norm_inv];exact inv_lt_one_of_one_lt₀ t)
  have b := sub_ne_zero.mpr (fun h : f z⁻¹ = f 0 ↦ (inv_ne_zero e) (s.inj a Charts.center_mem h))
  rw [ratio,dslope_of_ne f (inv_ne_zero e),slope_def_field,sub_zero]
  field_simp

public lemma outside : InjOn (fun z ↦ z * ratio f z⁻¹) (norm_Ioi 1) := by
  have b {v : ℂ} (e : v ∈ norm_Ioi 1) : v⁻¹ ∈ disk :=
    mem_ball_zero_iff.mpr (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ e)
  intro x hx y hy h
  dsimp only at h
  rw [s.out hx,s.out hy,div_eq_mul_inv,div_eq_mul_inv] at h
  exact inv_injective (s.inj (b hx) (b hy) (sub_left_injective
    (inv_injective (mul_left_cancel₀ s.regular h))))

public theorem norm_second : ‖second f‖ ≤ 1 := by
  have t := gronwall_volume_le_two s.along s.one s.outside
  have h := (measureReal_nonneg.trans t)
  rw [iteratedDeriv_eq_iterate] at h
  change 0 ≤ π - π * ‖second f‖^2 at h
  have w : ‖second f‖^2 ≤ 1 :=
    le_of_mul_le_mul_left (by linarith only [h]) Real.pi_pos
  nlinarith only [w,sq_nonneg (‖second f‖-1)]

end Sheet

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
