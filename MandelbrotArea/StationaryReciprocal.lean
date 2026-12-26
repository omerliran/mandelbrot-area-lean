module

public import MandelbrotArea.StationaryStrip
import MandelbrotArea.StationaryPowerGrowth
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Ray.Analytic.Analytic

/-!
# The periodic reciprocal

Two entire functions with the same simple zeros and unit derivatives
there have a holomorphic difference of reciprocals after removal of the
poles. Comparing with the exponential classifies the periodic limit.
-/

open Set Filter Function
open scoped Topology Real
open Complex (I)

namespace MandelbrotArea.Periods.Stationary
noncomputable section

namespace Reciprocal

variable {u v : ℂ → ℂ} {z t B : ℂ}

private def diff (v u : ℂ → ℂ) (z : ℂ) :=
  if v z = 0 then deriv (fun x ↦ 1 / dslope v z x - 1 / dslope u z x) z
  else 1 / v z - 1 / u z

private lemma away (u : ℂ → ℂ) (h : v z ≠ 0) : diff v u z = 1 / v z - 1 / u z :=
  ite_eq_right h

private lemma cancel_poles (av : AnalyticAt ℂ v z) (au : AnalyticAt ℂ u z)
    (vz : v z = 0) (uz : u z = 0) (dv : deriv v z = 1) (du : deriv u z = 1) :
    AnalyticAt ℂ (diff v u) z := by
  let g (x : ℂ) := 1 / dslope v z x - 1 / dslope u z x
  have nv : dslope v z z ≠ 0 := by rw [dslope_same, dv]; exact one_ne_zero
  have nu : dslope u z z ≠ 0 := by rw [dslope_same, du]; exact one_ne_zero
  have an : AnalyticAt ℂ g z :=
    (analyticAt_const.div av.dslope nv).sub (analyticAt_const.div au.dslope nu)
  have gz : g z = 0 := by simp [g, dslope_same, dv, du]
  refine (an.dslope (c := z)).congr ?_
  filter_upwards [(av.dslope (c := z)).continuousAt.eventually_ne nv] with x hx
  by_cases h : x = z
  · subst x
    rw [dslope_same, diff, ite_eq_left vz]
  have vx : v x ≠ 0 := by
    intro e
    rw [dslope_of_ne _ h, slope_def_field, vz, e, sub_zero, zero_div] at hx
    exact hx rfl
  rw [away u vx, dslope_of_ne _ h, slope_def_field, gz, sub_zero]
  unfold g
  rw [dslope_of_ne _ h, dslope_of_ne _ h, slope_def_field, slope_def_field, vz, uz,
    sub_zero, sub_zero, div_div_eq_mul_div, div_div_eq_mul_div, one_mul, sub_div,
    div_right_comm _ _ (x-z), div_self (sub_ne_zero.mpr h),
    div_right_comm _ _ (x-z), div_self (sub_ne_zero.mpr h)]

private lemma diff_analytic (a : AnalyticOnNhd ℂ v univ) (b : AnalyticOnNhd ℂ u univ)
    (zero : ∀ z, v z = 0 ↔ u z = 0)
    (slope : ∀ z, v z = 0 → deriv v z = 1 ∧ deriv u z = 1) :
    AnalyticOnNhd ℂ (diff v u) univ := by
  intro z hz
  by_cases h : v z = 0
  · exact cancel_poles (a z hz) (b z hz) h ((zero z).mp h) (slope z h).1 (slope z h).2
  have hu := (zero z).not.mp h
  have an : AnalyticAt ℂ (fun x ↦ 1 / v x - 1 / u x) z :=
    (analyticAt_const.div (a z hz) h).sub (analyticAt_const.div (b z hz) hu)
  exact an.congr (((a z hz).continuousAt.eventually_ne h).mono fun _ l ↦ (away u l).symm)

private lemma diff_periodic (a : AnalyticOnNhd ℂ v univ)
    (d : AnalyticOnNhd ℂ (diff v u) univ) (p : Periodic v 1) (q : Periodic u 1)
    (nz : v I ≠ 0) : Periodic (diff v u) 1 := by
  have e : AnalyticOnNhd ℂ (fun x ↦ diff v u (x+1)) univ :=
    fun x _ ↦ (d (x+1) (mem_univ _)).comp (f := fun z : ℂ ↦ z+1)
      (analyticAt_id.add analyticAt_const)
  have h : (fun x ↦ diff v u (x+1)) = diff v u := by
    refine e.eq_of_eventuallyEq d (z₀ := I) ?_
    filter_upwards [(a I (mem_univ _)).continuousAt.eventually_ne nz] with z hz
    rw [away u ((p z).trans_ne hz), away u hz, p z, q z]
  exact fun z ↦ congrFun h z

private def L : ℂ := 2 * π * I

private lemma nonzero : L ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero

private def model (t z : ℂ) := (Complex.exp (z*t) - 1) / t

private lemma model_deriv (ht : t ≠ 0) (z : ℂ) :
    HasDerivAt (model t) (Complex.exp (z*t)) z := by
  simpa only [one_mul, mul_div_cancel_right₀ _ ht] using!
    ((((hasDerivAt_id' z).mul_const t).cexp.sub_const 1).div_const t)

private lemma model_zero (z : ℂ) : model L z = 0 ↔ ∃ m : ℤ, z = m := by
  rw [model, div_eq_zero_iff, or_iff_left nonzero, sub_eq_zero, Complex.exp_eq_one_iff]
  exact exists_congr fun m ↦ mul_left_inj' nonzero

private lemma model_slope (z : ℂ) (h : model L z = 0) : deriv (model L) z = 1 := by
  rw [(model_deriv nonzero z).deriv]
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right nonzero)

private lemma model_periodic : Periodic (model L) 1 := by
  intro z
  rw [model, model, add_mul, one_mul, Complex.exp_add,
    show Complex.exp L = 1 from Complex.exp_two_pi_mul_I, mul_one]

private lemma exp_gap (z : ℂ) (h : 1 ≤ |z.im|) :
    1/2 ≤ ‖Complex.exp (z*L) - 1‖ := by
  have re : (z*L).re = -(z.im * (2*π)) := by
    simp [L, ← mul_assoc, Complex.mul_im]
  have p : 1 ≤ 2*π := by linarith only [Real.pi_gt_three]
  rcases le_abs.mp h with l | l
  · have le : ‖Complex.exp (z*L)‖ ≤ 1/2 := by
      rw [Complex.norm_exp, re, Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have m := one_le_mul_of_one_le_of_one_le l p
      linarith only [m, Real.add_one_le_exp (z.im * (2*π))]
    have low := norm_sub_norm_le (1:ℂ) (Complex.exp (z*L))
    rw [norm_one, norm_sub_rev] at low
    linarith only [le, low]
  · have ge : 2 ≤ ‖Complex.exp (z*L)‖ := by
      rw [Complex.norm_exp, re, ← neg_mul]
      have m := one_le_mul_of_one_le_of_one_le l p
      linarith only [m, Real.add_one_le_exp (-z.im * (2*π))]
    have low := norm_sub_norm_le (Complex.exp (z*L)) 1
    rw [norm_one] at low
    linarith only [ge, low]

private lemma model_bound (z : ℂ) (h : 1 ≤ |z.im|) :
    ‖1 / model L z‖ ≤ 2 * ‖L‖ := by
  have e := exp_gap z h
  rw [model, div_div_eq_mul_div, one_mul, norm_div, div_le_iff₀ (by linarith only [e])]
  linarith only [mul_le_mul_of_nonneg_left e (norm_nonneg L)]

private lemma constant (a : AnalyticOnNhd ℂ v univ) (p : Periodic v 1)
    (zero : ∀ z, v z = 0 ↔ model L z = 0) (slope : ∀ m : ℤ, deriv v m = 1)
    (growth : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ |z.im| → ‖1 / v z‖^2 ≤ C * (1 + ‖z‖)^3) :
    ∃ B : ℂ, ∀ z : ℂ, v z ≠ 0 → 1 / v z - 1 / model L z = B := by
  have nz (z : ℂ) (h : 1 ≤ |z.im|) : v z ≠ 0 := by
    intro he
    obtain ⟨m,rfl⟩ := (model_zero z).mp ((zero z).mp he)
    norm_num at h
  have md : Differentiable ℂ (model L) := fun z ↦ (model_deriv nonzero z).differentiableAt
  have d : AnalyticOnNhd ℂ (diff v (model L)) univ := by
    refine diff_analytic a (fun z _ ↦ md.analyticAt z) zero ?_
    intro z hz
    have h := (zero z).mp hz
    refine ⟨?_, model_slope z h⟩
    obtain ⟨m,rfl⟩ := (model_zero z).mp h
    exact slope m
  have per := diff_periodic a d p model_periodic (nz I (by simp))
  obtain ⟨C,g⟩ := growth
  have grow : ∃ K : ℝ, ∀ z : ℂ, 1 ≤ |z.im| → ‖diff v (model L) z‖ ≤ K * (1 + ‖z‖)^3 := by
    refine ⟨C + (1 + 2*‖L‖), fun z hz ↦ ?_⟩
    rw [away _ (nz z hz)]
    have b := model_bound z hz
    have c : 1 ≤ (1 + ‖z‖)^3 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z))
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    have g' : ‖1 / v z‖ ≤ ‖1 / v z‖^2 + 1 := by
      nlinarith [sq_nonneg (‖1 / v z‖ - 1)]
    linarith only [b,g',g z hz,le_mul_of_one_le_right (by positivity : 0 ≤ 1+2*‖L‖) c]
  refine ⟨diff v (model L) 0, fun z h ↦ ?_⟩
  rw [← away _ h]
  exact periodic_growth (fun x ↦ (d x (mem_univ _)).differentiableAt) per grow z

private lemma alternatives (zero : ∀ z, v z = 0 ↔ model L z = 0)
    (eq : ∀ z, v z ≠ 0 → 1 / v z - 1 / model L z = B) : B = 0 ∨ B = L := by
  by_cases b : B = 0
  · exact Or.inl b
  right
  by_contra h
  have n := nonzero
  have nz : 1-L/B ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt (div_eq_one_iff_eq b).mp (Ne.symm h)))
  let z := Complex.log (1-L/B) / L
  have m : model L z = -(1/B) := by
    rw [model, show z*L = Complex.log (1-L/B) from div_mul_cancel₀ _ n, Complex.exp_log nz]
    field_simp
    ring
  have vz : v z ≠ 0 := (zero z).not.mpr (by rw [m]; exact neg_ne_zero.mpr (div_ne_zero one_ne_zero b))
  have e := eq z vz
  rw [m, one_div, one_div, inv_neg, one_div, inv_inv, sub_neg_eq_add, add_eq_right] at e
  exact inv_ne_zero vz e

private lemma opposite (z : ℂ) : model (-L) z = model L z / Complex.exp (z*L) := by
  have n := nonzero
  have e := Complex.exp_ne_zero (z*L)
  rw [model, model, mul_neg, Complex.exp_neg]
  field_simp
  ring

private lemma classify (zero : ∀ z, v z = 0 ↔ model L z = 0)
    (eq : ∀ z, v z ≠ 0 → 1 / v z - 1 / model L z = B) :
    v = model L ∨ v = model (-L) := by
  rcases alternatives zero eq with h | h
  · left
    funext z
    by_cases vz : v z = 0
    · exact vz.trans ((zero z).mp vz).symm
    have e := sub_eq_zero.mp ((eq z vz).trans h)
    rw [one_div, one_div] at e
    exact inv_injective e
  · right
    funext z
    rw [opposite]
    by_cases vz : v z = 0
    · rw [(zero z).mp vz, zero_div, vz]
    have nz := (zero z).not.mp vz
    have e := sub_eq_iff_eq_add.mp ((eq z vz).trans h)
    have E : Complex.exp (z*L) = L*model L z + 1 := by
      rw [model, mul_div_cancel₀ _ nonzero, sub_add_cancel]
    apply inv_injective
    rw [← one_div, e, inv_div, E, add_div, mul_div_cancel_right₀ _ nz]

private lemma solves (ht : t ≠ 0) (z : ℂ) :
    deriv (model t) z - 1 = t * model t z := by
  rw [(model_deriv ht z).deriv, model, mul_div_cancel₀ _ ht]

end Reciprocal

open Reciprocal

/-- The periodic limit with precisely the integer zeros and unit slopes
satisfies a constant-coefficient differential equation. -/
public theorem reciprocal {v : ℂ → ℂ} (a : AnalyticOnNhd ℂ v univ) (p : Periodic v 1)
    (zero : ∀ z : ℂ, v z = 0 ↔ ∃ m : ℤ, z = m) (slope : ∀ m : ℤ, deriv v m = 1)
    (growth : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ |z.im| → ‖1 / v z‖^2 ≤ C * (1 + ‖z‖)^3) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ z : ℂ, deriv v z - 1 = A * v z := by
  have same (z : ℂ) := (zero z).trans (model_zero z).symm
  obtain ⟨B, eq⟩ := constant a p same slope growth
  rcases classify same eq with h | h
  · rw [h]
    exact ⟨L, nonzero, solves nonzero⟩
  · rw [h]
    exact ⟨-L, neg_ne_zero.mpr nonzero, solves (neg_ne_zero.mpr nonzero)⟩

end
end MandelbrotArea.Periods.Stationary
