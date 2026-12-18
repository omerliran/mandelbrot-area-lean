module

public import MandelbrotArea.SurgeryProfile
import Ray.Misc.Complex
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Conformal coordinates on the two sides of the unit circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open scoped ComplexConjugate

namespace Mirror

/-- The outer coordinate agrees with the inner coordinate on the circle. -/
@[expose] public def inside (x : ℂ) := 4*x

@[expose] public def reciprocal (x : ℂ) := 4*x⁻¹

@[expose] public def outside (x : ℂ) := conj (reciprocal x)

public lemma norm_inside (x : ℂ) : ‖inside x‖ = 4*‖x‖ := by
  rw [inside,norm_mul]
  norm_num

public lemma norm_outside (x : ℂ) : ‖outside x‖ = 4/‖x‖ := by
  rw [outside,Complex.norm_conj,reciprocal,norm_mul,norm_inv,div_eq_mul_inv]
  norm_num

public lemma agree (e : ‖x‖ = 1) : outside x = inside x := by
  have u : x*conj x = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,e]; norm_num
  have a : (conj x)⁻¹ = x := inv_eq_of_mul_eq_one_left u
  rw [outside,reciprocal,map_mul,map_inv₀,a,inside,map_ofNat]

public lemma inside_inj : Injective inside :=
  fun _ _ h ↦ mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0) h

public lemma outside_inj : Injective outside := by
  intro z w e
  have h := (starRingEnd ℂ).injective e
  exact inv_injective (mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0) h)

public lemma inside_deriv (x : ℂ) : HasDerivAt inside 4 x := by
  have d := (hasDerivAt_id' x).const_mul 4
  rw [mul_one] at d
  exact d

public lemma reciprocal_deriv (e : x ≠ 0) :
    HasDerivAt reciprocal (4*(-1/x^2)) x := by
  exact ((hasDerivAt_id' x).inv e).const_mul 4

public lemma outside_diff (e : x ≠ 0) : DifferentiableAt ℝ outside x :=
  Complex.conjCLE.differentiableAt.comp x
    ((reciprocal_deriv e).differentiableAt.restrictScalars ℝ)

public lemma conjugate_det : (Complex.conjCLE : PlaneMap).det = -1 := by
  rw [det_plane]
  simp

public lemma conjugate_dilation : Dilatation (Complex.conjCLE : PlaneMap) 1 := by
  have h : ‖(Complex.conjCLE : PlaneMap)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    simp
  rw [Dilatation,conjugate_det]
  norm_num
  simpa using pow_le_pow_left₀ (norm_nonneg _) h 2

public lemma outside_slope (e : x ≠ 0) :
    fderiv ℝ outside x = (Complex.conjCLE : PlaneMap).comp (fderiv ℝ reciprocal x) :=
  (Complex.conjCLE.hasFDerivAt.comp x
    ((reciprocal_deriv e).differentiableAt.restrictScalars ℝ).hasFDerivAt).fderiv

public lemma outside_dilation (e : x ≠ 0) : Dilatation (fderiv ℝ outside x) 1 := by
  rw [outside_slope e]
  simpa using conjugate_dilation.comp (Dilatation.holomorphic
    (reciprocal_deriv e).differentiableAt)

public lemma inside_det (x : ℂ) : |(fderiv ℝ inside x).det| = 16 := by
  rw [Complex.fderiv_det (inside_deriv x).differentiableAt,(inside_deriv x).deriv]
  norm_num

public lemma outside_det (e : x ≠ 0) : |(fderiv ℝ outside x).det| = 16 / ‖x‖^4 := by
  rw [outside_slope e,det_comp,conjugate_det,abs_mul,
    Complex.fderiv_det (reciprocal_deriv e).differentiableAt,(reciprocal_deriv e).deriv,
    abs_sq,norm_mul,norm_div,norm_neg,norm_one,norm_pow]
  norm_num
  ring

public lemma exterior_bound (e : 1 < ‖x‖) (b : 15/4 ≤ ‖outside x‖) : ‖x‖ ≤ 16/15 := by
  rw [norm_outside,le_div_iff₀ (by linarith : 0 < ‖x‖)] at b
  linarith

public lemma exterior_det (e : 1 < ‖x‖) (b : 15/4 ≤ ‖outside x‖) :
    8 ≤ |(fderiv ℝ outside x).det| := by
  have a : 0 < ‖x‖ := by linarith
  rw [outside_det (norm_pos_iff.mp a),le_div_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ a.le (exterior_bound e b) 4]

end Mirror

end
end MandelbrotArea.Periods.Surgery
