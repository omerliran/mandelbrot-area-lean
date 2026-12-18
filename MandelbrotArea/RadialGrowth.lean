module

public import MandelbrotArea.PreSchwarzian
public import Ray.Koebe.Koebe
public import Ray.Koebe.Bieberbach
public import Ray.Schwarz.Mobius
public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The sharp upper derivative bound

Along a radius, the square of the derivative norm times
(1-t)⁶/(1+t)² is nonincreasing.
-/

open Filter Set Metric Function
open scoped ComplexConjugate InnerProductSpace
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section

private def weight (t : ℝ) := (1-t)^6/(1+t)^2

private lemma weight_derivative {t : ℝ} (l : 0 ≤ t) :
    HasDerivAt weight (-2 * ((1-t)^5/(1+t)^3) * (4+2*t)) t := by
  have p : 0 < 1+t := by linarith
  apply (((hasDerivAt_id' t).const_sub 1).fun_pow 6 |>.fun_div
    (((hasDerivAt_id' t).const_add 1).fun_pow 2) (pow_ne_zero _ p.ne')).congr_deriv
  push_cast
  field_simp
  ring

private lemma decline {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (l : 0 ≤ t) (v : t < 1)
    (d : HasDerivAt g g' t) (h : (1-t^2)*‖g'‖ ≤ (4+2*t)*‖g t‖) :
    ∃ w ≤ 0, HasDerivAt (fun s ↦ ‖g s‖^2 * weight s) w t := by
  refine ⟨_,?_,d.norm_sq.fun_mul (weight_derivative l)⟩
  have a := (le_abs_self _).trans (abs_real_inner_le_norm (g t) g')
  have e : (1-t^2)*inner ℝ (g t) g' ≤ (4+2*t)*‖g t‖^2 := by
    have c : 0 ≤ 1-t^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left a c,mul_le_mul_of_nonneg_right h (norm_nonneg (g t))]
  have k := mul_le_mul_of_nonneg_left e
    (show 0 ≤ (1-t)^5/(1+t)^3 by
      have : 0 ≤ 1-t := by linarith
      positivity)
  have w : weight t = (1-t)^5/(1+t)^3*(1-t^2) := by
    have p : 0 < 1+t := by linarith
    unfold weight
    field_simp
    ring
  rw [w]
  linarith

public lemma radial_deriv {g : ℂ → ℂ} {t : ℝ} (u : ℂ) (a : AnalyticAt ℂ g (u*t)) :
    HasDerivAt (fun s : ℝ ↦ g (u*s)) (deriv g (u*t)*u) t := by
  have h := a.differentiableAt.hasDerivAt.comp (t:ℂ)
    ((hasDerivAt_id' (t:ℂ)).const_mul u)
  rw [mul_one] at h
  exact h.comp_ofReal

variable {f : ℂ → ℂ} {u : ℂ} {r : ℝ}
    (a : AnalyticOnNhd ℂ f (ball 0 1)) (ni : InjOn f (ball 0 1))

public lemma ray_norm (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) : ‖u*t‖ = t := by
  rw [norm_mul,hu,one_mul,Complex.norm_real,Real.norm_of_nonneg ht]

include a ni in
public theorem derivative_radial (hu : ‖u‖ = 1) (l : 0 ≤ r) (h : r < 1) :
    ‖deriv f (u*r)‖ ≤ ‖deriv f 0‖*(1+r)/(1-r)^3 := by
  let P := fun t : ℝ ↦ ‖deriv f (u*t)‖^2*weight t
  have d (t : ℝ) (ht : t ∈ Icc 0 r) : ∃ w ≤ 0, HasDerivAt P w t := by
    have k := ray_norm hu ht.1
    have z : ‖u*t‖ < 1 := k.trans_lt (ht.2.trans_lt h)
    have b := (a _ (mem_ball_zero_iff.mpr z)).deriv
    apply decline ht.1 (ht.2.trans_lt h) (radial_deriv u b)
    rw [norm_mul,hu,mul_one]
    simpa only [k] using pre_schwarzian a ni z
  have q : DifferentiableOn ℝ P (Icc 0 r) := fun t ht ↦
    (d t ht).choose_spec.2.differentiableAt.differentiableWithinAt
  have p : AntitoneOn P (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) q.continuousOn (q.mono interior_subset)
    intro t ht
    obtain ⟨w,b,s⟩ := d t (interior_subset ht)
    rwa [s.deriv]
  have y := p (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) l
  simp only [P,weight,Complex.ofReal_zero,mul_zero,sub_zero,one_pow,add_zero,
    div_one,mul_one] at y
  have z : 0 < 1-r := by linarith
  have w : 0 < 1+r := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  field_simp at y ⊢
  exact y

include a ni in
public theorem derivative_upper {z : ℂ} (h : ‖z‖ < 1) :
    ‖deriv f z‖ ≤ ‖deriv f 0‖*(1+‖z‖)/(1-‖z‖)^3 := by
  by_cases k : z = 0
  · simp [k]
  let u := z/(‖z‖:ℂ)
  have hu : ‖u‖ = 1 := by simp [u,div_self (norm_ne_zero_iff.mpr k)]
  have m : u*‖z‖ = z := div_mul_cancel₀ _ (by simp [k])
  simpa only [m] using derivative_radial a ni hu (norm_nonneg z) h

end
end MandelbrotArea.Univalent
