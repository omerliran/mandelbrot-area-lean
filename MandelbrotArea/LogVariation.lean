module

public import MandelbrotArea.SpacingMotion
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
Bounds for a single-valued logarithm whose exponential omits
one value. The useful feature is the dependence on the real part
alone, including at the initial point.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a c x t : ℂ} {r d : ℝ} {n i m : ℕ} {g : ℂ → ℂ}
variable {f H Y : ℂ → ℂ} {j : ℕ}

open Complex (exp)

@[expose] public def safe (r : ℝ) : ℝ := r/100000000

public lemma safe_pos (y : 0 < r) : 0 < safe r := by unfold safe; positivity

public lemma safe_sub (y : 0 < r) : ball a (safe r) ⊆ ball a r :=
  ball_subset_ball (by unfold safe; linarith)

public lemma gradient (u : AnalyticOnNhd ℂ f (ball t r)) (y : 0 < r)
    (w : ∀ z ∈ ball t r, exp (f z) ≠ 1) :
    r * ‖deriv f t‖ ≤ 1056 * (|(f t).re| + 12) := by
  have h := schottky (f := fun z ↦ exp (f z)) (fun z hz ↦ (u z hz).cexp) y
    (fun _ _ ↦ Complex.exp_ne_zero _) w
  change r * ‖deriv (exp ∘ f) t‖ ≤ _ at h
  rw [((Complex.hasDerivAt_exp _).comp t
    (u t (mem_ball_self y)).differentiableAt.hasDerivAt).deriv, norm_mul,Complex.norm_exp,
    Real.log_exp] at h
  apply le_of_mul_le_mul_left _ (Real.exp_pos (f t).re)
  linarith

public lemma log_step (u : AnalyticOnNhd ℂ f (ball a r)) (y : 0 < r)
    (w : ∀ z ∈ ball a r, exp (f z) ≠ 1)
    (ht : t ∈ ball a (safe r)) :
    r * ‖f t - f a‖ ≤ 4096 * dist t a * (|(f a).re|+12) := by
  let s := closedBall a (dist t a)
  have p := dist_nonneg (x := t) (y := a)
  have d : dist t a < r/100000000 := mem_ball.mp ht
  have v : s ⊆ ball a r := closedBall_subset_ball (by linarith)
  have b : a ∈ s := mem_closedBall_self p
  have e : t ∈ s := mem_closedBall.mpr le_rfl
  obtain ⟨z,hz,l⟩ := (isCompact_closedBall a (dist t a)).exists_isMaxOn ⟨a,b⟩
    ((u.continuousOn.mono v).sub (continuousOn_const (c := f a))).norm
  let M := ‖f z - f a‖
  let A := |(f a).re|+12
  have j (x) (hx : x ∈ s) : ‖deriv f x‖ ≤ 2112 * (M + A) / r := by
    have o := mem_closedBall.mp hx
    have i : ball x (r/2) ⊆ ball a r := ball_subset_ball' (by linarith)
    have k := gradient (u.mono i) (half_pos y) (fun x hx ↦ w _ (i hx))
    have h : ‖f x - f a‖ ≤ M := l hx
    have q := Complex.abs_re_le_norm (f x - f a)
    rw [Complex.sub_re] at q
    rw [le_div_iff₀ y]
    unfold A
    linarith [abs_sub_abs_le_abs_sub (f x).re (f a).re]
  have o := (convex_closedBall a (dist t a)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx ↦ (u _ (v hx)).differentiableAt) j b hz
  rw [← dist_eq_norm z a,div_mul_eq_mul_div,le_div_iff₀ y] at o
  have k := mul_le_mul_of_nonneg_left (mem_closedBall.mp hz)
    (by unfold M A; positivity : 0 ≤ 2112*(M+A))
  have i : ‖f t - f a‖ ≤ M := l e
  have q : 0 ≤ M := norm_nonneg _
  have h : 0 ≤ A := by unfold A; positivity
  change r * _ ≤ 4096 * _ * A
  change M * r ≤ _ at o
  linarith [mul_le_mul_of_nonneg_left i y.le,mul_le_mul_of_nonneg_left d.le q,mul_nonneg p h]

public lemma slow (u : AnalyticOnNhd ℂ f (ball a r)) (y : 0 < r)
    (w : ∀ z ∈ ball a r, exp (f z) ≠ 1) (ht : t ∈ ball a (safe r)) :
    10000 * ‖f t - f a‖ ≤ |(f a).re| + 12 := by
  have d : dist t a < r/100000000 := mem_ball.mp ht
  apply le_of_mul_le_mul_left _ y
  linarith [log_step u y w ht,
    mul_le_mul_of_nonneg_right d.le (by positivity : 0 ≤ |(f a).re|+12),
    mul_pos y (by positivity : 0 < |(f a).re|+12)]

public lemma log_control (u : AnalyticOnNhd ℂ f (ball a r)) (y : 0 < r)
    (w : ∀ z ∈ ball a r, ‖exp (f z)‖ ≤ 6) (ht : t ∈ ball a (safe r)) :
    r * ‖f t - f a‖ ≤ 4096 * dist t a * (|(f a).re|+20) := by
  let G := fun z ↦ f z - (Real.log 7 : ℂ)
  have l : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have b : Real.log 7 ≤ 7-1 := Real.log_le_sub_one_of_pos (by norm_num)
  have k := log_step (f := G) (u.fun_sub analyticOnNhd_const) y (by
    intro z hz h
    rw [show G z = _ from rfl,Complex.exp_sub,← Complex.ofReal_exp,
      Real.exp_log (by norm_num),Complex.ofReal_ofNat] at h
    have m := w z hz
    rw [(div_eq_one_iff_eq (by norm_num : (7:ℂ) ≠ 0)).mp h] at m
    norm_num at m) ht
  unfold G at k
  rw [sub_sub_sub_cancel_right,Complex.sub_re,Complex.ofReal_re] at k
  refine k.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [abs_sub (f a).re (Real.log 7),abs_of_nonneg l]

end
end MandelbrotArea.Rigidity
