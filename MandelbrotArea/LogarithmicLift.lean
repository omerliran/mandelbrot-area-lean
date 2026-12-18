module

public import MandelbrotArea.CoshLattice
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

/-!
An explicit logarithmic derivative estimate for a function
omitting 0 and 1. First lift the function under the exponential
and lift once more under cosh after scaling.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Schottky
noncomputable section

open Complex

variable {f g : ℂ → ℂ} {c : ℂ} {r : ℝ}

lemma lift_cosh (h : AnalyticOnNhd ℂ g (ball c r))
    (u : ∀ z ∈ ball c r, ∀ n : ℤ, g z ≠ n) :
    ∃ H, AnalyticOnNhd ℂ H (ball c r) ∧ ∀ z ∈ ball c r, g z = cosh (H z) := by
  have a : AnalyticOnNhd ℂ (fun z ↦ g z ^ 2 - 1) (ball c r) :=
    (h.fun_pow _).fun_sub analyticOnNhd_const
  have b (z) (hz : z ∈ ball c r) : g z ^ 2 - 1 ≠ 0 := by
    intro d
    rcases eq_or_eq_neg_of_sq_eq_sq (g z) 1 (by rw [one_pow,sub_eq_zero.mp d]) with e|e
    · exact u z hz 1 (by simpa using e)
    · exact u z hz (-1) (by simpa using e)
  obtain ⟨w,t,_,m⟩ := a.exists_root b (by decide : (2:ℕ) ≠ 0)
  have p (z) (hz : z ∈ ball c r) : (g z + w z)*(g z - w z) = 1 := by
    rw [← sq_sub_sq,← m z hz]
    ring
  obtain ⟨H,k,_,v⟩ := (h.fun_add t).exists_log (fun z hz ↦
    left_ne_zero_of_mul_eq_one (p z hz))
  refine ⟨H,k,fun z hz ↦ ?_⟩
  unfold Complex.cosh
  rw [Complex.exp_neg,← v z hz,inv_eq_of_mul_eq_one_right (p z hz)]
  ring

lemma sinh_norm (z : ℂ) : ‖sinh z‖ ≤ ‖cosh z‖ + 1 := by
  have h : ‖sinh z‖ ^ 2 ≤ ‖cosh z‖ ^ 2 + 1 := by
    rw [← norm_pow,Complex.sinh_sq,← norm_pow,← norm_one (α := ℂ)]
    exact norm_sub_le _ _
  nlinarith [norm_nonneg (cosh z)]

public lemma omits_integers (h : AnalyticOnNhd ℂ g (ball c r)) (y : 0 < r)
    (u : ∀ z ∈ ball c r, ∀ n : ℤ, g z ≠ n) :
    r*‖deriv g c‖ ≤ 1056*(‖g c‖+1) := by
  obtain ⟨H,k,v⟩ := lift_cosh h u
  have m := mem_ball_self (x := c) y
  have b := derivative_bound k y (by intro z hz; rw [← v z hz]; exact u z hz)
  have d := ((hasDerivAt_cosh _).comp c (k c m).differentiableAt.hasDerivAt)
    |>.congr_of_eventuallyEq (f₁ := g) (by
      filter_upwards [ball_mem_nhds c y] with z hz using v z hz)
  rw [d.deriv,norm_mul,v c m,mul_left_comm,mul_comm 1056]
  exact mul_le_mul (sinh_norm _) b (by positivity) (by positivity)

def period : ℂ := 2 * (π:ℂ) * I

lemma period_ne : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

lemma period_norm : ‖period‖ = 2*π := by
  unfold period
  simp

lemma norm_log (z : ℂ) : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + π := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [log_re,log_im]
  exact add_le_add le_rfl (abs_arg_le_pi z)

lemma avoids (a : AnalyticOnNhd ℂ g (ball c r)) (y : 0 < r)
    (u : ∀ z ∈ ball c r, Complex.exp (g z) ≠ 1) :
    r*‖deriv g c‖ ≤ 1056*(‖g c‖+2*π) := by
  let G := fun z ↦ g z / period
  have k : AnalyticOnNhd ℂ G (ball c r) := fun z hz ↦
    (a z hz).div analyticAt_const period_ne
  have m (z) (hz : z ∈ ball c r) (n : ℤ) : G z ≠ n := by
    intro e
    have d := (div_eq_iff period_ne).mp e
    exact u z hz (d.symm ▸ exp_int_mul_two_pi_mul_I n)
  have b := omits_integers k y m
  have t := ((a c (mem_ball_self y)).differentiableAt.hasDerivAt.div_const period).deriv
  unfold G at b
  rw [t,norm_div,norm_div,period_norm] at b
  field_simp at b
  linarith

public theorem schottky (a : AnalyticOnNhd ℂ f (ball c r)) (y : 0 < r)
    (s : ∀ z ∈ ball c r, f z ≠ 0) (u : ∀ z ∈ ball c r, f z ≠ 1) :
    r*‖deriv f c‖ ≤ 1056*‖f c‖*(|Real.log ‖f c‖|+12) := by
  obtain ⟨g,k,w,v⟩ := a.exists_log s
  have b := avoids k y (by intro z hz; rw [← v z hz]; exact u z hz)
  rw [w] at b
  have d := ((hasDerivAt_exp _).comp c (k c (mem_ball_self y)).differentiableAt.hasDerivAt)
    |>.congr_of_eventuallyEq (f₁ := f) (by
      filter_upwards [ball_mem_nhds c y] with z hz using v z hz)
  rw [d.deriv,← v c (mem_ball_self y),norm_mul,mul_left_comm]
  linarith [mul_le_mul_of_nonneg_left
    (show r*‖deriv g c‖ ≤ 1056*(|Real.log ‖f c‖|+12) from by
      linarith [norm_log (f c),Real.pi_lt_four]) (norm_nonneg (f c))]

end
end MandelbrotArea.Schottky
