module

public import MandelbrotArea.PhaseCrossing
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

/-!
A four-function Schottky inequality. The velocities
of the two reference functions cancel at the meeting point.
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Schottky
noncomputable section

variable {a : ℂ} {r : ℝ} {f g u v : ℂ → ℂ}

@[expose] public def cost (p x y : ℂ) :=
  dist p x * (|Real.log (dist p x / dist y x)| + 12)

private lemma ratio (y : 0 < r) (af : AnalyticOnNhd ℂ f (ball a r))
    (au : AnalyticOnNhd ℂ u (ball a r)) (av : AnalyticOnNhd ℂ v (ball a r))
    (fu : ∀ t ∈ ball a r, f t ≠ u t) (fv : ∀ t ∈ ball a r, f t ≠ v t)
    (vu : ∀ t ∈ ball a r, v t ≠ u t) :
    r * ‖deriv (fun z ↦ (f z - u z)/(v z - u z)) a‖ * ‖v a - u a‖ ≤
      1056 * cost (f a) (u a) (v a) := by
  have d (t) (ht : t ∈ ball a r) := sub_ne_zero.mpr (vu t ht)
  have b := schottky ((af.fun_sub au).div (av.fun_sub au) d) y
    (fun t ht ↦ div_ne_zero (sub_ne_zero.mpr (fu t ht)) (d t ht))
    (fun t ht h ↦ fv t ht (sub_left_inj.mp ((div_eq_one_iff_eq (d t ht)).mp h)))
  have e := mul_le_mul_of_nonneg_right b (norm_nonneg (v a - u a))
  refine e.trans_eq ?_
  unfold cost
  rw [dist_eq_norm,dist_eq_norm,norm_div]
  field_simp [d a (mem_ball_self y)]

private lemma diff (y : 0 < r) (af : AnalyticOnNhd ℂ f (ball a r))
    (ag : AnalyticOnNhd ℂ g (ball a r))
    (au : AnalyticOnNhd ℂ u (ball a r)) (av : AnalyticOnNhd ℂ v (ball a r))
    (vu : ∀ t ∈ ball a r, v t ≠ u t) (m : f a = g a) :
    deriv f a - deriv g a =
      (deriv (fun z ↦ (f z - u z)/(v z - u z)) a -
       deriv (fun z ↦ (g z - u z)/(v z - u z)) a) * (v a-u a) := by
  have z := mem_ball_self (x := a) y
  have du := (au a z).differentiableAt.hasDerivAt
  have dw := ((av a z).differentiableAt.hasDerivAt.fun_sub du)
  have d := sub_ne_zero.mpr (vu a z)
  rw [(((af a z).differentiableAt.hasDerivAt.fun_sub du).fun_div dw d).deriv,
    (((ag a z).differentiableAt.hasDerivAt.fun_sub du).fun_div dw d).deriv,m]
  field_simp
  ring

public theorem pair (y : 0 < r) (af : AnalyticOnNhd ℂ f (ball a r))
    (ag : AnalyticOnNhd ℂ g (ball a r))
    (au : AnalyticOnNhd ℂ u (ball a r)) (av : AnalyticOnNhd ℂ v (ball a r))
    (fu : ∀ t ∈ ball a r, f t ≠ u t) (fv : ∀ t ∈ ball a r, f t ≠ v t)
    (gu : ∀ t ∈ ball a r, g t ≠ u t) (gv : ∀ t ∈ ball a r, g t ≠ v t)
    (vu : ∀ t ∈ ball a r, v t ≠ u t) (m : f a = g a) :
    r*‖deriv f a - deriv g a‖ ≤ 2112 * cost (f a) (u a) (v a) := by
  rw [diff y af ag au av vu m,norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (norm_sub_le _ _) (norm_nonneg _)) y.le).trans ?_
  have l := ratio y af au av fu fv vu
  have b := ratio y ag au av gu gv vu
  rw [← m] at b
  linarith

end
end MandelbrotArea.Schottky
