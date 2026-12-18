module

public import MandelbrotArea.CubicHarnack
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds


/-!
# Boundary growth of a positive real part

Invert at a boundary value with real part zero. Borel–Carathéodory
bounds the reciprocal. Approach the boundary point on a radius to
control the central value by the derivative at the boundary.
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.LevelLog
noncomputable section


variable {a b c z w y : ℂ} {r R d t B x M P : ℝ} {f g h : ℂ → ℂ}

open Periods.Renorm.Visits

private lemma positive_near (u : AnalyticOnNhd ℂ h (ball y R)) (p : 0 < R)
    (l : 0 < (h y).re) (m : ∀ v ∈ ball y R, (h v).re ≠ 0)
    (hy : w ∈ ball y R) : 0 < (h w).re := by
  by_contra! b
  obtain ⟨v,bv,e⟩ := (convex_ball y R).isPreconnected.intermediate_value hy (mem_ball_self p)
    (Complex.continuous_re.comp_continuousOn u.continuousOn)
    (show (0:ℝ) ∈ Icc (h w).re (h y).re from ⟨b,l.le⟩)
  exact m v bv e

public lemma inverse (u : AnalyticOnNhd ℂ h (ball y R)) (p : 0 < R)
    (l : 0 < (h y).re) (m : ∀ v ∈ ball y R, (h v).re ≠ 0)
    (e : (h z).re = 0) (hy : w ∈ ball y R) :
    (h y).re * (R-dist y w) ≤ 2*R*‖h w-h z‖ := by
  let g := fun v ↦ (h v-h z)⁻¹
  have ne (v) (hv : v ∈ ball y R) : h v-h z ≠ 0 :=
    sub_ne_zero.mpr (fun r ↦ m v hv (by rw [r,e]))
  have gp (v) (hv : v ∈ ball y R) : 0 ≤ (g v).re := by
    rw [show g v = (h v-h z)⁻¹ from rfl,Complex.inv_re,Complex.sub_re,e,sub_zero]
    exact div_nonneg (positive_near u p l m hv).le (Complex.normSq_nonneg _)
  have t : ‖g y‖ ≤ 1/(h y).re := by
    rw [show g y = (h y-h z)⁻¹ from rfl,norm_inv,← one_div]
    exact one_div_le_one_div_of_le l (by simpa [e] using Complex.re_le_norm (h y-h z))
  have a : AnalyticOnNhd ℂ g (ball y R) := fun v hv ↦
    ((u v hv).sub analyticAt_const).inv (ne v hv)
  have d := from_real p (show 0 < 1/(h y).re by positivity)
    (f := fun v ↦ g y - g v) (fun v hv ↦ analyticAt_const.sub (a v hv))
    (sub_self _) (fun v hv ↦ by
      rw [Complex.sub_re]
      exact (sub_le_self _ (gp _ hv)).trans ((Complex.re_le_norm _).trans t)) hy
  have e₁ : dist y w < R := by rw [dist_comm]; exact mem_ball.mp hy
  have e₂ := (norm_le_norm_sub_add (g w) (g y)).trans
    (add_le_add ((norm_sub_rev _ _).le.trans d) t)
  have e₃ : ‖g w‖ ≤ (2*R)/((h y).re*(R-dist y w)) := by
    apply e₂.trans
    have : 0 < R-dist y w := by linarith
    field_simp
    linarith
  rw [show g w = (h w-h z)⁻¹ from rfl,norm_inv,← one_div,div_le_div_iff₀
    (norm_pos_iff.mpr (ne _ hy)) (mul_pos l (sub_pos.mpr e₁)),one_mul] at e₃
  exact e₃

end
end MandelbrotArea.LevelLog
