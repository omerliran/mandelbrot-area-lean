module

public import MandelbrotArea.RootFloor
public import MandelbrotArea.LowerGrowth
import Mathlib.Analysis.Calculus.Deriv.Comp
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

/-!
# Two distortion estimates on an unscaled disk

Both factors are absolute. In applications the iterate and its
derivative are compared before changing the parameter.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

public theorem physical_growth (a : AnalyticOnNhd ℂ f (ball x R)) (u : InjOn f (ball x R))
    (b : 8*dist z x < R) :
    dist (f z) (f x) ≤ 2 * dist z x * ‖deriv f x‖ ∧
    ‖deriv f z‖ ≤ 2 * ‖deriv f x‖ := by
  by_cases k : z = x
  · subst z
    simpa only [dist_self,mul_zero,zero_mul,le_refl,true_and] using
      (show ‖deriv f x‖ ≤ 2 * ‖deriv f x‖ by linarith [norm_nonneg (deriv f x)])
  let g := fun w : ℂ ↦ x+8*(z-x)*w
  have t := dist_pos.mpr k
  have d : 8*(z-x) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr k)
  have l : MapsTo g disk (ball x R) := by
    intro w h
    rw [mem_ball,dist_eq_norm,show g w = _ from rfl,add_sub_cancel_left,norm_mul,
      norm_mul,Complex.norm_ofNat,← dist_eq_norm]
    exact (mul_lt_of_lt_one_right (by positivity) (mem_ball_zero_iff.mp h)).trans b
  have v : AnalyticOnNhd ℂ (f ∘ g) disk :=
    fun y h ↦ (a _ (l h)).comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  have i : InjOn (f ∘ g) disk :=
    u.comp (fun _ _ _ _ e ↦ mul_left_cancel₀ d (add_left_cancel e)) l
  let w : ℂ := 1/8
  have y : ‖w‖ = 1/8 := by norm_num [w,norm_div]
  have h : ‖w‖ < 1 := by rw [y]; norm_num
  have j (s) (hs : s ∈ disk) :
      ‖deriv (f ∘ g) s‖ = ‖deriv f (g s)‖ * (8 * dist z x) := by
    have m : HasDerivAt g (8*(z-x)) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (8*(z-x))).const_add x
    rw [((a _ (l hs)).differentiableAt.hasDerivAt.comp s m).deriv,
      norm_mul,norm_mul,Complex.norm_ofNat,dist_eq_norm]
  have c : g w = z := by unfold g w; ring
  have r : g 0 = x := by simp [g]
  have q := Univalent.growth v i h
  have s := Univalent.derivative_upper v i h
  rw [comp_apply,comp_apply,c,j _ Charts.center_mem,r,y,← dist_eq_norm] at q
  rw [j _ Charts.center_mem,j _ (mem_ball_zero_iff.mpr h),c,r,y] at s
  rw [le_div_iff₀ (by norm_num)] at q s
  constructor
  · linarith only [q,mul_nonneg t.le (norm_nonneg (deriv f x))]
  apply le_of_mul_le_mul_right _ t
  linarith only [s,mul_nonneg t.le (norm_nonneg (deriv f x))]

end
end MandelbrotArea.Periods.Renorm.Visits
