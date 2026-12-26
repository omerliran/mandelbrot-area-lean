module

public import MandelbrotArea.StripEndGrowth
import Mathlib.Tactic.NormNum

/-!
# Koebe distortion in the inner third of an injective ball
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Univalent

variable {f : ℂ → ℂ} {r : ℝ} {x y z : ℂ}

public theorem ball_distortion (a : 0 < r) (v : AnalyticOnNhd ℂ f (ball x r))
    (k : InjOn f (ball x r)) (m : y ∉ f '' ball x r) (l : dist z x ≤ r/3) :
    dist (f z) y ≤ 4 * dist (f x) y := by
  let A := fun w : ℂ => w * (r:ℂ) + x
  have ne := Complex.ofReal_ne_zero.mpr a.ne'
  have reg : AnalyticOnNhd ℂ A (ball 0 1) :=
    fun _ _ => (analyticAt_id.mul analyticAt_const).add analyticAt_const
  have inj : InjOn A (ball 0 1) :=
    fun _ _ _ _ e => mul_right_cancel₀ ne (add_right_cancel e)
  have sub : MapsTo A (ball 0 1) (ball x r) := by
    intro w h
    unfold A
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg a.le]
    exact mul_lt_of_lt_one_left a (mem_ball_zero_iff.mp h)
  have d : Sheet (f ∘ A) := ⟨v.comp reg sub,k.comp inj sub⟩
  have miss : y ∉ (f ∘ A) '' ball 0 1 := by
    rw [image_comp]
    exact fun h => m (image_mono sub.image_subset h)
  have h : ‖(z-x)/(r:ℂ)‖ ≤ 1/3 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg a.le,div_le_iff₀ a,one_div_mul_eq_div]
    exact (dist_eq_norm _ _).symm.trans_le l
  have small : (1:ℝ)/3 < 1 := by norm_num
  have q := (stretch_mono (norm_nonneg _) h small).trans_eq stretch_third
  have e := (d.outside miss (h.trans_lt small)).trans (mul_le_mul_of_nonneg_right q dist_nonneg)
  simpa only [comp_apply,A,div_mul_cancel₀ _ ne,sub_add_cancel,zero_mul,zero_add] using e

end MandelbrotArea.Periods.Renorm.Coverage.Surface
