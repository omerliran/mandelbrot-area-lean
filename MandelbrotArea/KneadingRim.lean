module

public import MandelbrotArea.KneadingInterval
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A parameter barrier from the first two returns

The circle of normalized radius three has a larger second return
than first return. An entire interval satisfying the reverse strict
inequality cannot cross the circle.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Kneading
noncomputable section


open RealBounds
variable {a c x y z : ℝ} {q i j n k m : ℕ}

variable {W : Window} {s : ℂ}

public theorem rim (g : W.Good) (h : ‖s‖ = 3) :
    ‖(quad (W.param s))^[W.q] 0‖ <
    ‖(quad (W.param s))^[W.q+W.q] 0‖ := by
  have e := g.value (show ‖s‖ ≤ 4 by linarith) (show ‖(0:ℂ)‖ ≤ 4 by simp)
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero] at e
  have a := norm_sub_norm_le (W.F s 0) s
  have b := norm_sub_norm_le s (W.F s 0)
  rw [norm_sub_rev] at b
  have y : ‖W.F s 0‖ ≤ 4 := by linarith
  have t := g.value (show ‖s‖ ≤ 4 by linarith) y
  have u := norm_sub_norm_le (s+(W.F s 0)^2) (W.F s (W.F s 0))
  rw [norm_sub_rev] at u
  have v := norm_sub_le (s+(W.F s 0)^2) s
  rw [add_sub_cancel_left,norm_pow] at v
  have f := W.orbit_eq s 0
  rw [mul_zero] at f
  rw [iterate_add_apply,f,W.orbit_eq,norm_mul,norm_mul]
  apply mul_lt_mul_of_pos_left _ W.pos_r
  nlinarith [sq_nonneg (‖W.F s 0‖ - 3)]

public lemma outside (g : W.Good) (h : dist (x:ℂ) W.a = 3*‖W.t‖) :
    |Q x W.q| < |Q x (W.q+W.q)| := by
  let s := ((x:ℂ)-W.a)/W.t
  have t : ‖s‖ = 3 := by
    rw [dist_eq_norm] at h
    exact (norm_div _ _).trans ((div_eq_iff W.pos_t.ne').mpr h)
  have e : W.param s = x := by
    rw [Window.param,mul_div_cancel₀ _ W.tp,add_sub_cancel]
  have a := rim g t
  rw [e,← coe_Q,← coe_Q,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs] at a
  exact a

public theorem interval (g : W.Good) (b : (x:ℂ) ∈ W.box)
    (f : ∀ z ∈ uIcc x y, |Q z (W.q+W.q)| < |Q z W.q|) : (y:ℂ) ∈ W.box := by
  have d : dist (y:ℂ) W.a ≤ 3*‖W.t‖ := by
    by_contra! u
    have t : Continuous (fun z : ℝ ↦ dist (z:ℂ) W.a) :=
      Complex.continuous_ofReal.dist continuous_const
    obtain ⟨v,k,h⟩ := intermediate_value_uIcc t.continuousOn
      (show 3*‖W.t‖ ∈ uIcc (dist (x:ℂ) W.a) (dist (y:ℂ) W.a)
        from mem_uIcc.mpr (Or.inl ⟨W.mem_scale b,u.le⟩))
    exact (f v k).not_ge (outside g h).le
  rw [dist_eq_norm] at d
  exact ⟨((y:ℂ)-W.a)/W.t,mem_closedBall_zero_iff.mpr (by
    rw [norm_div,div_le_iff₀ W.pos_t]; exact d),
    by rw [Window.param,mul_div_cancel₀ _ W.tp,add_sub_cancel]⟩

public theorem rows (g : W.Good) (b : (x:ℂ) ∈ W.box) (r : Row x W.q) (t : Row y W.q)
    (h : Agree x y (W.q+W.q)) : (y:ℂ) ∈ W.box :=
  interval g b fun _ p ↦ h.closer p le_rfl (by omega) r.track.closer t.track.closer

end
end MandelbrotArea.Periods.Renorm.Kneading
