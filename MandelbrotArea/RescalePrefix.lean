module

public import MandelbrotArea.RescaleIsolated
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Time available before the last transition
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Window
variable (h : Window c n w v L R ε)
include h

public lemma absent (e : (quad c)^[q] x = 0) (l : q < n) :
    ‖v‖*R ≤ dist x w := by
  by_contra! p
  have d : (x-w)/v ∈ ball 0 R := by
    rw [mem_ball_zero_iff,norm_div,← dist_eq_norm,div_lt_iff₀' (norm_pos_iff.mpr h.scale)]
    exact p
  have z := h.repr q l _ d
  rw [mul_div_cancel₀ _ h.scale,add_sub_cancel,e] at z
  exact mul_ne_zero (h.free q l) (Complex.exp_ne_zero _) z.symm

public lemma before (t : Jump c w n B i j) (e : 2*ε ≤ slope L i)
    (k : 8*π < R*slope L i)
    (o : ∀ x ∈ zeros c n, dist w c ≤ K*dist x c)
    (b : 2*K+1 ≤ B^2) : gap i j < i := by
  obtain ⟨x,a,p⟩ := t.scale.zero
  have H := t.scale.short
  have d := h.absent a H
  have z := o _ ⟨gap i j,H.le,a⟩
  have P : 0 < B := by linarith only [t.scale.large]
  have Y : ∀ y ∈ ball 0 R, w+v*y ∈ ball c (B*sqsize c w i) := by
    intro y t'
    have f : dist (w+v*y) w < ‖v‖*R := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_mul]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp t') (norm_pos_iff.mpr h.scale)
    apply mem_ball.mpr
    linarith only [dist_triangle (w+v*y) w c,dist_triangle_right x w c,d,z,f,
      mul_le_mul_of_nonneg_right b (dist_nonneg (x:=x) (y:=c)),mul_lt_mul_of_pos_left p P]
  have l := t.lt.trans t.stop
  obtain ⟨y,m,u⟩ := h.lift (t:=2*(π:ℂ)*Complex.I) l e (by
    rw [norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_two,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]; linarith)
  have y0 : y ≠ 0 := by
    rintro rfl
    rw [h.start i l] at u
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
      Real.pi_pos.ne')) Complex.I_ne_zero) u.symm
  by_contra! A
  have U : (quad c)^[i] (w+v*y) = (quad c)^[i] w := by
    rw [h.repr i l y m,u,Complex.exp_two_pi_mul_I,mul_one]
  have V := Y 0 (mem_ball_self h.radius)
  rw [mul_zero,add_zero] at V
  have Q := t.scale.univalent (Y _ m) V (by
    rw [← Nat.sub_add_cancel A,iterate_add_apply,iterate_add_apply,U])
  exact mul_ne_zero h.scale y0 (add_eq_left.mp Q)

end Window

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
