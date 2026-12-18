module

public import MandelbrotArea.TailChart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Control in the squared coordinate

The two conformal maps into the critical value and return domains
have the same argument, yielding a second power estimate for
an arbitrary compact filled set containing the critical point.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Charts

variable {c : ℂ} {n : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ} (h : Charts c n U V φ ψ)
include h

public theorem quadratic_lower {z : ℂ} (l : z ∈ disk) :
    ‖dyn c n‖*‖φ z‖^2*(1-‖z‖^2)^2 ≤ 4*‖(quad c)^[n+1] (φ z)-critical n c‖ := by
  have p : ‖z‖ < 1 := mem_ball_zero_iff.mp l
  have k : ‖z^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) p (by decide)
  have v := Univalent.growth h.tail_analytic h.tail_inj k
  rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr k)),h.tail_value l,h.tail_zero,
    quad,add_sub_cancel_right,norm_pow,norm_pow] at v
  have b := Univalent.lower h.target.analytic h.target.bij.injOn k
  rw [← h.equation z l,h.value,← h.tail_deriv,norm_mul,norm_pow] at b
  linarith [mul_le_mul_of_nonneg_left v (norm_nonneg (dyn c n))]

public theorem squared {z : ℂ} (l : z ∈ disk) (a : ‖critical n c‖ ≤ ‖φ z‖)
    (b : ‖(quad c)^[n+1] (φ z)‖ ≤ ‖φ z‖) :
    ‖dyn c (n+1)‖ * (1-‖z‖^2)^2 ≤ 16 := by
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  rcases (norm_nonneg (φ z)).eq_or_lt with e|p
  · have j := (norm_nonneg _).antisymm (a.trans e.ge)
    rw [← j]
    norm_num
  have v : ‖(quad c)^[n+1] (φ z)-critical n c‖ ≤ 2*‖φ z‖ :=
    (norm_sub_le _ _).trans (by linarith)
  have d : 2*‖φ z‖*‖dyn c n‖*(1-‖z‖^2)^2 ≤ 16 := by
    apply (mul_le_mul_iff_right₀ p).mp
    linarith [h.quadratic_lower l]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num))
      (norm_nonneg _)) (by positivity)) d

public theorem maximum (p : 0 ∈ filled ((quad c)^[n+1]) U)
    (k : IsCompact (filled ((quad c)^[n+1]) U)) :
    ∃ z ∈ disk, φ z ∈ filled ((quad c)^[n+1]) U ∧
      IsMaxOn (fun x ↦ ‖x‖) (filled ((quad c)^[n+1]) U) (φ z) ∧
      ‖dyn c (n+1)‖ * (1-‖z‖^2)^2 ≤ 16 := by
  obtain ⟨z,l,hz,m,a,b⟩ := h.farthest p k
  exact ⟨z,l,hz,m,h.squared l a b⟩

end Charts

end
end MandelbrotArea.Periods.Renorm
