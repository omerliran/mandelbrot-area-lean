module

public import MandelbrotArea.ShoreAxisBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Endpoint coordinates turn a deck map fixing both ends into a dilation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {L₀ R₀ z : ℂ} {P g : ℂ → ℂ}

private lemma target_ratio (d : Ends L₀ R₀) (i : z ≠ R₀) :
    target L₀ R₀ z = 2 * Complex.I * R₀ / (L₀ - R₀) * ((z - L₀) / (z - R₀)) := by
  unfold target flatten
  field_simp [sub_ne_zero.mpr d.distinct, sub_ne_zero.mpr d.distinct.symm,
    sub_ne_zero.mpr i, sub_ne_zero.mpr i.symm]
  ring

/-- The two differences from fixed points have the same variable
denominator, which cancels in their quotient. -/
public theorem ClosedDeck.dilation (d : Ends L₀ R₀) (w : ClosedDeck P g)
    (i : g L₀ = L₀) (j : g R₀ = R₀) :
    ∃ k : ℂ, ∀ z ∈ closedBall (0:ℂ) 1, z ≠ R₀ →
      target L₀ R₀ (g z) = k * target L₀ R₀ z := by
  obtain ⟨a, ha, v, _, form⟩ := w.form
  have den {x : ℂ} (h : x ∈ closedBall (0:ℂ) 1) : 1 - conj a * x ≠ 0 := by
    have bound : ‖conj a * x‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg a) (mem_closedBall_zero_iff.mp h)).trans_lt
        (mem_ball_zero_iff.mp ha)
    apply sub_ne_zero.mpr
    intro e
    rw [← e, norm_one] at bound
    exact lt_irrefl _ bound
  have eq {x : ℂ} (h : x ∈ closedBall (0:ℂ) 1) :
      g x * (1 - conj a * x) = v * (a - x) := by
    rw [form x h, mobius_def, ← mul_div_assoc, div_mul_cancel₀ _ (den h)]
  refine ⟨(L₀ * conj a - v) / (R₀ * conj a - v), ?_⟩
  intro z h nz
  have diff {x : ℂ} (u : ‖x‖ = 1) (e : g x = x) :
      (g z - x) * (1 - conj a * z) = (x * conj a - v) * (z - x) := by
    have b := eq (mem_closedBall_zero_iff.mpr u.le)
    rw [e] at b
    linear_combination eq h - b
  have ne : g z ≠ R₀ := fun e =>
    nz (w.closed.injOn h (mem_closedBall_zero_iff.mpr d.right.le) (e.trans j.symm))
  have ratio : (g z - L₀) / (g z - R₀) =
      (L₀ * conj a - v) / (R₀ * conj a - v) * ((z - L₀) / (z - R₀)) := by
    rw [← mul_div_mul_right (g z - L₀) (g z - R₀) (den h),
      diff d.left i, diff d.right j, div_mul_div_comm]
  rw [target_ratio d ne, target_ratio d nz, ratio]
  exact mul_left_comm _ _ _

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
