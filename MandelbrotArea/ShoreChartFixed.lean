module

public import MandelbrotArea.ShoreChartBasic
import Mathlib.Tactic.LinearCombination

/-!
# Three boundary fixed points determine a deck transformation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {x y z : ℂ} {P g : ℂ → ℂ}

public theorem ClosedDeck.form (w : ClosedDeck P g) :
    ∃ a ∈ disk, ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ z ∈ closedBall (0:ℂ) 1, g z = v * mobius a z := by
  obtain ⟨a, i, v, e, d⟩ := fractional w.map
  have m : EqOn g (fun z => v * mobius a z) disk := fun z j => d z j
  have h : AnalyticOnNhd ℂ (fun z => v * mobius a z) (closedBall 0 1) :=
    fun z j => analyticAt_const.mul ((mob_closed i).1 z j)
  have t := m.of_subset_closure w.regular.continuousOn h.continuousOn
    ball_subset_closedBall (by rw [disk, closure_ball _ one_ne_zero])
  exact ⟨a, i, v, e, fun _ j => t j⟩

/-- Subtracting two fixed point equations cancels the constant term.
Two different pairs then force the quadratic coefficient to vanish. -/
public theorem ClosedDeck.three (w : ClosedDeck P g)
    (i : ‖x‖ = 1) (j : ‖y‖ = 1) (k : ‖z‖ = 1)
    (r : x ≠ y) (s : x ≠ z) (t : y ≠ z)
    (d : g x = x) (e : g y = y) (f : g z = z) :
    EqOn g id (closedBall 0 1) := by
  obtain ⟨a, _, v, _, m⟩ := w.form
  have fixed (p : ℂ) (u : ‖p‖ = 1) (h : g p = p) :
      v * (a - p) = p * (1 - conj a * p) := by
    rw [m p (mem_closedBall_zero_iff.mpr u.le), mobius_def, ← mul_div_assoc] at h
    apply (div_eq_iff _).mp h
    intro l
    rw [l, div_zero] at h
    rw [← h, norm_zero] at u
    exact zero_ne_one u
  have pair (p : ℂ) (ne : x ≠ p) (u : ‖p‖ = 1) (h : g p = p) :
      conj a * (x + p) = v + 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination fixed x i d - fixed p u h
  have a₀ : conj a = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr t)
    linear_combination pair y r j e - pair z s k f
  have v₀ := pair y r j e
  rw [a₀, zero_mul] at v₀
  have rot : v = -1 := eq_neg_of_add_eq_zero_left v₀.symm
  have center : a = 0 := by simpa using a₀
  intro p j
  rw [m p j, rot, mobius_def, center]
  simp

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
