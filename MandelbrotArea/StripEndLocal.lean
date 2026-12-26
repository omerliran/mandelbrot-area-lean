module

public import MandelbrotArea.StripEndBasic
import Mathlib.Tactic.Linarith

/-!
# Injective balls in the lower half of a periodic strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {K : Set ℂ} {f : ℂ → ℂ} {p r : ℝ} {z : ℂ}

public theorem StripEnd.ball_low (a : r ≤ z.im) (b : z.im+r ≤ 1/2) :
    ball z r ⊆ band (1/2) := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  have h := (Complex.abs_im_le_norm (x-z)).trans_lt hx
  rw [Complex.sub_im, abs_lt] at h
  exact ⟨by linarith only [h.1, a], by linarith only [h.2, b]⟩

/-- A nonzero translation in a fiber has length at least one period,
whereas two points of the open ball are strictly closer. -/
public theorem StripEnd.small_inj (d : StripEnd f K p) (u : 2*r ≤ p)
    (a : r ≤ z.im) (b : z.im+r ≤ 1/2) : InjOn f (ball z r) := by
  intro x hx y hy e
  obtain ⟨n, h⟩ := (d.fibers (ball_low a b hx) (ball_low a b hy)).mp e
  by_cases hn : n = 0
  · simpa [hn] using h
  have near : dist x y < p := by
    calc
      dist x y ≤ dist x z + dist y z := dist_triangle_right x y z
      _ < r + r := add_lt_add (mem_ball.mp hx) (mem_ball.mp hy)
      _ ≤ p := by rwa [← two_mul]
  rw [dist_eq_norm, h, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg d.pos.le] at near
  have hn' : 1 ≤ ‖(n : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hn
  exact (near.not_ge (le_mul_of_one_le_left d.pos.le hn')).elim

end MandelbrotArea.Periods.Renorm.Coverage.Surface
