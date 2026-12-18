module

public import MandelbrotArea.Expansion
public import MandelbrotArea.OrbitCover
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Locating a center by comparison on a circle

This proof needs only the maximum modulus principle. If F were
zero-free, the norm of exp(-G/F) would reach one at a zero of G,
while staying strictly below one on the boundary. The criterion
also works when G is nonlinear or has a multiple zero.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Return
noncomputable section

public theorem local_zero_of_positive {F G : ℂ → ℂ} {c p : ℂ} {r : ℝ}
    (d : 0 < r) (a : ∀ z ∈ closedBall c r, DifferentiableAt ℂ F z)
    (b : ∀ z ∈ closedBall c r, DifferentiableAt ℂ G z)
    (hp : p ∈ closedBall c r) (g : G p = 0)
    (h : ∀ z ∈ sphere c r, 0 < (G z / F z).re) :
    ∃ z ∈ closedBall c r, F z = 0 := by
  by_contra! u
  let T := fun z ↦ Complex.exp (-(G z / F z))
  have w : DiffContOnCl ℂ T (closedBall c r) := by
    apply DifferentiableOn.diffContOnCl
    rw [isClosed_closedBall.closure_eq]
    intro z hz
    have k : DifferentiableAt ℂ T z :=
      Complex.differentiableAt_exp.comp z ((b z hz).div (a z hz) (u z hz)).neg
    exact k.differentiableWithinAt
  obtain ⟨z,hz,m⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_closedBall ⟨p,hp⟩ w
  rw [frontier_closedBall c d.ne'] at hz
  have l : ‖T p‖ ≤ ‖T z‖ := m (subset_closure hp)
  have t : ‖T p‖ = 1 := by simp [T,g]
  rw [t] at l
  exact l.not_gt (show ‖T z‖ < 1 by
    rw [show T z = _ from rfl,Complex.norm_exp,Real.exp_lt_one_iff,Complex.neg_re]
    exact neg_neg_of_pos (h z hz))

public theorem zero_of_positive {F G : ℂ → ℂ} {c p : ℂ} {r : ℝ}
    (d : 0 < r) (a : Differentiable ℂ F) (b : Differentiable ℂ G)
    (hp : p ∈ closedBall c r) (g : G p = 0)
    (h : ∀ z ∈ sphere c r, 0 < (G z / F z).re) :
    ∃ z ∈ closedBall c r, F z = 0 :=
  local_zero_of_positive d (fun z _ ↦ a z) (fun z _ ↦ b z) hp g h

public lemma quotient {x y : ℂ} (h : ‖x-y‖ < ‖y‖) : 0 < (y/x).re := by
  have n : x ≠ 0 := by rintro rfl; simp at h
  have s := pow_lt_pow_left₀ h (norm_nonneg _) (show 2 ≠ 0 by decide)
  have u := (sq_pos_of_pos (norm_pos_iff.mpr n))
  rw [Complex.sq_norm] at u
  rw [Complex.div_re,← add_div]
  apply div_pos _ u
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at s u
  linarith

public theorem zero_of_comparison {F G : ℂ → ℂ} {c p : ℂ} {r : ℝ}
    (d : 0 < r) (a : Differentiable ℂ F) (b : Differentiable ℂ G)
    (hp : p ∈ closedBall c r) (g : G p = 0)
    (h : ∀ z ∈ sphere c r, ‖F z - G z‖ < ‖G z‖) :
    ∃ z ∈ closedBall c r, F z = 0 :=
  zero_of_positive d a b hp g fun z hz ↦ quotient (h z hz)

end
end MandelbrotArea.Periods.Return
