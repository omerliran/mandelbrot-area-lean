module

public import MandelbrotArea.DiskSystemBasic
import MandelbrotArea.DiskSystemLayer
import MandelbrotArea.RootBounds
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform radial size of the finite pullbacks
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {b : Sizes} {s r d : ℝ}

/-- Koebe puts the disk of radius twice the threshold inside a small
source chart. The square in the return formula and Schwarz on the target
give forward invariance when the critical value is small. -/
private lemma Weak.trapped (h : Weak b m n x ψ φ) (w : Slice b s) (p : 0 < r) (q : r ≤ 1)
    (room : 2*d < r*b.σ/4) (step : 2*b.L*r^2 ≤ d) (small : ‖φ 0‖ ≤ d) (j : ℕ) :
    closedBall (0:ℂ) (2*d) ⊆ layer m x ψ φ s j := by
  have sub : ball (0:ℂ) r ⊆ disk := ball_subset_ball q
  have k := koebe_quarter' (h.base.source.analytic.mono sub) (h.base.source.bij.injOn.mono sub)
  rw [h.base.zero] at k
  have inside : closedBall (0:ℂ) (2*d) ⊆ ψ '' ball 0 r := by
    refine Subset.trans (closedBall_subset_ball ?_) k
    exact room.trans_le (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.src p.le) (by norm_num))
  have source := inside.trans (image_mono sub)
  induction j with
  | zero =>
    rw [layer]
    exact (source.trans h.collar).trans (image_mono
      (closedBall_subset_closedBall (pow_le_pow_left₀ b.inner.le w.inner.le 2)))
  | succ j ih =>
    rw [layer]
    intro z hz
    refine ⟨source hz,ih ?_⟩
    obtain ⟨u,hu,rfl⟩ := inside hz
    rw [mem_closedBall,h.base.equation _ (sub hu)]
    refine (dist_triangle _ (φ 0) _).trans ?_
    rw [dist_zero_right]
    have t := schwarz_local h.base.target.analytic zero_lt_one
      (fun z hz => h.bounded _ (h.base.target.bij.mapsTo hz)) (disk_square (sub hu))
    rw [div_one,dist_zero_right,norm_pow] at t
    have l := (t.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hu).le 2)
      (mul_nonneg (by norm_num) b.pos.le))).trans step
    exact (add_le_add l small).trans_eq (two_mul d).symm

/-- Before the last weak mark each layer contains a point a uniform
distance from zero. Use the critical value itself if it is large. -/
public theorem layer_thick (b : Sizes) : ∃ d : ℝ, 0 < d ∧
    ∀ {m n j : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {s : ℝ}, Weak b m n x ψ φ → Slice b s →
      j < n → ∃ z ∈ layer m x ψ φ s j, d ≤ ‖z‖ := by
  let r := min 1 (b.σ/(32*b.L))
  have p : 0 < r := lt_min zero_lt_one (div_pos b.lower (mul_pos (by norm_num) b.pos))
  have q : r ≤ 1 := min_le_left _ _
  let d := r*b.σ/16
  have a := mul_pos p b.lower
  have u : 0 < d := div_pos a (by norm_num)
  have room : 2*d < r*b.σ/4 := by unfold d; linarith only [a]
  have step : 2*b.L*r^2 ≤ d := by
    have l : r*(32*b.L) ≤ b.σ :=
      (le_div_iff₀ (mul_pos (by norm_num) b.pos)).mp (min_le_right _ _)
    unfold d
    linarith only [mul_le_mul_of_nonneg_left l p.le]
  refine ⟨d,u,?_⟩
  intro m n j x ψ φ s h w l
  rcases le_total d ‖φ 0‖ with large|small
  · refine ⟨φ 0,?_,large⟩
    rw [h.base.first]
    exact interior_subset (h.layer_mark w (by omega))
  have eq : ‖(d:ℂ)‖ = d := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos u]
  refine ⟨d,h.trapped w p q room step small j ?_,eq.ge⟩
  rw [mem_closedBall_zero_iff,eq]
  linarith only [u]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
