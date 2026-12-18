module

public import MandelbrotArea.PeakBounds
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A bounded approximation to a point mass

A single nearby escaping point suffices at each scale. No lower
bound on its distance from the bounded orbit is required.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

variable {f g : ℕ → ℂ}

variable {y u : ℂ} {R : ℝ}

public theorem test_function (a : c ∈ M) (h : Inside c x) (r : 0 < R) (l : R ≤ 1)
    (e : Esc c p) (j : ‖p-y‖ ≤ R^2) :
    ∃ g, Good x g ∧ ∀ i, ‖g i‖ ≤ 34 ∧ ‖x i-y‖ * ‖g i‖ ≤ 341*R ∧
      (x i = y → ‖g i-1‖ ≤ √(272*R)) := by
  obtain ⟨u,m,v,f,k,t⟩ := endpoint a h r e
  have d : ‖u-p‖ < R := mem_ball_zero_iff.mp (by
    rw [mem_ball_zero_iff,← dist_eq_norm]; exact mem_ball.mp m)
  have ne : u-p ≠ 0 := norm_pos_iff.mp (by linarith)
  let g := fun i ↦ peak (u-p) (x i-p) (f i)
  have b : Good x g := by
    simp only [g,peak,div_eq_mul_inv]
    exact (Good.const x 1).add ((((Good.const x 2).mul
      ((Good.coord x).sub (Good.const x p))).mul (k.sub (Good.const x 1))).mul
      (Good.const x _))
  refine ⟨g,b,fun i ↦ ?_⟩
  have w : x i-p ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (h.ne e i)).symm
  have q : f i^2 = (x i-p-(u-p))/(x i-p) := by rw [sub_sub_sub_cancel_right]; exact (t i).1
  have s : ‖g i‖ ≤ 34 := peak_bound ne w q (fun z ↦ (t i).2 (by linarith))
  have z : ‖x i-p‖*‖g i‖ ≤ 307*‖u-p‖ := peak_decay ne w q s
  refine ⟨s,?_,fun b ↦ ?_⟩
  · have l' : ‖p-y‖ ≤ R := by nlinarith
    have m := mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub (x i) p y)
      (norm_nonneg (g i))
    nlinarith [mul_le_mul l' s (norm_nonneg _) r.le]
  · have t' : ‖x i-p‖ ≤ R^2 := by rw [b,norm_sub_rev]; exact j
    have u1 : ‖u-p‖*‖g i-1‖^2 = 4*‖x i-p‖*‖g i‖ := (peak_identity ne w q).2
    have w1 : ‖g i-1‖^2 ≤ 272*R := by
      apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr ne)
      rw [u1]
      nlinarith [mul_le_mul t' s (norm_nonneg _) (sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le w1

end
end MandelbrotArea.Periods.SummableOrbit
