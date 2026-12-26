module

public import MandelbrotArea.StripEndGrowth
import Mathlib.Tactic.Linarith

/-!
# Comparison across a horizontal chain

The radius of one step and the radius of the remaining steps determine
two overlapping closed intervals. Use the left endpoint of their
intersection as the intermediate point.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {r a b : ℝ} {N : ℕ}

public theorem height_chain {g : ℝ → ℝ} (r₀ : 0 < r)
    (m : ∀ u v : ℝ, |u-v| ≤ r/3 → g u ≤ 4*g v)
    (q : |a-b| ≤ N*(r/3)) : g a ≤ 4^N*g b := by
  induction N generalizing a with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] at q
    rw [q,pow_zero,one_mul]
  | succ N ih =>
    rw [Nat.cast_succ,add_mul,one_mul,abs_le] at q
    have h : 0 ≤ (N:ℝ)*(r/3) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    let c := max (a-r/3) (b-N*(r/3))
    have u : |a-c| ≤ r/3 := by
      rw [abs_le,neg_le_sub_iff_le_add,sub_le_iff_le_add']
      exact ⟨max_le (by linarith) (by linarith),sub_le_iff_le_add.mp (le_max_left _ _)⟩
    have v : |c-b| ≤ N*(r/3) := by
      rw [abs_le,neg_le_sub_iff_le_add,sub_le_iff_le_add']
      exact ⟨sub_le_iff_le_add.mp (le_max_right _ _),max_le (by linarith) (by linarith)⟩
    rw [pow_succ',mul_assoc]
    exact (m _ _ u).trans (mul_le_mul_of_nonneg_left (ih v) (by norm_num))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
