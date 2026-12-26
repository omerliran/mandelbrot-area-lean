module

public import MandelbrotArea.PhysicalRoomBasic
import Mathlib.Tactic.NormNum

/-!
# Critical marks and diameter of a central physical piece
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n k : ℕ} {K : Set ℂ} {x : ℂ} {r s : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes}
  {G : ℕ → ℂ → ℂ}

public lemma Block.zero (a : Block r b m n x ψ φ s G k) :
    0 ∈ piece m x ψ φ s G 0 (k+1) := by
  have h := a.legs.orbit a.frame a.slice (Nat.zero_le m) (l := 0) (j := k+1)
    (by have := a.depth; omega)
  simpa using interior_subset h

public lemma Block.value (a : Block r b m n x ψ φ s G k) :
    (quad x)^[m+1] 0 ∈ piece m x ψ φ s G 0 (k+1) := by
  have h := a.legs.orbit a.frame a.slice (Nat.zero_le m) (l := 1) (j := k+1)
    (by have := a.depth; omega)
  simpa using interior_subset h

public lemma small_diam (t : K ⊆ ball (0:ℂ) 5) : Metric.diam K ≤ 10 := by
  calc
    Metric.diam K ≤ 2 * (5 : ℝ) :=
      diam_le_of_subset_closedBall (by norm_num) (t.trans ball_subset_closedBall)
    _ = 10 := by norm_num

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
