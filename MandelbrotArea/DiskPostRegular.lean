module

public import MandelbrotArea.DiskPostBasic

/-!
# Regularity of raw iterates away from the preimages of critical values
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x z : ℂ} {h j : ℕ}

public theorem rawBad_avoid (u : z ∉ rawBad x h) (p : j < h) :
    (quad x)^[j] z ≠ 0 := by
  intro e
  apply u
  apply mem_rawPost.mpr
  refine ⟨h-j, ⟨Nat.sub_pos_of_lt p, Nat.sub_le _ _⟩, ?_⟩
  calc
    (quad x)^[h-j] 0 = (quad x)^[h-j] ((quad x)^[j] z) := by rw [e]
    _ = (quad x)^[h] z := by rw [← iterate_add_apply, Nat.sub_add_cancel p.le]

public theorem rawBad_regular (u : z ∉ rawBad x h) :
    deriv ((quad x)^[h]) z ≠ 0 := by
  have regular (i : ℕ) (p : i ≤ h) : mulAt x z i ≠ 0 := by
    induction i with
    | zero => exact one_ne_zero
    | succ i ih =>
      rw [mulAt_step]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (rawBad_avoid u p)) (ih (Nat.le_of_succ_le p))
  rw [(state x z h).2.deriv]
  exact regular h le_rfl

end MandelbrotArea.Periods.Renorm.Coverage.Surface
