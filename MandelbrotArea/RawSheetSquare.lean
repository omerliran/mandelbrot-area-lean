module

public import MandelbrotArea.RawSheetBasic

/-!
# A quadratic lift through a prescribed point on the disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a x z : ℂ} {G : ℂ → ℂ}

public theorem quad_branch (c : AnalyticOnNhd ℂ G disk)
    (m : ∀ z ∈ disk, G z ≠ x) (i : z ∈ disk) (e : quad x a = G z) :
    ∃ F, AnalyticOnNhd ℂ F disk ∧ F z = a ∧ ∀ w ∈ disk, quad x (F w) = G w := by
  have reg : AnalyticOnNhd ℂ (fun w => G w - x) disk :=
    fun w h => (c w h).sub analyticAt_const
  obtain ⟨R,r,_,sq⟩ := reg.exists_root (fun w h => sub_ne_zero.mpr (m w h))
    (by decide : 2 ≠ 0)
  have over (w) (h : w ∈ disk) : quad x (R w) = G w := by
    rw [quad, ← sq w h, sub_add_cancel]
  have eq : a ^ 2 = R z ^ 2 := add_right_cancel (e.trans (over z i).symm)
  rcases eq_or_eq_neg_of_sq_eq_sq a (R z) eq with b | b
  · exact ⟨R,r,b.symm,over⟩
  exact ⟨-R,r.neg,b.symm,fun w h => by rw [Pi.neg_apply,quad_even,over w h]⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
