module

public import MandelbrotArea.BaseShiftBasic

/-!
# Matching winning sides and choosing one horizontal representative
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {S : Layout Idx} {X Y : Side S}
  {z w : ℂ} {i : Idx} {x y s : ℝ}

/-- A deck transformation matching the lifts must also match the
unique winning sides at those lifts. -/
public theorem Side.ready_match (m : X.ready z) (k : Y.ready w)
    (e : X.chart z = Y.chart w) :
    ∃ g : ℂ → ℂ, ClosedDeck S.proj g ∧ g '' X.arc = Y.arc ∧ g (X.lift z) = Y.lift w := by
  rw [X.cover m.1, Y.cover k.1] at e
  have i := X.into m.1
  obtain ⟨g, d, l⟩ := S.cover.closed_transitive S.domain i (Y.into k.1) e.symm
  have a := Side.move_wins d i m.2.1
  rw [l] at a
  exact ⟨g, d, congrArg Side.arc (Side.win_unique a k.2.1), l⟩

/-- A half-open frame takes exactly one representative of each
translation class that meets it. -/
public theorem Layout.frame_eq (a : x ∈ S.frame i s) (b : y ∈ S.frame i s)
    (n : ℤ) (e : x = y + n*S.width i) : x = y := by
  have zero : n = 0 := (existsUnique_add_zsmul_mem_Ico (S.width_pos i) y s).unique
    (by simpa [frame, e, zsmul_eq_mul] using a)
    (by simpa [frame] using b)
  simpa [zero] using e

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
