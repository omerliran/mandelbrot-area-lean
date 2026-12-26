module

public import MandelbrotArea.MatchedSideBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniqueness of the sides matched by one inclusion lift
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {B D S : Layout Idx}
  {X X' : Side B} {Y Y' : Side D} {ε : ℝ} {F : ℂ → ℂ}

private theorem quarter_point (Z : Side S) :
    ∃ z ∈ disk, (Z.place z).im = 1/4 := by
  have t : hline (1/4) 0 ∈ band 1 := hline_in (by constructor <;> norm_num) 0
  exact ⟨_, Z.into t, by rw [Z.placed t, hline_im]⟩

public theorem Aligned.right (h : Aligned F ε X Y) (k : Aligned F ε X Y')
    (s : ε < 1/4) (v : MapsTo F disk disk) : Y = Y' := by
  apply Side.arc_ext
  by_contra ne
  obtain ⟨z, m, e⟩ := quarter_point X
  have a := (abs_le.mp (h z m)).2
  have b := (abs_le.mp (k z m)).2
  linarith only [a, b, e, s, Y.height_sum Y' ne (v m)]

public theorem Aligned.left (h : Aligned F ε X Y) (k : Aligned F ε X' Y)
    (s : ε < 1/4) : X = X' := by
  apply Side.arc_ext
  by_contra ne
  obtain ⟨z, m, e⟩ := quarter_point X
  have a := (abs_le.mp (h z m)).2
  have b := (abs_le.mp (k z m)).1
  linarith only [a, b, e, s, X.height_sum X' ne m]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
