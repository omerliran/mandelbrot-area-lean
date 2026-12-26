module

public import MandelbrotArea.MatchedSideRel
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Reaching a specified middle point on an arbitrary lifted side
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx}
  {X X' : Side B} {Y Y' : Side D} {α : Idx → ℝ} {ε : ℝ}
  {f g F G : ℂ → ℂ} {x y z : ℂ}
/-- The central height in the normalized strip is exactly rank zero. -/
public theorem Side.mid_height (X : Side S) (m : z ∈ disk) (r : X.rank z = 0) :
    (X.place z).im = 1/2 := by
  apply strip_cot_eq (a := (X.place z).im) (b := 1/2) (X.orient.to_band m)
    (show (1:ℝ)/2 ∈ Ioo 0 1 from ⟨by norm_num,by norm_num⟩)
  rw [← X.rank_place m,r,mul_one_div,Real.cos_pi_div_two,zero_div]

/-- Every rank-zero point of every target side has a preimage
under the same chosen inclusion lift. -/
public theorem ThinEnds.reach_zero [Fintype Idx] (h : ThinEnds B D α ε)
    (a : Raises D.proj B.proj disk F) (Y : Side D) (m : z ∈ disk) (r : Y.rank z = 0) :
    ∃ x ∈ disk, F x = z := by
  have v := h.small
  have e := Y.mid_height m r
  exact h.surj a ⟨m,h.over_middle Y m (by linarith) (by linarith)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
