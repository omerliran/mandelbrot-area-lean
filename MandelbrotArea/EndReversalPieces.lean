module

public import MandelbrotArea.EndReversalBasic
import Mathlib.Tactic.Ring

/-!
# The three pieces of a reversed capped path
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {x y : ℂ} {γ η ρ : C(I,ℂ)}

public theorem CapJoin.back_left (h : CapJoin M U V x y γ η ρ) (t : I) :
    ρ t = backPath h.path (timePart 0 midCut t) := by
  change ρ t = h.path (unitInterval.symm (timePart 0 midCut t))
  refine (h.right_time t).symm.trans (congrArg h.path (Subtype.ext ?_))
  change 1-t.val/2 = 1-AffineMap.lineMap (0:ℝ) (1/2) t.val
  rw [AffineMap.lineMap_apply_ring]
  ring

public theorem CapJoin.back_middle (h : CapJoin M U V x y γ η ρ) (t : I) :
    backPath η t = backPath h.path (timePart midCut lateCut t) := by
  change η (unitInterval.symm t) = h.path (unitInterval.symm (timePart midCut lateCut t))
  refine (h.middle_time (unitInterval.symm t)).symm.trans (congrArg h.path (Subtype.ext ?_))
  change (1+(1-t.val))/4 = 1-AffineMap.lineMap (1/2:ℝ) (3/4) t.val
  rw [AffineMap.lineMap_apply_ring]
  ring

public theorem CapJoin.back_right (h : CapJoin M U V x y γ η ρ) (t : I) :
    γ t = backPath h.path (timePart 1 lateCut t) := by
  change γ t = h.path (unitInterval.symm (timePart 1 lateCut t))
  refine (h.left_time t).symm.trans (congrArg h.path (Subtype.ext ?_))
  change t.val/4 = 1-AffineMap.lineMap (1:ℝ) (3/4) t.val
  rw [AffineMap.lineMap_apply_ring]
  ring

end MandelbrotArea.Periods.Renorm.Coverage.Surface
