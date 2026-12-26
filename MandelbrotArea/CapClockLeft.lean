module

public import MandelbrotArea.CapClockBasic
import Mathlib.Topology.Path
import Mathlib.Tactic.Linarith

/-!
# The initial cap and middle interval of the rescaled clock
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

private theorem clock_first_half (a b t : I) (m : t.val ≤ 1/2) :
    capClock a b t = ((timePart 0 a).trans (timePart a b)).extend (2*t.val) := by
  have e := Path.extend_trans_of_le_half ((timePart 0 a).trans (timePart a b))
    (timePart b 1) m
  rw [Path.extend_apply _ t.property] at e
  exact e

public theorem capClock_left (a b t : I) : capClock a b (leftCut t) = timePart 0 a t := by
  have e : (leftCut t).val = t.val/4 := rfl
  rw [clock_first_half _ _ _ (by linarith [t.2.2]), e,
    Path.extend_trans_of_le_half _ _ (by linarith [t.2.2]),
    show 2*(2*(t.val/4)) = t.val by linarith, Path.extend_apply _ t.property]

public theorem capClock_middle (a b t : I) : capClock a b (tipTime 1 t) = timePart a b t := by
  have e : (tipTime 1 t).val = (1+t.val)/4 := by
    change AffineMap.lineMap (1/4:ℝ) (1-1/2) t.val = (1+t.val)/4
    rw [AffineMap.lineMap_apply_ring]
    linarith
  rw [clock_first_half _ _ _ (by linarith [t.2.2]), e,
    Path.extend_trans_of_half_le _ _ (by linarith [t.2.1]),
    show 2*(2*((1+t.val)/4))-1 = t.val by linarith, Path.extend_apply _ t.property]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
