module

public import MandelbrotArea.CapClockBasic
import Mathlib.Topology.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reversing affine path segments and reading the last part of the clock
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

public theorem timePart_back (a b t : I) :
    timePart a b (unitInterval.symm t) = timePart b a t := by
  apply Subtype.ext
  change AffineMap.lineMap a.val b.val (unitInterval.symm t).val =
    AffineMap.lineMap b.val a.val t.val
  rw [unitInterval.coe_symm_eq,AffineMap.lineMap_apply_one_sub]

public theorem capClock_right (a b t : I) : capClock a b (rightCut t) = timePart 1 b t := by
  have h : 1 / 2 ≤ (rightCut t).val := by
    change 1 / 2 ≤ 1 - t.val / 2
    linarith [t.2.2]
  have e : 2 * (rightCut t).val - 1 = (unitInterval.symm t).val := by
    rw [unitInterval.coe_symm_eq]
    change 2 * (1 - t.val / 2) - 1 = 1 - t.val
    ring
  have v := Path.extend_trans_of_half_le ((timePart 0 a).trans (timePart a b))
    (timePart b 1) h
  rw [Path.extend_apply _ (rightCut t).property,e,
    Path.extend_apply _ (unitInterval.symm t).property] at v
  exact v.trans (timePart_back b 1 t)

public theorem timePart_self (a t : I) : timePart a a t = a :=
  Subtype.ext (AffineMap.lineMap_same_apply a.val t.val)

public theorem pathPart_back (τ : C(I,ℂ)) (a b : I) :
    backPath (pathPart τ a b) = pathPart τ b a :=
  ContinuousMap.ext (fun t => congrArg τ (timePart_back a b t))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
