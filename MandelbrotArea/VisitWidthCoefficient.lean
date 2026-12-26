module

public import MandelbrotArea.VisitWidthBasic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The coefficient from the disjoint visit tests
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {h : ℕ}

public theorem visit_coefficient :
    (((4*visitBudget+5)*256:ℕ):ℝ)*2 ≤ (visitBudget:ℝ)^2/50 := by
  norm_num [visitBudget]

public theorem visit_upper (p W V : ℝ) (hp : 0 ≤ p) (hw : 0 ≤ W)
    (c : (((4*h+5)*256:ℕ):ℝ)*2 ≤ (h:ℝ)^2/50) (d : 0 < h)
    (v : V*(h:ℝ)^2 ≤ p*((((4*h+5)*256:ℕ):ℝ)*(2*W))) :
    V ≤ p*(W/50) := by
  have pos : 0 < (h:ℝ) := Nat.cast_pos.mpr d
  apply le_of_mul_le_mul_right _ (pow_pos pos 2)
  calc
    V*(h:ℝ)^2 ≤ p*((((4*h+5)*256:ℕ):ℝ)*(2*W)) := v
    _ = (p*W) * ((((4*h+5)*256:ℕ):ℝ)*2) := by ring
    _ ≤ (p*W) * ((h:ℝ)^2/50) := mul_le_mul_of_nonneg_left c (mul_nonneg hp hw)
    _ = p*(W/50)*(h:ℝ)^2 := by ring

end MandelbrotArea.Periods.Renorm.Coverage.Surface
