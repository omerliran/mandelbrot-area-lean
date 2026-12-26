module

public import MandelbrotArea.StripEndMain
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
# The clearance fraction from a finite chain of disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {i : Idx} {U V K L D : Set ℂ}
  {f g C : ℂ → ℂ} {h s t p r a b : ℝ} {x y z : ℂ} {N : ℕ}

/-- Clearance fraction after N comparisons on one horizontal period. -/
@[expose] public def clearance (N : ℕ) : ℝ := 1 / (2*4^N)

public theorem clearance_pos (N : ℕ) : 0 < clearance N := by
  unfold clearance
  positivity

public theorem clearance_half (N : ℕ) : clearance N ≤ 1/2 := by
  have e : (1:ℝ) ≤ 4^N := one_le_pow₀ (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
