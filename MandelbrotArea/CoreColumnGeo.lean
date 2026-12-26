module

public import MandelbrotArea.CoreColumnScore
public import MandelbrotArea.CoreColumnWinner
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# A whole column selects its prescribed opposite end
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}

public theorem Passage.column_select (E : Passage S) (m : z ∈ column E.near E.far) :
    E.selects z := by
  have i := E.data.near_pos
  have j := E.data.far
  obtain ⟨b,c⟩ := column_angle i j m
  obtain ⟨k,a,l⟩ := tilt_sign b c
  refine E.select k ?_ a l (column_lead i j m)
  rw [unfold_norm]
  exact (base_iff i (i.trans j)).mp m.1

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
