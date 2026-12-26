module

public import MandelbrotArea.StageMassMain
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
# Matching lifted ends by their heights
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

/-- A physical label of a lifted end. -/
@[expose] public def Side.atLabel (X : Side S) (i : Idx) : Prop :=
  ∃ g : ℂ → ℂ, ClosedDeck S.proj g ∧ g '' X.arc = (S.side i).arc

/-- Both heights are measured at points related by one fixed lift
of the inclusion of the exteriors. -/
@[expose] public def Aligned (F : ℂ → ℂ) (ε : ℝ) (X : Side B) (Y : Side D) : Prop :=
  ∀ z ∈ disk, |(Y.place (F z)).im - (X.place z).im| ≤ ε

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
