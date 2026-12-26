module

public import MandelbrotArea.RawSheetRecover
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Matching the two lifts on the bottom and both sides
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {A B W K U V T Y : Set ℂ} {P F G H g : ℂ → ℂ} {n : ℕ}
  {γ η : C(I,ℂ)} {a b z w x y : ℂ} {R : ℝ}

/-- The parts of a comparison which already carry the common lane
lift. The terminal connector need not be contained in the lane. -/
@[expose] public def lowerTrace (A : Set ℂ) (γ η : C(I,ℂ)) :=
  A ∪ (range γ ∪ range η)

public theorem lower_sub (A B : Set ℂ) (γ η : C(I,ℂ)) :
    lowerTrace A γ η ⊆ railSet A B γ η :=
  union_subset_union subset_union_left Subset.rfl

public theorem roof_sub (A B : Set ℂ) (γ η : C(I,ℂ)) :
    B ⊆ railSet A B γ η :=
  fun _ h => .inl (.inr h)

public theorem lower_ends (A : Set ℂ) (γ η : C(I,ℂ)) :
    γ 1 ∈ lowerTrace A γ η ∧ η 1 ∈ lowerTrace A γ η :=
  ⟨.inr (.inl ⟨1,rfl⟩),.inr (.inr ⟨1,rfl⟩)⟩

/-- The preimage of a closed target island, within the auxiliary
covering disk. Different connected components are kept separate. -/
@[expose] public def overIsland (P : ℂ → ℂ) (B : Set ℂ) :=
  disk ∩ P ⁻¹' B

@[expose] public def islandAt (P : ℂ → ℂ) (B : Set ℂ) (x : ℂ) :=
  pathComponentIn (overIsland P B) x

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
