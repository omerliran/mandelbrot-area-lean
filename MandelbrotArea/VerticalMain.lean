module

public import MandelbrotArea.VerticalLow
public import MandelbrotArea.VerticalRim
public import MandelbrotArea.VerticalEnds
public import MandelbrotArea.VerticalSides
public import MandelbrotArea.VerticalPort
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
# The marked class of every capped vertical
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {X Y : Side S}
  {i k : Idx} {a b z : ℂ} {s r : ℝ} {t : I} {γ η ρ ξ : C(I,ℂ)} {v : I → ℂ}
  {m n j h : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}

/-- Any compatible choice of caps on a vertical gives precisely
the class of the original ordered sides of the passage. -/
public theorem Passage.vertical_class (u : s ∈ E.baseInterval)
    (d : CapJoin S.marks (S.island i) (S.island k)
      (S.chart i 0) (S.chart k 0) γ (E.vertical s u) ρ) :
    ByEnds E.start E.finish d.path := by
  have l := vertical_rim u
  have c := E.vertical_cont s
  exact byEnds_id d l (low_of_endpoint c l.inside (E.vertical_start s))
    (finish_of_endpoint c l.inside (vertical_finish u))

public theorem Passage.vertical_essential [Fintype Idx] (u : s ∈ E.baseInterval)
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (d : CapJoin S.marks (S.island i) (S.island k)
      (S.chart i 0) (S.chart k 0) γ (E.vertical s u) ρ) :
    ¬ Peripheral S.marks d.path :=
  fun p => E.different (congrArg Side.arc ((vertical_class u d).diagonal a p))

/-- The same pair of chart labels works on the whole closed
rectangle, including the two outer verticals. -/
public theorem Passage.rim_labels (E : Passage S) :
    ∃ i k, (∀ s ∈ E.baseInterval, ∃ w : ℂ, ‖w‖ = 1 ∧ S.chart i w = E.leaf s 0) ∧
      ∀ s ∈ E.baseInterval, ∃ w : ℂ, ‖w‖ = 1 ∧ S.chart k w = E.leaf s 1 := by
  obtain ⟨i,u⟩ := E.start.rim_points
  obtain ⟨k,v⟩ := E.finish.rim_points
  refine ⟨i,k,fun s h => ?_,fun s h => ?_⟩
  · rw [leaf_rim h (.inl rfl)]
    exact u _ (E.vertical_start s)
  rw [leaf_rim h (.inr rfl)]
  exact v _ (vertical_finish h)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
