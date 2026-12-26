module

public import MandelbrotArea.WideBandTop
public import MandelbrotArea.WideBandWide
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Full-height passage rectangles project injectively with disjoint images
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}
  {U W : Set ℂ} {f : ℂ → ℂ} {Λ : Type}
  {i j : Idx} {g : ℂ → ℂ} {n : ℤ}
  {k l : Lane S × Bool} {A B : Entry S}
  {G : Passage S}

namespace Passage

public theorem paired_of_padded (m : z ∈ E.padded) (k : w ∈ F.padded)
    (c : E.start.chart z = F.start.chart w) : E.paired F := by
  obtain ⟨g,d,-,h|h⟩ := match_padded m k c
  · exact Or.inl ⟨g,d,h⟩
  · exact Or.inr ⟨g,d,h⟩

public theorem padded_inj (E : Passage S) : InjOn E.start.chart E.padded := by
  intro x m y j c
  obtain ⟨g,d,k,b⟩ := match_padded m j c
  have h : g (E.start.lift x) = E.start.lift x :=
    E.free d b (ball_subset_closedBall (E.start.into m.1))
  exact E.start.orient.inverse.2.injOn m.1 j.1 (h.symm.trans k)

public theorem rectangle_inj (E : Passage S) : InjOn E.start.chart E.rectangle :=
  E.padded_inj.mono E.rectangle_sub

public theorem padded_apart (h : ¬ E.paired F) :
    Disjoint (E.start.chart '' E.padded) (F.start.chart '' F.padded) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,m,rfl⟩ ⟨y,j,c⟩
  exact h (paired_of_padded m j c.symm)

public theorem rectangle_apart (h : ¬ E.paired F) :
    Disjoint (E.start.chart '' E.rectangle) (F.start.chart '' F.rectangle) :=
  (padded_apart h).mono (image_mono E.rectangle_sub) (image_mono F.rectangle_sub)

end Passage

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
