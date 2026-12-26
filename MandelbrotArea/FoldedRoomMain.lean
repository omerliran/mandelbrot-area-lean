module

public import MandelbrotArea.FoldedRoomAvoid
public import MandelbrotArea.FoldedRoomInclude
public import MandelbrotArea.FoldedRoomGap
public import MandelbrotArea.FoldedRoomIntermediate
public import MandelbrotArea.FoldedRoomTower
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
# Euclidean clearance on the whole closed source
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {S T : Layout Idx} {i : Idx} {f g Q : ℂ → ℂ}
  {K U V W : Set ℂ} {x y z : ℂ} {p q h t r δ : ℝ} {n k j : ℤ}
  {ε α β s u v a b w : ℝ} {N : ℕ} {e : ℂ}
  {B C : ℝ} {L : ℕ} {c : Idx → ℝ}
  {D : Set ℂ}
variable [Fintype Idx]

/-- The closed source lies inside the base disk, by connectedness and
avoidance of the entire outer boundary. -/
public theorem FoldedEnd.enclosed (b₀ : FoldedEnd S T i f h r N L) :
    closure (filledStrip f (T.island i) h) ⊆ S.pool i h := by
  obtain ⟨_,_,t,_⟩ := b₀.compare
  have y : T.chart i 0 ∈ T.island i := mem_image_of_mem _ (mem_closedBall_self one_pos.le)
  have c := (b₀.strip.domain b₀.cut.pos b₀.cut.half).2.closure
  exact (S.stripEnd i).enclose b₀.cut.pos b₀.cut.half b₀.cut.radius c.isPreconnected
    ⟨_,subset_closure (.inl y),.inl (t.inside i y)⟩ (fun _ m => b₀.avoid m)

/-- A uniform Euclidean clearance for every point of the closed
source, measured in units of the final disk diameter. -/
public theorem FoldedEnd.margin (b₀ : FoldedEnd S T i f h r N L)
    (m : y ∈ closure (filledStrip f (T.island i) h)) :
    ball y (clearance L * Metric.diam (T.island i)) ⊆ S.pool i h := by
  obtain ⟨_,_,t,_⟩ := b₀.compare
  exact b₀.cut.gap (S.stripEnd i) (t.inside i) (b₀.enclosed m) (b₀.avoid m)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
