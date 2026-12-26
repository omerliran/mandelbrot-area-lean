module

public import MandelbrotArea.LiftedFamilyMain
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
# Starting on one rim and recovering into one primary
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G Q : ℂ → ℂ} {U K T W M Z Y : Set ℂ} {D : ℂ → Set ℂ}
  {x y z a : ℂ} {n : ℕ} {i : Idx}
  {s t u v α β : ℝ}

/-- The bottom lies in one component on the rim over its own label.
The whole component recovers into the corresponding initial primary. -/
public structure StartIsland (E : Passage A) (B : Layout Idx)
    (x : ℂ) (n : ℕ) (P G F : ℂ → ℂ) (i : Idx) (Y : Set ℂ) : Prop where
  lifted : Y ∈ B.lifted P
  maps : MapsTo (quad x)^[n] (A.island i) (B.island i)
  back : MapsTo F Y (A.island i)
  feet : MapsTo (E.foot G) E.baseInterval Y
  rim : ∀ s ∈ E.baseInterval, P (E.foot G s) ∉ interior (B.island i)

public theorem StartIsland.over (h : StartIsland E B x n P G F i Y)
    (d : RawSheet x n P F) (b : z ∈ Y) : P z ∈ B.island i := by
  rw [← d.over z (Layout.lifted_sub h.lifted b)]
  exact h.maps (h.back b)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
