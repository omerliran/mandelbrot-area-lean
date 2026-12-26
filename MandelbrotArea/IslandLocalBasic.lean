module

public import MandelbrotArea.SignedBoxMain
public import MandelbrotArea.HullArcMain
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
# Relative neighborhoods within lifted target islands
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
  {C : ℂ → ℂ} {D : Set ℂ}

/-- On a lifted closed disk, membership of the path component is
locally constant in the relative topology, including at rim points. -/
@[expose] public def LocalIslands (P : ℂ → ℂ) (B : Set ℂ) :=
  ∀ z ∈ overIsland P B, islandAt P B z ∈ 𝓝[overIsland P B] z

public theorem LocalIslands.near (l : LocalIslands P B) (i : z ∈ overIsland P B) :
    ∀ᶠ w in 𝓝 z, P w ∈ B → w ∈ islandAt P B z := by
  obtain ⟨U,k,o,m⟩ := mem_nhdsWithin.mp (l z i)
  filter_upwards [k.mem_nhds o,open_disk.mem_nhds i.1] with y j h
  exact fun d => m ⟨j,h,d⟩

public theorem LocalIslands.stable (l : LocalIslands P B) (i : z ∈ islandAt P B x) :
    ∀ᶠ w in 𝓝 z, P w ∈ B → w ∈ islandAt P B x := by
  rw [← islandAt_eq i]
  exact l.near (islandAt_sub _ _ _ i)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
