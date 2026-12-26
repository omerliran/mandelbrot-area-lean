module

public import MandelbrotArea.HullRailsMain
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
# The family of path components above all the target disks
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

/-- The nonempty lifted components of a fixed target layout. -/
@[expose] public def Layout.lifted (B : Layout Idx) (P : ℂ → ℂ) : Set (Set ℂ) :=
  {Y | ∃ i z, z ∈ overIsland P (B.island i) ∧ Y = islandAt P (B.island i) z}

/-- An open projection domain with an omitted point inside every
target disk. Distinct target disks have disjoint closures. -/
public structure PuncturedLayout (B : Layout Idx) (U : Set ℂ)
    (P : ℂ → ℂ) : Prop where
  proj : Projection U P
  domain : IsOpen U
  apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j))
  omitted : ∀ i, ∃ a ∈ interior (B.island i), a ∉ U

public theorem Layout.lifted_path (h : Y ∈ B.lifted P) :
    IsPathConnected Y := by
  obtain ⟨_,_,j,rfl⟩ := h
  exact islandAt_path j

public theorem Layout.lifted_sub (h : Y ∈ B.lifted P) : Y ⊆ disk := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact fun _ j => (islandAt_sub _ _ _ j).1

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
