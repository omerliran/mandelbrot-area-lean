module

public import MandelbrotArea.VisitMatchMain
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
# The data for comparing two enclosing traces at one middle point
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
  {b : ℕ} {r τ : ℝ}
  {Z' K' W' X X' : Set ℂ}

/-- A trace seen from a particular middle point. Y is its starting
component, T its terminal component and W the two flanks before their
first arrival at T. X is the closed middle prefix running to z. -/
public structure TraceWitness (Y T W K X : Set ℂ) (z : ℂ) : Prop where
  compact : IsCompact K
  inside : K ⊆ disk
  covers : K ⊆ (W ∪ T) ∪ Y
  before : Disjoint W T
  flanks : ∀ D : Set ℂ, IsClosed D → Disjoint W D → Disjoint Y (Envelope.solid D) →
    Disjoint W (Envelope.solid D)
  connected : IsPreconnected X
  origin : (X ∩ Y).Nonempty
  avoids : Disjoint X T
  enters : X ⊆ Y ∪ Envelope.solid K
  point : z ∈ X
  enclosed : z ∈ Envelope.solid K

public theorem TraceWitness.other (c : TraceWitness Y T W K X z)
    (a : Disjoint Z W) (b : Disjoint Z T) (e : Disjoint Z Y) :
    Disjoint Z K :=
  (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨a,b⟩,e⟩).mono_right c.covers

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
