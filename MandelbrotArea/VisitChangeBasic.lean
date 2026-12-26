module

public import MandelbrotArea.TracePairMain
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
# Closed contact times and changes of lifted component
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
  {χ C : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {R : ∀ a ∈ M, DiskRoof (D a) W} {c₀ : List C(I,ℂ) × Set ℂ}
  {h : ℕ} {L : ℝ → ℂ}
  {p q : ℂ} {ω : List C(I,ℂ)} {V H R₀ : Set ℝ}
  {cL : ContinuousOn L (Icc 0 1)}

/-- The closed contact times of one lifted component along a leaf. -/
@[expose] public def timesOn (L : ℝ → ℂ) (Y : Set ℂ) (α β : ℝ) :=
  Icc α β ∩ L ⁻¹' Y

/-- The union of the other components, relative to the covering disk. -/
@[expose] public def Layout.others (B : Layout Idx) (P : ℂ → ℂ) (Y : Set ℂ) :=
  {z ∈ disk | P z ∉ B.region ∧ z ∉ Y}

public theorem Layout.other_iff (B : Layout Idx) (P : ℂ → ℂ) (Y : Set ℂ) (z : ℂ) :
    z ∈ B.others P Y ↔ z ∈ disk ∧ P z ∉ B.region ∧ z ∉ Y := Iff.rfl

public theorem Layout.times_disjoint (B : Layout Idx) (P : ℂ → ℂ) (Y : Set ℂ)
    (L : ℝ → ℂ) (α β : ℝ) :
    Disjoint (timesOn L Y α β) (timesOn L (B.others P Y) α β) :=
  disjoint_left.mpr fun _ l k => k.2.2.2 l.2

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
