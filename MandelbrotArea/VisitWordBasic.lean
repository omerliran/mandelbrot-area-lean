module

public import MandelbrotArea.VisitChangeMain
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
# Lifted contacts in the pieces of a physical word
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
  {cE : ContinuousOn (E.leaf s) (Icc 0 1)}

/-- Components met on an arbitrary closed part of a single leaf. -/
@[expose] public def Passage.seen (E : Passage A) (B : Layout Idx)
    (P G : ℂ → ℂ) (s α β : ℝ) :=
  {Z ∈ B.lifted P | ∃ t ∈ Icc α β, E.rise G s t ∈ Z}

/-- The lifting property needed to count components from physical
words. It concerns only gaps peripheral relative to all marks. -/
@[expose] public def ReturnsOn (E : Passage A) (B : Layout Idx)
    (P G : ℂ → ℂ) (s : ℝ) (f : DiskFrames M D χ) :=
  ∀ cE : ContinuousOn (E.leaf s) (Icc 0 1),
  ∀ α β a b, ∀ g : DiskGap M D (E.leaf s) α β a b,
    Peripheral M (g.path cE f (Subset.refl _)) →
    ∀ Y ∈ B.lifted P, E.rise G s α ∈ Y → E.rise G s β ∈ Y

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
