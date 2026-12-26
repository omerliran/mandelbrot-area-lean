module

public import MandelbrotArea.VisitMatchActual
public import MandelbrotArea.VisitMatchEnd
public import MandelbrotArea.VisitMatchFirst
public import MandelbrotArea.VisitMatchContact
public import MandelbrotArea.VisitMatchCount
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
# Physical discoveries give distinct lifted discoveries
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

/-- Distinct physical discoveries on the signed stopped word
supply distinct lifted components by the time of its last stop. -/
public theorem usesRecord.many (j : usesRecord E f R C a c₀ s t)
    (c : Recovered x n P (E.physical (E.trimmed (roofExceptions R))) G F)
    (p : DiskMatch B x n M D) (k : (E.met B P G s t).Finite) :
    (reachedMarks c₀.1 (stopMark c₀.1)).card ≤ (E.met B P G s t).ncard := by
  have r := j.visits p.finite
  have m : ∀ z ∈ reachedMarks c₀.1 (stopMark c₀.1), z ∈ M := by
    intro z h
    obtain ⟨_,_,l⟩ := (r z).mpr h
    exact l.mark
  refine count_reached (F := F) (D := D) ?_ ?_ k
  · intro z h
    obtain ⟨w,l,i⟩ := (r z).mpr h
    obtain ⟨T,e,b,q⟩ := p.contact c (Passage.trimmed_base j.good) j.good i.time i.mark i.point
    exact ⟨T,⟨e,w,l,b⟩,q⟩
  intro T e u h v g
  exact p.label_unique e.1 (m u h) (m v g)

/-- A physical first stop is also a first stop on its particular
lifted component, even if another lift of the label occurred earlier. -/
public theorem usesRecord.first_component (j : usesRecord E f R C a c₀ s t)
    (c : Recovered x n P (E.physical (E.trimmed (roofExceptions R))) G F)
    (p : DiskMatch B x n M D)
    (l : MapsTo (quad x)^[n] (D (stopMark c₀.1)) (B.island i)) :
    let T := islandAt P (B.island i) (E.rise G s t)
    T ∈ B.lifted P ∧ FirstOn E G (E.trimmed (roofExceptions R)) T s t := by
  have z₀ := j.over c l
  have q := Layout.lifted_contains z₀
  exact ⟨q,j.first_on c p q (islandAt_self z₀)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
