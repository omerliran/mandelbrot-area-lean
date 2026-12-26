module

public import MandelbrotArea.VisitWordQuiet
public import MandelbrotArea.VisitWordSplit
public import MandelbrotArea.VisitWordCount
public import MandelbrotArea.VisitWordRealize
public import MandelbrotArea.VisitWordFirst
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
# The number of lifted visits from the actual word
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

/-- Counting visits needs only the one-gap assertion for peripheral
classes. No upper bound on the number of boundary contacts is used. -/
public theorem usesRecord.few [Finite Idx] (u₀ : usesRecord E f R C a c₀ s t)
    (q₀ : PuncturedLayout B U P) (p₀ : DiskMatch B x n M D)
    (d : Recovered x n P (E.physical (E.trimmed (roofExceptions R))) G F)
    (l : ReturnsOn E B P G s f) :
    (E.met B P G s t).Finite ∧ (E.met B P G s t).ncard ≤ c₀.1.length + 1 := by
  obtain ⟨c,ω,w,r⟩ := u₀.word
  have j := u₀.good
  have e := Passage.trimmed_base j
  rw [← r]
  refine seen_count (B := B) (P := P) (G := G) w ?_ ?_
  · intro α β a₁ h₁
    obtain ⟨T,b₀,g⟩ := p₀.at_hit d e j h₁.left
    exact ⟨T,h₁.only_lift p₀ d q₀ e j l b₀ g⟩
  intro u v a₁ a₂ g
  exact g.split_seen p₀ d e j

/-- The physical and lifted bounds hold on the very same closed
prefix used by the signed record. -/
public theorem usesRecord.visit_bounds [Finite Idx] (u₀ : usesRecord E f R C a c₀ s t)
    (q₀ : PuncturedLayout B U P) (p₀ : DiskMatch B x n M D)
    (d : Recovered x n P (E.physical (E.trimmed (roofExceptions R))) G F)
    (l : ReturnsOn E B P G s f) :
    (E.met B P G s t).Finite ∧
    (reachedMarks c₀.1 (stopMark c₀.1)).card ≤ (E.met B P G s t).ncard ∧
    (E.met B P G s t).ncard ≤ c₀.1.length + 1 := by
  obtain ⟨k,m⟩ := u₀.few q₀ p₀ d l
  exact ⟨k,u₀.many d p₀ k,m⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
