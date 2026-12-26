module

public import MandelbrotArea.SignedStopBasic

/-!
# Visited disks and first contact for a signed record
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {E : Passage S}
  {a : ℂ} {M Z : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {C : ℂ → ℂ → ℂ} {s t β : ℝ} {F : ∀ b ∈ M, DiskRoof (D b) Z}
  {c₀ : List C(I,ℂ) × Set ℂ}

public theorem usesRecord.visits (u : usesRecord E f F C a c₀ s β) (k : M.Finite) :
    ∀ y, (∃ t ∈ Icc (0:ℝ) β, DiskHit M D (E.leaf s) t y) ↔
      y ∈ reachedMarks c₀.1 (stopMark c₀.1) := by
  obtain ⟨_,_,v,m,_⟩ := u
  intro y
  rw [v.visited k,m.reached]

public theorem usesRecord.miss (u : usesRecord E f F C a c₀ s β) (i : t ∈ Ico 0 β) :
    E.leaf s t ∉ D (stopMark c₀.1) := by
  obtain ⟨_,_,v,_⟩ := u
  exact v.miss i

public theorem usesRecord.end_point (u : usesRecord E f F C a c₀ s β) :
    E.leaf s β ∈ frontier (D (stopMark c₀.1)) := by
  obtain ⟨_,_,v,_⟩ := u
  exact v.edge

end MandelbrotArea.Periods.Renorm.Coverage.Surface
