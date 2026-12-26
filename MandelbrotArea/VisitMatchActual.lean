module

public import MandelbrotArea.VisitMatchBasic

/-!
# Matching the physical disks of a signed layout
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A : Layout Idx} {E : Passage A}
  {M W : Set ℂ} {D : ℂ → Set ℂ} {x a : ℂ} {s t : ℝ}
  {χ C : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {R : ∀ a ∈ M, DiskRoof (D a) W} {c₀ : List C(I,ℂ) × Set ℂ}

public theorem SignedLayout.disk_match {m k j : ℕ}
    {S T : Layout (Fin (m+1))} [Fintype (Lane S)]
    {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {Z : ℕ → ℂ → ℂ} {b₀ : Sizes} {L : ℂ ≃ₜ ℂ}
    (w : SignedLayout S T x L ψ φ s₀ Z k)
    (g : AtStage T x ψ φ s₀ Z k 0)
    (d : MarkedBlock δ b₀ m j x ψ φ s₀ Z k L) :
    DiskMatch T x (8*(m+1)) (markSet m x L (8*(m+1))) w.disks :=
  ⟨w.frames.layer, (d.cycle.count d.pos _).1, w.layer.final_exterior g,
    fun a h ↦ ⟨w.label a, (w.labels a h).2⟩⟩

public theorem usesRecord.good (j : usesRecord E f R C a c₀ s t) :
    s ∈ E.trimmed (roofExceptions R) := by
  obtain ⟨h, _⟩ := j
  exact h

end MandelbrotArea.Periods.Renorm.Coverage.Surface
