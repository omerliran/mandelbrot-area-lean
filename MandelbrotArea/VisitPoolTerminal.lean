module

public import MandelbrotArea.VisitPoolBasic

/-!
# A realized record has one terminal component for all its stopped prefixes
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {x : ℂ} {s t : ℝ} {h m n k : ℕ}
  {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {B A : Layout (Fin (m+1))} {Y : ℂ → Finset (List C(I,ℂ))}
  {c₀ : List C(I,ℂ) × Set ℂ}
  [Fintype (Lane A)] {w : SignedLayout A B x P ψ φ s₀ G k} {l₀ : Lane A}

public theorem SignedLayout.record_target
    (v : AtStage B x ψ φ s₀ G k 0) (d₀ : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (z₀ : w.Data l₀ h Y)
    (j₀ : usesRecord l₀.rep w.frames w.roof z₀.choice z₀.start c₀ s t) :
    ∃ T ∈ B.lifted w.proj, ∀ r β,
      usesRecord l₀.rep w.frames w.roof z₀.choice z₀.start c₀ r β →
        FirstOn l₀.rep z₀.forward (l₀.rep.trimmed (roofExceptions w.roof)) T r β := by
  have match₀ := w.disk_match v d₀
  have label := (w.labels _ j₀.mark).2
  refine ⟨islandAt w.proj (B.island (w.label (stopMark c₀.1))) (z₀.forward (l₀.rep.leaf s t)),
    (j₀.first_component z₀.lift match₀ label).1, ?_⟩
  intro r β j
  rw [z₀.terminal c₀ s r t β j₀ j]
  exact (j.first_component z₀.lift match₀ label).2

end MandelbrotArea.Periods.Renorm.Coverage.Surface
