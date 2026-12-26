module

public import MandelbrotArea.GapStripBasic

/-!
# Enlarged target disks and the two labels of a physical gap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {a b x : ℂ} {α β : ℝ} {m n k : ℕ}
  {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {B A : Layout (Fin (m+1))} {U : ℂ → ℂ} {R : ℝ} {L : ℝ → ℂ}

public theorem AuxCover.room (h : AuxCover A B x (8*(m+1)) R U)
    (v : AtStage B x ψ φ s₀ G k 0) (d : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (i : Fin (m+1)) :
    ∃ r ε, StripRoom B i (rawPost x (8*(m+1))) R r ε :=
  B.strip_room i (rawPost_finite _ _) (h.islands i) (v.raw_post d i).2.2

public theorem SignedLayout.gap_labels [Fintype (Lane A)] (w : SignedLayout A B x P ψ φ s₀ G k)
    (g : DiskGap (markSet m x P (8*(m+1))) w.disks L α β a b)
    (c : ContinuousOn L (Icc 0 1)) :
    (quad x)^[8*(m+1)] (g.arc c 0) ∈ B.island (w.label a) ∧
    (quad x)^[8*(m+1)] (g.arc c 1) ∈ B.island (w.label b) := by
  rw [g.arc_zero c,g.arc_one c]
  exact ⟨(w.labels a g.left.mark).2 g.left.point,(w.labels b g.right.mark).2 g.right.point⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
