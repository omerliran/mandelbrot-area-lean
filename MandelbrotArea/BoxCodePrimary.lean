module

public import MandelbrotArea.BoxCodeBasic

/-!
# Primary gaps and endpoint hits for every physical leaf
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m n h k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {S : Layout (Fin (m+1))}

public theorem physical_primary
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (w : Layered m x P ψ φ s G k h D)
    (y : AtStage S x ψ φ s G k h)
    (c : ∀ i, S.chart i 0 = (quad x)^[i.val] 0)
    (d : DiskFrames (markSet m x P h) D χ) (g : L ∈ S.physicalLeaves) :
    PrimaryLeaf d L ∧ ∃ a b, DiskHit (markSet m x P 0) D L 0 a ∧
      DiskHit (markSet m x P 0) D L 1 b := by
  obtain ⟨l, r, hr, rfl⟩ := g
  obtain ⟨a, _, b, _, leaves⟩ := l.rep.primary_leaves z w y c d
  obtain ⟨primary, hits⟩ := leaves r (Ioo_subset_Icc_self hr)
  exact ⟨primary, a, b, hits⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
