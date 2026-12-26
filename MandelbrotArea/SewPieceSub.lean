module

public import MandelbrotArea.SewPieceBasic

/-!
# Subintervals with marked contacts after filling
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {K M : Set ℂ} {D : ℂ → Set ℂ} {L : ℝ → ℂ}
  {a b y z : ℂ} {α β α₁ β₁ τ : ℝ}

public theorem CutPiece.part (d : CutPiece K M D L α β a b)
    (l : α ≤ α₁) (m : α₁ ≤ β₁) (r : β₁ ≤ β)
    (h : DiskHit M D L α₁ y) (w : DiskHit M D L β₁ z) :
    CutPiece K M D L α₁ β₁ y z :=
  ⟨h, w, m, fun s t => d.miss s (Icc_subset_Icc l r t)⟩

public theorem DiskHit.enlarge (d : DiskHit K D L α a) (e : K ⊆ M) : DiskHit M D L α a :=
  ⟨d.time, e d.mark, d.point⟩

public theorem DiskGap.cutPiece (g : DiskGap K D L α β a b) (e : K ⊆ M)
    (miss : ∀ s ∈ Icc α β, L s ∉ K) : CutPiece K M D L α β a b :=
  ⟨g.left.enlarge e, g.right.enlarge e, g.lt.le, miss⟩

public theorem DiskGap.forgotten (g : DiskGap K D L α β a b)
    (t : τ ∈ Ioo α β) (w : DiskHit M D L τ y) : y ∉ K :=
  fun m => g.clear τ t y m w.point

end MandelbrotArea.Periods.Renorm.Coverage.Surface
