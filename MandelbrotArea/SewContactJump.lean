module

public import MandelbrotArea.SewContactBasic

/-!
# Contracting a gap of a connector after filling its mark
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a : ℂ} {K M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β s₁ s₂ : ℝ}
  {f : DiskFrames N D χ} {p : M ⊆ N} {cL : ContinuousOn L (Icc 0 1)}

public theorem Connector.contract_gap (u : Connector f p cL α β a)
    (k : M.Finite) (i : K ⊆ M) (na : a ∉ K)
    (v : α ≤ s₁) (w : s₂ ≤ β) (g : DiskGap M D L s₁ s₂ a a)
    (h : CutPiece K M D L s₁ s₂ a a) :
    Same K (h.path cL f p i) (ContinuousMap.const I a) := by
  have layer := f.layer.mono p
  obtain ⟨_, _, collar⟩ := layer.collar k u.left.mark
  rw [h.at_gap g p]
  exact collar.contract layer i na u.left.mark (u.peripheral v w g) g.path_zero

end MandelbrotArea.Periods.Renorm.Coverage.Surface
