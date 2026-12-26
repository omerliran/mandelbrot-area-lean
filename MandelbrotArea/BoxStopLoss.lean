module

public import MandelbrotArea.BoxStopBasic

/-!
# Loss from scanning through the last stage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m n k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {B : Layout (Fin (m+1))}
  {θ : ℝ} {Idx : Type} {h₀ : ℕ}

public theorem scan_bound
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (t : AtStage B x ψ φ s G k 0)
    (c : ∀ i, B.chart i 0 = (quad x)^[i.val] 0)
    (width : ∀ i, B.width i ≤ θ) (o : 0 < θ) (r : 0 < h₀)
    (A : Layout Idx) [Fintype (Lane A)] :
    A.transverse (B.scanLoss x P m h₀ θ) ≤
      (m+1 : ℕ) * (cutoffCost (2^8) h₀ + θ/100) :=
  t.scale_loss (j := 8*(m+1)) (N := 8) z (AtStage.marks_eq c)
    (by rw [Nat.zero_add]) le_rfl (t.disjoint_islands z) r o width A

end MandelbrotArea.Periods.Renorm.Coverage.Surface
