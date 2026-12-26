module

public import MandelbrotArea.BoxCodeBasic

/-!
# A framed diagram at the marked base stage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m n k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {B : Layout (Fin (m+1))}

public theorem marked_diagram
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (t : AtStage B x ψ φ s G k 0)
    (c : ∀ i, B.chart i 0 = (quad x)^[i.val] 0) :
    ∃ (K : Set ℂ) (a : ℝ), labels m x ⊆ K ∧ (a : ℂ) ∉ K ∧
      Framed (invertAt a '' labels m x) (invertAt a '' K) ∧
      Depicts (labels m x) K (B.carried univ) := by
  rw [← AtStage.marks_eq c]
  exact Layout.base_diagram (t.disjoint_islands z)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
