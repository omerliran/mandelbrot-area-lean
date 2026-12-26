module

public import MandelbrotArea.PairGeometryBasic

/-!
# A centered stage with the prescribed comparison to the base layout
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m n k u₀ : ℕ} {ψ φ : ℂ → ℂ} {s δ δ₀ ε : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {B : Layout (Fin (m+1))}

public theorem FitsStages.find_stage (fit : FitsStages δ b₀ δ₀ ε)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P) (p : 2 ≤ m)
    (t : AtStage B x ψ φ s G k 0)
    (c : ∀ i, B.chart i 0 = (quad x)^[i.val] 0) (u : u₀ ≤ 8*(m+1)) :
    ∃ S : Layout (Fin (m+1)), AtStage S x ψ φ s G k u₀ ∧
      S.marks = labels m x ∧ ThinEnds B S (fun i => δ₀*S.width i) ε := by
  obtain ⟨S, stage, center⟩ := stage_exists z.block p u
  exact ⟨S, stage, AtStage.marks_eq center, fit z.block p B t c u S stage center⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
