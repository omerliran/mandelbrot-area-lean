module

public import MandelbrotArea.VerticalGapBasic

/-!
# Identifying the stage islands with the primary disks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m h q : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {D : ℂ → Set ℂ}
  {T : Layout (Fin (m+1))} {ψ φ : ℂ → ℂ} {s : ℝ} {G : ℕ → ℂ → ℂ}

public theorem Layered.at_disks
    (w : Layered m x P ψ φ s G q h D)
    (y : AtStage T x ψ φ s G q h)
    (c : ∀ i, T.chart i 0 = (quad x)^[i.val] 0) :
    T.AtDisks (markSet m x P 0) D := by
  refine ⟨AtStage.marks_eq c, ?_⟩
  intro i
  rw [c i, w.primary i.val (Nat.le_of_lt_succ i.isLt), y.2 i]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
