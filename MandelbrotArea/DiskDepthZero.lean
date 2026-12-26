module

public import MandelbrotArea.DiskDepthBasic

/-!
# Disk cuts and multiplicities for the identity iterate
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {m h k : ℕ} {ψ φ : ℂ → ℂ} {s : ℝ} {G : ℕ → ℂ → ℂ}
  {D : ℂ → Set ℂ}

public theorem HasPrimaries.zero_cut (v : HasPrimaries m x ψ φ s G k h D)
    (P : ℂ ≃ₜ ℂ) (T : ℂ → ℂ) : PullCut m x P ψ φ s G k h D T 0 := by
  intro i hi z
  simp [v i hi]

public theorem zero_count (m : ℕ) (x : ℂ) (P : ℂ ≃ₜ ℂ) (h : ℕ) (D : ℂ → Set ℂ) :
    PullCount m x P h D 0 := by
  intro a _ U f
  have sub : D a ∩ ((quad x)^[0] ⁻¹' U) ⊆ U := fun _ t ↦ t.2
  refine ⟨f.subset sub, ?_⟩
  simpa [criticalTimes] using ncard_le_ncard sub f

end MandelbrotArea.Periods.Renorm.Coverage.Surface
