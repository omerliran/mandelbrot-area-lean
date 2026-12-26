module

public import MandelbrotArea.DiskRimBasic

/-!
# Agreement of raw and pushed iterates up to the retained rims
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x z : ℂ} {P : ℂ ≃ₜ ℂ} {m n h j k : ℕ} {ψ φ : ℂ → ℂ}
  {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {D : ℂ → Set ℂ}

public theorem Layered.agree_off (l : Layered m x P ψ φ s G k h D)
    (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (v : h ≤ 8*(m+1)) (p : j ≤ h) (u : z ∉ interior (keptDisks m x P j D)) :
    (P ∘ quad x)^[j] z = (quad x)^[j] z ∧
      (quad x)^[j] z ∉ interior (holes m x ψ φ s G k (h-j)) := by
  have off : (quad x)^[j] z ∉ interior (holes m x ψ φ s G k (h-j)) := by
    rw [← l.kept_preimage (Or.inl rfl) p] at u
    exact fun hz => u (preimage_interior_subset_interior_preimage (raw_cont x j) hz)
  have depth : h-j+j ≤ 8*(m+1) := (Nat.sub_add_cancel p).trans_le v
  exact ⟨(d.agree depth).2.2 off, off⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
