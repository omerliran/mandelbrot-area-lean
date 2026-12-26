module

public import MandelbrotArea.PrimaryLiftMarked
import MandelbrotArea.PrimaryMotionProjection
import MandelbrotArea.PrimaryLiftLabel
import MandelbrotArea.PrimaryLiftSame

/-!
# Independence of the push in the initial central disk
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {c : ℂ} {s : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {P Q : ℂ ≃ₜ ℂ} {η : C(I,ℂ)}

/-- Changing the push of the last critical value preserves the marked
class of the projection. The quotient fixes the unique central label. -/
public lemma Tower.change_push (h : Tower b m c ψ φ s G)
    (a : Push m c (interior (piece m c ψ φ s G 0 0)) P)
    (d : Push m c (interior (piece m c ψ φ s G 0 0)) Q)
    (g : Horizontal (labels m c) (projectPath c P η)) :
    Same (labels m c) (projectPath c P η) (projectPath c Q η) := by
  obtain ⟨χ,b₀,o⟩ := h.center_chart
  exact push_projection b₀ o (fun _ y t => h.avoids y (interior_subset t)) a d g

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
