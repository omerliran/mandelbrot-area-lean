module

public import MandelbrotArea.DiskLayerBasic

/-!
# Choosing inverse disk pairs with the specified primary signs
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m n h k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {D : ℂ → Set ℂ} {M : Set ℂ}

/-- Choose one pair over each parent mark. On a primary predecessor,
the chosen center and therefore the sign are prescribed. -/
public theorem select_pairs (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (p : h+1 ≤ 8*(m+1))
    (r : labels m x ⊆ M) (l : DiskLayer M D) (v : HasPrimaries m x ψ φ s G k h D) :
    ∃ (J : ℂ → Set ℂ) (u : ℂ → ℂ),
      (∀ b ∈ M, DiskPair x P (D b) b (J b) (u b)) ∧
      HasPrimaries m x ψ φ s G k (h+1) (signedLayer x P J u) := by
  choose! J u pairs primary using fun b (hb : b ∈ M) =>
    disk_pair_exists d p (l.pointed b hb)
      (fun i hi e => (congrArg D e).trans (v i hi))
      (fun i hi ne => by
        rw [← v i hi]
        exact l.apart b hb _ (r ⟨i,hi,rfl⟩) ne)
  refine ⟨J,u,pairs,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := primary _ (r (d.cycle.maps ⟨i,hi,rfl⟩)) i hi rfl
  rw [signedLayer,signDisk,ite_eq_left a.symm,b]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
