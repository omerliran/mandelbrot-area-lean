module

public import MandelbrotArea.DiskLayerBasic

/-!
# Disjointness of the signed preimage disks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {D J : ℂ → Set ℂ} {u : ℂ → ℂ} {M : Set ℂ}

public theorem DiskLayer.signs (r : DiskLayer M D)
    (t : ∀ b ∈ M, DiskPair x P (D b) b (J b) (u b)) :
    DiskLayer ((P ∘ quad x) ⁻¹' M) (signedLayer x P J u) := by
  have lift (a : ℂ) (m : (P ∘ quad x) a ∈ M) :
      DiskPair x P (D ((P ∘ quad x) a)) ((P ∘ quad x) a) (signedLayer x P J u a) a :=
    (t _ m).choose rfl
  refine ⟨fun a m ↦ (lift a m).chart, ?_⟩
  intro a ma b mb ne
  refine disjoint_left.mpr fun z ha hb ↦ ?_
  have e : (P ∘ quad x) b = (P ∘ quad x) a := by
    apply r.unique (z := quad x z) mb ma
    · rw [← (lift b mb).onto]
      exact mem_image_of_mem _ hb
    · rw [← (lift a ma).onto]
      exact mem_image_of_mem _ ha
  rw [signedLayer,e] at hb
  exact disjoint_left.mp ((t _ ma).distinct rfl e ne) ha hb

end MandelbrotArea.Periods.Renorm.Coverage.Surface
