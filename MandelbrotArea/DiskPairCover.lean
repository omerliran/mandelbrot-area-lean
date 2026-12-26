module

public import MandelbrotArea.DiskPairBasic

/-!
# The two signs cover the full quadratic and pushed preimages
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a b : ℂ} {P : ℂ ≃ₜ ℂ} {K Y : Set ℂ}

public theorem DiskPair.preimage (p : DiskPair x P Y b K a) :
    quad x ⁻¹' Y = K ∪ Neg.neg ⁻¹' K := by
  ext z
  rw [mem_preimage, ← p.onto]
  constructor
  · rintro ⟨w, hw, e⟩
    have eq : w^2 = z^2 := add_right_cancel (show w^2+x = z^2+x from e)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with rfl | rfl
    · exact Or.inl hw
    · exact Or.inr hw
  · rintro (hz | hz)
    · exact ⟨z, hz, rfl⟩
    · exact ⟨-z, hz, quad_even x z⟩

public theorem DiskPair.cover (p : DiskPair x P Y b K a) (z : ℂ) :
    quad x z ∈ Y ↔ ∃ w, (P ∘ quad x) w = b ∧ z ∈ signDisk K a w := by
  change z ∈ quad x ⁻¹' Y ↔ _
  rw [p.preimage]
  constructor
  · rintro (hz | hz)
    · exact ⟨a, p.label, by simpa [signDisk] using hz⟩
    · refine ⟨-a, ?_, ?_⟩
      · rw [comp_apply, quad_even]
        exact p.label
      · unfold signDisk
        split
        · next e => rwa [p.central (neg_eq_self.mp e)] at hz
        · exact hz
  · rintro ⟨w, _, hz⟩
    unfold signDisk at hz
    split at hz
    · exact Or.inl hz
    · exact Or.inr hz

public theorem DiskPair.pushed (p : DiskPair x P Y b K a) (z : ℂ) :
    (P ∘ quad x) z ∈ Y ↔ ∃ w, (P ∘ quad x) w = b ∧ z ∈ signDisk K a w := by
  change quad x z ∈ P ⁻¹' Y ↔ _
  rw [p.stable]
  exact p.cover z

end MandelbrotArea.Periods.Renorm.Coverage.Surface
