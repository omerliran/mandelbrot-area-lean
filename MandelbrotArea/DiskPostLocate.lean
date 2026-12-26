module

public import MandelbrotArea.DiskPostBasic

/-!
# Locating raw critical images in the earlier islands
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m n h k r : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes}

/-- The pushed orbit specifies the island. Openness of the raw iterate
puts the image of the central mark in its interior. -/
public theorem rawPost_location (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (p : h+r ≤ 8*(m+1)) :
    (quad x)^[r] 0 ∈ interior (hole m x ψ φ s G k h (r%(m+1))) := by
  obtain ⟨D,l⟩ := layered_exists d p
  have mark : (0 : ℂ) ∈ markSet m x P (h+r) :=
    labels_subset_markSet d.cycle _ ⟨0, Nat.zero_le m, rfl⟩
  have label : (P ∘ quad x)^[r] 0 = (quad x)^[r%(m+1)] 0 := by
    simpa only [iterate_zero_apply, Nat.zero_add] using d.cycle.iterate_label (Nat.zero_le m) r
  have u := l.mapsTo_hole (.inl rfl) (Nat.le_add_left r h)
    (Nat.le_of_lt_succ (Nat.mod_lt r (Nat.succ_pos m))) label
  rw [Nat.add_sub_cancel] at u
  exact interior_mono u.image_subset ((iterate_open x r).image_interior_subset _
    (mem_image_of_mem _ (l.layer.pointed 0 mark).interior))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
