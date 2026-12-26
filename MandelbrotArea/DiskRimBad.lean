module

public import MandelbrotArea.DiskRimBasic

/-!
# Branch values and their preimages lie strictly inside retained disks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m n h j k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {D : ℂ → Set ℂ}

public theorem rawPost_inside (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (v : h ≤ 8*(m+1)) (p : j ≤ h) :
    rawPost x j ⊆ interior (holes m x ψ φ s G k (h-j)) := by
  rintro _ ⟨r, ⟨_, t⟩, rfl⟩
  have loc := rawPost_location d (h := h-j) (r := r) (by omega)
  refine interior_mono ?_ loc
  exact fun _ w => mem_iUnion₂.mpr ⟨_, Nat.le_of_lt_succ (Nat.mod_lt r (Nat.succ_pos m)), w⟩

public theorem Layered.bad_inside (l : Layered m x P ψ φ s G k h D)
    (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (v : h ≤ 8*(m+1)) (p : j ≤ h) :
    rawBad x j ⊆ interior (keptDisks m x P j D) := by
  rw [← l.kept_preimage (T := quad x) (.inl rfl) p]
  exact (preimage_mono (rawPost_inside d v p)).trans
    (preimage_interior_subset_interior_preimage (raw_cont x j))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
