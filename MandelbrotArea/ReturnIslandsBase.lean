module

public import MandelbrotArea.ReturnIslandsBasic

/-!
# The central pool avoids the critical orbit before its first return
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m n k : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ}
  {δ h s : ℝ} {b : Sizes} {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
  {S : Layout (Fin (m+1))}

public theorem AtStage.pool_avoids (v : AtStage S x ψ φ s G k 0)
    (d : MarkedBlock δ b m n x ψ φ s G k P)
    (l : h ≤ 1) : Disjoint (S.pool 0 h) (rawPost x m) := by
  apply disjoint_left.mpr
  rintro z (center | strip) hit
  · obtain ⟨j, ⟨pos, bound⟩, rfl⟩ := mem_rawPost.mp hit
    rw [v.2, Fin.val_zero] at center
    exact disjoint_left.mp (d.hole_disjoint (Nat.zero_le m) bound pos.ne 0 0)
      center (interior_subset (d.mark bound (Nat.zero_le _)))
  · have inside := ((S.strip_in 0).mono_left (band_thin l)).image_subset strip
    exact disjoint_left.mp (v.raw_misses d) inside (rawPost_mono x (by omega) hit)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
