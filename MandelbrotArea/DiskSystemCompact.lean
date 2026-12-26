module

public import MandelbrotArea.DiskSystemBasic
public import MandelbrotArea.DiskSystemCoords

/-!
# Compactness and separation of the physical disks

The target chart carries each compact layer back into the unit disk by
its continuous inverse. Distinct residues use disjoint open images, so
their closed pieces are disjoint even at different depths.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i l : ℕ} {x : ℂ} {s : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

public lemma Weak.coords_compact (h : Weak b m n x ψ φ) (w : Slice b s) (j : ℕ) :
    IsCompact (coords m x ψ φ s j) := by
  have e := h.base.target.bij.injOn.invFunOn_image
    (show coords m x ψ φ s j ⊆ disk from inter_subset_left)
  rw [h.coords_image w j] at e
  rw [← e]
  exact (h.layer_compact w j).image_of_continuousOn
    (h.base.target.inverse.continuousOn.mono (h.layer_target w j))

public lemma Legs.piece_compact (v : Legs m x ψ φ G) (h : Weak b m n x ψ φ) (w : Slice b s)
    (p : i ≤ m) (j : ℕ) : IsCompact (piece m x ψ φ s G i j) :=
  (h.coords_compact w j).image_of_continuousOn
    ((v.chart i p).analytic.continuousOn.mono inter_subset_left)

public lemma Legs.piece_disjoint (v : Legs m x ψ φ G) (h : Frame m x ψ φ)
    (u : i < l) (p : l ≤ m) (s : ℝ) (j k : ℕ) :
    Disjoint (piece m x ψ φ s G i j) (piece m x ψ φ s G l k) := by
  have a : 0 < l := Nat.zero_le i |>.trans_lt u
  have d : Disjoint (G i '' disk) (G l '' disk) := by
    rw [v.range l a p]
    rcases (Nat.zero_le i).eq_or_lt with rfl | t
    · rw [v.first,image_comp]
      exact (h.outside l a p).symm
    rw [v.range i t (u.le.trans p)]
    exact h.tower i l t u p
  exact d.mono (image_mono inter_subset_left) (image_mono inter_subset_left)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
