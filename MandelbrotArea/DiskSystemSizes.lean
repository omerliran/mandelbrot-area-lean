module

public import MandelbrotArea.DiskSystemInitial
import MandelbrotArea.SolidDisk
import Mathlib.Tactic.Linarith

/-!
# Bounds for the initial return charts

Compact containment gives a single target subdisk for the closed source.
The resulting strict bounds then apply to every finite orbit prefix.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {c : ℂ} {ψ φ : ℂ → ℂ}

public theorem Frame.full (h : Frame m c ψ φ) (v : ‖c‖ < 4)
    (k : IsCompact (closure (ψ '' disk)))
    (s : closure (ψ '' disk) ⊆ φ '' disk) (d : Bornology.IsBounded (φ '' disk))
    (p : ∀ j, (mark m j).eval c ∈ ψ '' disk) :
    ∃ b, Full b m c ψ φ := by
  obtain ⟨u, hu, h₁, sub⟩ := Envelope.circle h.target k s
  let r := (1+u)/2
  have sq : u ≤ r^2 := by
    unfold r
    nlinarith only [sq_nonneg (1-u)]
  have pos : 0 < r := by unfold r; linarith only [hu]
  have small : r < 1 := by unfold r; linarith only [h₁]
  have a := norm_pos_iff.mpr (h.source.bij.injOn.deriv_ne_zero isOpen_ball
    Charts.center_mem (h.source.analytic _ Charts.center_mem))
  have b := norm_pos_iff.mpr (h.target.bij.injOn.deriv_ne_zero isOpen_ball
    Charts.center_mem (h.target.analytic _ Charts.center_mem))
  obtain ⟨σ, lower, bound⟩ := exists_between (lt_min a b)
  obtain ⟨L, target⟩ := d.closure.subset_ball (0:ℂ)
  have l := pos_of_mem_ball (target (subset_closure (mem_image_of_mem φ Charts.center_mem)))
  have scale := norm_pos_iff.mpr h.ne
  have normalizedBound (z : ℂ) (hz : z ∈ closure (φ '' disk)) : ‖z‖ < L :=
    mem_ball_zero_iff.mp (target hz)
  refine ⟨⟨L, L / ‖dyn c m‖, σ, r, l, div_pos l scale, lower, pos, small⟩,
    ⟨fun _ ↦ ⟨h, v, bound.trans_le (min_le_left _ _), bound.trans_le (min_le_right _ _),
      normalizedBound, ?_, sub.trans (image_mono (ball_subset_ball sq)), fun j _ ↦ p j⟩⟩⟩
  intro z hz
  exact (normalizedBound z hz).trans_eq (div_mul_cancel₀ L scale.ne').symm

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
