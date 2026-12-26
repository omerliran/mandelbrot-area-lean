module

public import MandelbrotArea.DiskSystemLayer
import MandelbrotArea.BoundaryTrailInner
import MandelbrotArea.CommonReturnPull
import MandelbrotArea.ReturnFrameOrbit
import MandelbrotArea.ReturnFrameShrink
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith

/-!
# Strict nesting of the finite return disks

The return is open on the whole plane, so taking the interior commutes
with pulling back a layer inside the open source.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j : ℕ} {x : ℂ} {s : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

public lemma Weak.layer_interior_zero (h : Weak b m n x ψ φ) (w : Slice b s) :
    interior (layer m x ψ φ s 0) = φ '' ball 0 (s^2) := by
  rw [layer]
  apply Subset.antisymm
  · let D := disk ∩ φ ⁻¹' interior (φ '' closedBall 0 (s^2))
    have op : IsOpen D :=
      h.base.target.analytic.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_interior
    have sub : D ⊆ closedBall 0 (s^2) := by
      rintro z ⟨hz, hy⟩
      obtain ⟨y, yb, e⟩ := interior_subset hy
      exact h.base.target.bij.injOn (w.disk yb) hz e ▸ yb
    have inc := interior_maximal sub op
    rw [interior_closedBall'] at inc
    intro y hy
    obtain ⟨z, hz, rfl⟩ := interior_subset hy
    exact ⟨z, inc ⟨w.disk hz, hy⟩, rfl⟩
  · exact interior_maximal (image_mono ball_subset_closedBall)
      (h.base.target.openImage _ isOpen_ball (ball_subset_ball w.small.le))

public lemma Weak.layer_interior_succ (h : Weak b m n x ψ φ) (s : ℝ) (j : ℕ) :
    interior (layer m x ψ φ s (j+1)) =
      (ψ '' disk) ∩ (normalized m x) ⁻¹' interior (layer m x ψ φ s j) := by
  have op : IsOpenMap (normalized m x) := by
    have div : IsOpenMap (fun z : ℂ ↦ z / dyn x m) := by
      simp only [div_eq_mul_inv]
      exact (Homeomorph.mulRight₀ _ (inv_ne_zero h.base.ne)).isOpenMap
    exact (Homeomorph.mulLeft₀ _ h.base.ne).isOpenMap.comp ((iterate_open x (m+1)).comp div)
  have co := continuousOn_univ.mp (normalized_analytic m x).continuousOn
  rw [layer, interior_inter, h.base.lift.open_source.interior_eq,
    op.preimage_interior_eq_interior_preimage co]

/-- Each successive layer lies strictly inside the preceding one. -/
public lemma Weak.layer_next (h : Weak b m n x ψ φ) (w : Slice b s) (j : ℕ) :
    layer m x ψ φ s (j+1) ⊆ interior (layer m x ψ φ s j) := by
  induction j with
  | zero =>
    rw [h.layer_interior_zero w]
    have lt : b.r^2 < s^2 := by nlinarith [b.inner, w.inner]
    exact fun _ hz ↦ image_mono (closedBall_subset_ball lt) (h.collar hz.1)
  | succ j ih =>
    rw [h.layer_interior_succ]
    exact fun _ hz ↦ ⟨hz.1, ih hz.2⟩

/-- The strict inclusion transfers to each physical residue chart. -/
public lemma Legs.piece_next (v : Legs m x ψ φ G) (h : Weak b m n x ψ φ) (w : Slice b s)
    (p : i ≤ m) (j : ℕ) :
    piece m x ψ φ s G i (j+1) ⊆ interior (piece m x ψ φ s G i j) := by
  let D := disk ∩ φ ⁻¹' interior (layer m x ψ φ s j)
  have op : IsOpen D :=
    h.base.target.analytic.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_interior
  have lo : coords m x ψ φ s (j+1) ⊆ D := fun _ hz ↦ ⟨hz.1, h.layer_next w j hz.2⟩
  have hi : D ⊆ coords m x ψ φ s j := inter_subset_inter_right _ (preimage_mono interior_subset)
  exact (image_mono lo).trans (interior_maximal (image_mono hi)
    ((v.chart i p).openImage _ op inter_subset_left))

/-- Until the prescribed depth the critical value belongs to each target in
the successive pullbacks, so all resulting interiors are open disks. -/
public lemma Weak.layer_round (h : Weak b m n x ψ φ) (w : Slice b s) (p : j ≤ n) :
    Round (interior (layer m x ψ φ s j)) := by
  induction j with
  | zero =>
    have pos := pow_pos w.pos 2
    rw [h.layer_interior_zero w, ← shrink_disk φ pos]
    exact ⟨_, shrink_chart h.base.target pos w.small⟩
  | succ j ih =>
    obtain ⟨χ, a⟩ := ih (Nat.le_of_succ_le p)
    have val : normalized m x 0 ∈ interior (layer m x ψ φ s j) := by
      have e := h.layer_mark (i := 1) (j := j) w (by omega)
      simpa only [mark_next h.base.ne, mark_zero, eval_zero] using e
    obtain ⟨g, hg, _⟩ := pull_disk h.normal_degree a (interior_subset.trans (h.layer_target w j))
      ((h.layer_compact w j).isBounded.subset interior_subset) val
    rw [h.layer_interior_succ]
    exact ⟨g, hg⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
