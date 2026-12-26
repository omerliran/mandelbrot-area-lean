module

public import MandelbrotArea.DiskSystemBasic
import MandelbrotArea.ReturnFrameOrbit
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Nested compact layers of a weak return

Pull the closed target subdisk back through the open source. The terminal
mark only needs to lie in the smaller target subdisk. All earlier marks
used in the pullback lie in the open source.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j : ℕ} {x : ℂ} {s : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes}

/-- The first pullback removes the square from the chart radius. -/
public lemma Weak.layer_one (h : Weak b m n x ψ φ) (w : Slice b s) :
    layer m x ψ φ s 1 = ψ '' closedBall 0 s := by
  rw [layer, layer]
  have sub : closedBall (0 : ℂ) s ⊆ disk := closedBall_subset_ball w.outer
  apply Subset.antisymm
  · rintro _ ⟨⟨z, hz, rfl⟩, y, hy, eq⟩
    rw [h.base.equation z hz] at eq
    have e := h.base.target.bij.injOn (w.disk hy) (disk_square hz) eq
    rw [e, mem_closedBall_zero_iff, norm_pow] at hy
    exact ⟨z, mem_closedBall_zero_iff.mpr (by nlinarith [w.pos, norm_nonneg z]), rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨mem_image_of_mem _ (sub hz), z^2, ?_, (h.base.equation z (sub hz)).symm⟩
    rw [mem_closedBall_zero_iff, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz) _

private lemma Weak.layer_zero_inside (h : Weak b m n x ψ φ) (w : Slice b s) :
    φ '' closedBall 0 (b.r^2) ⊆ interior (layer m x ψ φ s 0) := by
  have q : b.r^2 < s^2 := by nlinarith [b.inner, w.inner]
  rw [layer]
  exact (image_mono (closedBall_subset_ball q)).trans
    (interior_maximal (image_mono ball_subset_closedBall)
      (h.base.target.openImage _ isOpen_ball (ball_subset_ball w.small.le)))

public lemma Weak.layer_anti (h : Weak b m n x ψ φ) (w : Slice b s) :
    Antitone (layer m x ψ φ s) := by
  apply antitone_nat_of_succ_le
  intro j
  induction j with
  | zero => exact fun _ hz ↦ interior_subset (h.layer_zero_inside w (h.collar hz.1))
  | succ j ih => exact fun _ hz ↦ ⟨hz.1, ih hz.2⟩

public lemma Weak.layer_target (h : Weak b m n x ψ φ) (w : Slice b s) (j : ℕ) :
    layer m x ψ φ s j ⊆ φ '' disk :=
  (h.layer_anti w (Nat.zero_le j)).trans (image_mono w.disk)

public lemma Weak.layer_compact (h : Weak b m n x ψ φ) (w : Slice b s) (j : ℕ) :
    IsCompact (layer m x ψ φ s j) := by
  induction j with
  | zero =>
    exact (isCompact_closedBall (0 : ℂ) (s^2)).image_of_continuousOn
      (h.base.target.analytic.continuousOn.mono w.disk)
  | succ j ih => exact h.base.lift.proper _ (h.layer_target w j) ih

private lemma Weak.layer_itinerary (h : Weak b m n x ψ φ) (w : Slice b s)
    (early : ∀ t < i+j, (mark m t).eval x ∈ ψ '' disk)
    (last : (mark m (i+j)).eval x ∈ φ '' closedBall 0 (b.r^2)) :
    (mark m i).eval x ∈ interior (layer m x ψ φ s j) := by
  induction j generalizing i with
  | zero => exact h.layer_zero_inside w last
  | succ j ih =>
    rw [show i+(j+1) = i+1+j by omega] at early last
    have step := ih (i := i+1) early last
    rw [mark_next h.base.ne] at step
    rw [layer, mem_interior_iff_mem_nhds]
    exact inter_mem (h.base.lift.open_source.mem_nhds (early i (by omega)))
      ((normalized_analytic m x _ (mem_univ _)).continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp step))

/-- Include the final marked value in the target even when it leaves the source. -/
public lemma Weak.layer_mark (h : Weak b m n x ψ φ) (w : Slice b s) (q : i+j ≤ n) :
    (mark m i).eval x ∈ interior (layer m x ψ φ s j) := by
  have src (t : ℕ) (ht : t < n) : (mark m t).eval x ∈ ψ '' disk :=
    image_mono b.inner_disk (h.early t ht)
  refine h.layer_itinerary w (fun t ht ↦ src t (ht.trans_le q)) ?_
  rcases q.eq_or_lt with e | l
  · rw [e]
    exact h.last
  · exact h.collar (src _ l)

/-- An extended itinerary in the source works beyond the original frame depth. -/
public lemma Weak.layer_mem (h : Weak b m n x ψ φ) (w : Slice b s)
    (l : ∀ t ≤ i+j, (mark m t).eval x ∈ ψ '' disk) :
    (mark m i).eval x ∈ interior (layer m x ψ φ s j) :=
  h.layer_itinerary w (fun t ht ↦ l t ht.le) (h.collar (l _ le_rfl))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
