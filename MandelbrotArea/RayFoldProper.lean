module

public import MandelbrotArea.RayFoldBasic
import MandelbrotArea.RayFoldCoords
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Tactic.Linarith

/-!
# Properness of a tapered strip with the initial row attached
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M O : Set ℂ} {L : ℝ} {α : C(ℝ,ℂ)} {w : ℝ → ℝ} {C₀ : ℝ × ℝ → ℂ}

private lemma proper_rows {R : Row L → ℂ} (c : Continuous R)
    (tail : ∀ A : ℝ, ∃ b < L, ∀ z : Row L, b < z.1.val → A < ‖R z‖) :
    IsProperMap R := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨c, ?_⟩
  intro K k
  obtain ⟨A, bound⟩ := k.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨b, hb, out⟩ := tail A
  have front : IsCompact ((Subtype.val : Ico (0:ℝ) L → ℝ) ⁻¹' Icc 0 b) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc
      fun y hy ↦ ⟨⟨y, hy.1, hy.2.trans_lt hb⟩, rfl⟩
  refine (front.prod (isCompact_univ (X := I))).of_isClosed_subset (k.isClosed.preimage c) ?_
  intro z hz
  exact ⟨⟨z.1.property.1, le_of_not_gt fun q ↦ (out z q).not_ge (bound _ hz)⟩, mem_univ _⟩

/-- The width bound at the escaping end forces every compact preimage
into a closed rectangle strictly short of that end. -/
public theorem Taper.proper (h : Taper C₀ L O w) (k : RayChart M α L C₀) :
    IsProperMap (C₀ ∘ rowPos (L := L) w) := by
  apply proper_rows (continuousOn_univ.mp
    (k.cont.comp h.coord_cont.continuousOn h.coords_into))
  intro A
  obtain ⟨δ, d, far⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
    (k.escape.eventually_gt_atTop A)
  refine ⟨max 0 (L-δ), max_lt k.pos (sub_lt_self _ d), ?_⟩
  intro z hz
  obtain ⟨p, q⟩ := max_lt_iff.mp hz
  have close : L - z.1.val < δ := by linarith only [q]
  refine far ⟨mem_ball.mpr ?_, h.inside_band z p⟩
  rw [Prod.dist_eq, max_lt_iff]
  constructor
  · change dist z.1.val L < δ
    rwa [Real.dist_eq, abs_of_neg (sub_neg.mpr z.1.property.2), neg_sub]
  · change dist (rowPos w z).2 0 < δ
    rw [Real.dist_eq, sub_zero]
    exact ((h.bound z).trans (h.tail _ ⟨p, z.1.property.2⟩)).trans_lt close

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
