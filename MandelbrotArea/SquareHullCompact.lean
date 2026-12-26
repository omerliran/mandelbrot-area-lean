module

public import MandelbrotArea.SquareHullBasic

/-!
# Compactness of the component over a compact planar set
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open Visits.Rescaling.Span

variable {H : Set ℂ}

public theorem rootPart_compact (a : ℂ) (k : IsCompact H) :
    IsCompact (rootPart a H) := by
  have pre : IsCompact ((quad a) ⁻¹' H) := by
    obtain ⟨R,h⟩ := k.isBounded.subset_closedBall 0
    have c : Continuous (quad a) := by unfold quad; fun_prop
    refine (isCompact_closedBall (0 : ℂ) (Real.sqrt (R + ‖a‖))).of_isClosed_subset
      (k.isClosed.preimage c) ?_
    intro z hz
    have b := norm_sub_le (quad a z) a
    rw [quad, add_sub_cancel_right, norm_pow] at b
    exact mem_closedBall_zero_iff.mpr (Real.le_sqrt_of_sq_le
      (b.trans (add_le_add_left (mem_closedBall_zero_iff.mp (h hz)) _)))
  by_cases v : 0 ∈ (quad a) ⁻¹' H
  · rw [rootPart, connectedComponentIn_eq_image v]
    let _ : CompactSpace ((quad a) ⁻¹' H) := isCompact_iff_compactSpace.mp pre
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  rw [rootPart, connectedComponentIn_eq_empty v]
  exact isCompact_empty

end MandelbrotArea.Periods.Renorm.Coverage.Surface
