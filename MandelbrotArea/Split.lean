module

public import MandelbrotArea.Continuation
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-!
# Exact separation of the two contributions to the exceptional area
-/

open Filter Set MeasureTheory

namespace MandelbrotArea.Periods
noncomputable section

/-- The open part of M disjoint from the closure of all attracting parameters. -/
@[expose] public def hidden := interior M \ closure (⋃ q, test q)

public lemma hidden_open : IsOpen hidden := isOpen_interior.sdiff isClosed_closure

public lemma hidden_eq : hidden = interior exceptional := by
  apply Subset.antisymm
  · apply interior_maximal _ hidden_open
    exact fun _ h ↦ ⟨interior_subset h.1, fun ht ↦ h.2 (subset_closure ht)⟩
  · intro c hc
    refine ⟨interior_mono (show exceptional ⊆ M from sdiff_subset) hc, ?_⟩
    rw [mem_closure_iff]
    exact fun h ↦ by
      obtain ⟨_,hi,ht⟩ := h _ isOpen_interior hc
      exact (interior_subset hi).2 ht

/-- Up to a null set, every exceptional parameter is on the boundary of
M or in an open set of exceptional parameters. -/
public theorem split_ae : exceptional =ᵐ[volume] frontier M ∪ interior exceptional := by
  rw [← hidden_eq, eventuallyEqSet_iff]
  filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_residual] with c hc
  constructor
  · intro he
    by_cases hi : c ∈ interior M
    · exact Or.inr ⟨hi, interior_separation (hc.mp he) hi⟩
    · exact Or.inl ⟨subset_closure he.1, hi⟩
  · exact fun h ↦ h.elim (fun hb ↦ frontier_subset hb)
      (fun hi ↦ interior_subset (hidden_eq ▸ hi))

public theorem exceptional_split :
    volume exceptional = volume (frontier M) + volume (interior exceptional) := by
  rw [measure_congr split_ae]
  apply measure_union _ isOpen_interior.measurableSet
  exact disjoint_left.mpr fun _ hb hi ↦
    hb.2 (interior_mono (show exceptional ⊆ M from sdiff_subset) hi)

/-- A necessary and sufficient pair of geometric conditions. No
nonvanishing hypothesis or conjecture appears in the proof. -/
public theorem exceptional_null_iff :
    volume exceptional = 0 ↔
      volume (frontier M) = 0 ∧ interior M ⊆ closure (⋃ q, test q) := by
  rw [exceptional_split, ← hidden_eq, add_eq_zero, ← sdiff_eq_empty]
  refine and_congr_right fun _ ↦ ?_
  change volume hidden = 0 ↔ hidden = ∅
  constructor
  · intro h
    exact Set.not_nonempty_iff_eq_empty.mp (fun ne ↦ (hidden_open.measure_pos volume ne).ne' h)
  · intro h
    rw [h, measure_empty]

/-- The total attracting area computed entirely inside the interior
of M, with the exact correction for open exceptional regions. -/
public theorem interior_sum :
    (∑' q, volume.real (layer q)) = volume.real (interior M) - volume.real hidden := by
  have h : volume.real exceptional = volume.real (frontier M) + volume.real hidden := by
    rw [hidden_eq, measureReal_def, exceptional_split, ENNReal.toReal_add
      (measure_ne_top_of_subset (frontier_subset.trans sdiff_subset) Interior.finite_M)
      (measure_ne_top_of_subset (interior_subset.trans
        (show exceptional ⊆ M from sdiff_subset)) Interior.finite_M)]
    rfl
  have e : volume.real (frontier M) = volume.real M - volume.real (interior M) := by
    have closed : IsClosed M := M_eq_multibrot ▸ isCompact_multibrot.isClosed
    rw [frontier, closed.closure_eq,
      measureReal_sdiff interior_subset isOpen_interior.measurableSet Interior.finite_M]
  rw [period_sum.tsum_eq]
  linarith

end
end MandelbrotArea.Periods
