module

public import MandelbrotArea.ShoreChartBasic

/-!
# Real intervals and their endpoint images
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {l r : ℝ}

public theorem bounded_interval {S : Set ℝ} (d : IsConnected S) (o : IsOpen S)
    (a : BddBelow S) (j : BddAbove S) :
    ∃ l r : ℝ, l < r ∧ S = Ioo l r := by
  have sub : S ⊆ Ioo (sInf S) (sSup S) := by
    rw [← interior_Icc]
    exact interior_maximal (subset_Icc_csInf_csSup a j) o
  obtain ⟨x, hx⟩ := d.nonempty
  exact ⟨_, _, (sub hx).1.trans (sub hx).2, Subset.antisymm sub (d.Ioo_csInf_csSup_subset a j)⟩

public theorem closure_interval {f : ℝ → ℂ} (d : Continuous f) (q : l < r) :
    closure (f '' Ioo l r) = f '' Icc l r := by
  refine Subset.antisymm
    (closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image d).isClosed) ?_
  rw [← closure_Ioo q.ne]
  exact d.continuousOn.image_closure

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
