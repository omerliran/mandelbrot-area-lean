module

public import MandelbrotArea.CoreCutoffBasic

/-!
# Smooth separation with constant neighborhoods
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {N T : Set ℂ}

/-- Separate two closed sets by open neighborhoods with disjoint closures.
Prescribing the values on the closures makes the cutoff locally constant
at every point of either original set. -/
public theorem smooth_separate (a : IsClosed N) (b : IsClosed T) (d : Disjoint N T) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ 1 χ ∧ (∀ z ∈ N, ∀ᶠ w in 𝓝 z, χ w = 0) ∧
      ∀ z ∈ T, ∀ᶠ w in 𝓝 z, χ w = 1 := by
  obtain ⟨U,o,i,h⟩ := normal_exists_closure_subset a b.isOpen_compl d.subset_compl_right
  obtain ⟨V,p,j,k⟩ := normal_exists_closure_subset b isClosed_closure.isOpen_compl
    (subset_compl_comm.mp h)
  obtain ⟨χ,c,_,zero,one⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed
    (n := 1) isClosed_closure isClosed_closure (subset_compl_iff_disjoint_left.mp k)
  refine ⟨χ,c,?_,?_⟩
  · intro z m
    exact (o.eventually_mem (i m)).mono fun w l ↦ (zero w).mp (subset_closure l)
  intro z m
  exact (p.eventually_mem (j m)).mono fun w l ↦ (one w).mp (subset_closure l)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
