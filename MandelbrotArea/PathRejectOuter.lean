module

public import MandelbrotArea.PathRejectBasic

/-!
# Outer transverse mass of leaves satisfying a predicate
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {V : ℂ → ℝ} {r : ℝ} {n : ℕ}

/-- Sum the outer measures of the selected transverse coordinates.
No measurability of the predicate is required. -/
@[expose] public def Layout.transverse (S : Layout Idx) [Fintype (Lane S)]
    (U : (ℝ → ℂ) → Prop) :=
  ∑ l : Lane S, volume.real {s ∈ l.rep.middle | U (l.rep.leaf s)}

public theorem Layout.test_transverse (S : Layout Idx) [Fintype (Lane S)] {U : (ℝ → ℂ) → Prop}
    (c : StripCost V r) (h : ∀ L, U L → TestCount V L n) :
    S.transverse U * (n:ℝ)^2 ≤ r :=
  Lane.test_mass S c (fun l => {s ∈ l.rep.middle | U (l.rep.leaf s)})
    (fun _ _ p => p.1) (fun _ _ p => h _ p.2)

public theorem Layout.transverse_or (S : Layout Idx) [Fintype (Lane S)]
    (U V : (ℝ → ℂ) → Prop) :
    S.transverse (fun L => U L ∨ V L) ≤ S.transverse U + S.transverse V := by
  unfold transverse
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  simp_rw [and_or_left]
  exact measureReal_union_le _ _

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
