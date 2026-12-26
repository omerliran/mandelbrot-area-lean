module

public import MandelbrotArea.LaneDeformBasic

/-!
# Avoidance and containment for a retained family of verticals
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {Z T : Set ℂ}

public theorem Passage.physical_clear (E : Passage S) (n : Disjoint E.floorSet Z)
    (b : Z ⊆ T) : Disjoint (E.physical (E.trimmed T)) Z := by
  apply disjoint_left.mpr
  rintro _ ⟨z,h,rfl⟩ i
  have e : E.leaf z.re z.im = E.start.chart z :=
    congrArg E.start.chart (Complex.ext (xy_re _) (xy_im _))
  rcases h.2 with t | u
  · rw [t] at e
    exact disjoint_left.mp n ⟨z.re,h.1.2,e⟩ i
  · exact u.2 _ h.1.1 (e.symm ▸ b i)

public theorem Passage.physical_sub (E : Passage S) (J : Set ℝ) :
    E.physical J ⊆ E.start.chart '' E.box :=
  image_mono (E.retained_sub J)

public theorem Passage.physical_patch (E : Passage S) (J : Set ℝ)
    (j : J ⊆ E.middle) :
    E.start.chart '' (xy '' (J ×ˢ Ioo (0:ℝ) 1)) ⊆ E.physical J := by
  apply image_mono
  rintro _ ⟨⟨s,t⟩,⟨h,u⟩,rfl⟩
  exact retained_leaf (Ioo_subset_Icc_self (j h)) h (Ioo_subset_Icc_self u)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
