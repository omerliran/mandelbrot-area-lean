module

public import MandelbrotArea.SweepFrameBasic

/-!
# Each unmarked point of a sweep lies on an arc approaching a mark
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Λ : Type} {M : Set ℂ} (W : Sweep Λ M)

public theorem Sweep.arcs (b : I) (z : ℂ) (h : z ∈ W.trace b) (a : z ∉ M) :
    ∃ E ⊆ W.trace b \ M, IsPreconnected E ∧ z ∈ E ∧ (closure E ∩ M).Nonempty := by
  obtain ⟨l, t, ht, eq⟩ := W.trace_cases h a
  let g (r : I) := W.atPt l (b, r)
  have c : Continuous g := (W.cont l).comp (continuous_const.prodMk continuous_id')
  refine ⟨g '' Ioo 0 1, ?_, isPreconnected_Ioo.image g c.continuousOn,
    ⟨t, ht, eq⟩, g 0, ?_, W.start l b⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨W.trace_mem l b r, W.away l b r hr⟩
  apply mem_closure_image c.continuousAt
  rw [closure_Ioo zero_ne_one]
  exact left_mem_Icc.mpr zero_le_one

end MandelbrotArea.Periods.Renorm.Coverage.Surface
