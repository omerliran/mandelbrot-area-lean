module

public import MandelbrotArea.SweepFrameBasic

/-!
# The central path lies in the closure of both open halves
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Λ : Type} {M : Set ℂ} {b t : I} (W : Sweep Λ M)

public theorem Sweep.both (l : Λ) (s : b ∈ Ioo (0 : I) 1) (q : t ∈ Ioo (0 : I) 1) :
    W.atPt l (b,t) ∈ closure (W.atPt l '' (Ioo 0 b ×ˢ Ioo 0 1)) ∩
      closure (W.atPt l '' (Ioo b 1 ×ˢ Ioo 0 1)) := by
  constructor <;> apply mem_closure_image (W.cont l).continuousAt
  · rw [closure_prod_eq,closure_Ioo s.1.ne]
    exact ⟨right_mem_Icc.mpr s.1.le,subset_closure q⟩
  · rw [closure_prod_eq,closure_Ioo s.2.ne]
    exact ⟨left_mem_Icc.mpr s.2.le,subset_closure q⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
