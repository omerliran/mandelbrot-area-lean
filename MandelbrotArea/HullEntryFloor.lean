module

public import MandelbrotArea.HullEntryBasic

/-!
# The full lower edge and retained verticals of a recovered lane
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {J : Set ℝ} {s : ℝ}
  {x : ℂ} {F G P : ℂ → ℂ} {n : ℕ}

public theorem Recovered.foot_cont (h : Recovered x n P (E.physical J) G F) :
    ContinuousOn (E.foot G) E.baseInterval := by
  have c : Continuous (fun r : ℝ => xy (r,0)) := by
    rw [xy_eq]
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id'.prodMk continuous_const)
  exact h.box_cont.comp c.continuousOn (fun _ m => Passage.retained_floor m J)

public theorem Recovered.foot_inj (h : Recovered x n P (E.physical J) G F) :
    InjOn (E.foot G) E.baseInterval := by
  intro s hs r hr eq
  have inc (u : ℝ) (m : u ∈ E.baseInterval) : E.leaf u 0 ∈ E.physical J :=
    E.floor_physical J ⟨u,m,rfl⟩
  have zero := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  exact (Passage.leaf_joint hs hr zero zero (h.inj (inc s hs) (inc r hr) eq)).1

public theorem Recovered.foot_into (h : Recovered x n P (E.physical J) G F) :
    MapsTo (E.foot G) E.baseInterval disk :=
  fun s hs => h.lift.into (E.floor_physical J ⟨s,hs,rfl⟩)

public theorem Recovered.rise_cont (h : Recovered x n P (E.physical J) G F)
    (b : s ∈ E.baseInterval) (j : s ∈ J) :
    ContinuousOn (E.rise G s) (Icc 0 1) :=
  h.lift.cont.comp (Passage.leaf_cont b) (Passage.leaf_physical b j)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
