module

public import MandelbrotArea.HullEntryBasic

/-!
# Every positive prefix meets a patch above its foot
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {r s t : ℝ}

public theorem Passage.rise_patch (E : Passage S) (G : ℂ → ℂ)
    (s : ℝ) (p : 0 < r) (u : 0 < t) :
    ((E.rise G s '' Ioc 0 t) ∩
      (G ∘ E.start.chart) '' (ball (xy (s,0)) r ∩ band 1)).Nonempty := by
  have c : Continuous (fun y : ℝ => xy (s,y)) := by
    rw [xy_eq]
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have h : ∀ᶠ y in 𝓝[>] (0:ℝ), xy (s,y) ∈ ball (xy (s,0)) r :=
    c.continuousWithinAt (ball_mem_nhds _ p)
  obtain ⟨y,m,k⟩ := (h.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min u zero_lt_one)))).exists
  obtain ⟨v,w⟩ := lt_min_iff.mp k.2
  refine ⟨_,⟨y,⟨k.1,v.le⟩,rfl⟩,xy (s,y),⟨m,?_⟩,rfl⟩
  exact ⟨k.1.trans_eq (xy_im (s,y)).symm, (xy_im (s,y)).trans_lt w⟩

public theorem Passage.reached_foot (h : s ∈ E.baseInterval) :
    Reached S.region E.start.chart (band 1) (xy (s,0)) := by
  refine from_end (E.box_sub (leaf_box h (left_mem_Icc.mpr zero_le_one))) ?_
  simp [band]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
