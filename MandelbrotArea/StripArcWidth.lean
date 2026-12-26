module

public import MandelbrotArea.StripArcBasic

/-!
# Realizing every displacement below the strip width
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {i : Idx} {δ : ℝ}
  {Q : ℂ → ℂ} {η : C(I,ℂ)} {φ : I → ℂ}

public theorem StripArc.displaced (h : StripArc S i Q η φ) (u : HighDeparture φ)
    (p : 0 < δ) (e : δ < 1) :
    ∃ s ∈ Ioo (0:I) 1, ∃ t ∈ Ioo (0:I) 1, δ < dist (φ s) (φ t) := by
  obtain ⟨a,l,r⟩ := exists_between e
  have b : (0:I) < 1 := show (0:ℝ) < 1 from p.trans e
  have : (𝓝[>] (0:I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,b⟩
  have : (𝓝[<] (1:I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,b⟩
  obtain ⟨s,m,j⟩ := ((u a r).and (eventually_mem_set.mpr (Ioo_mem_nhdsGT b))).exists
  obtain ⟨t,n,k⟩ := ((h.finish (a-δ) (sub_pos.mpr l)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT b))).exists
  refine ⟨s,j,t,k,?_⟩
  rw [dist_eq_norm]
  apply lt_of_lt_of_le _ (Complex.abs_im_le_norm _)
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [Complex.sub_im]
  linarith only [m,n.2]

public theorem StripArc.crosses (h : StripArc S i Q η φ) (u : HighDeparture φ)
    (p : 0 < δ) (e : δ < 1) :
    ∃ s ∈ Ioo (0:I) 1, ∃ t ∈ Ioo (0:I) 1, dist (φ s) (φ t) = δ := by
  obtain ⟨s,m,t,n,r⟩ := h.displaced u p e
  have c : ContinuousOn (fun v => dist (φ s) (φ v)) (Ioo 0 1) := by
    simp only [dist_eq_norm]
    exact (continuousOn_const.sub h.cont).norm
  refine ⟨s,m,isPreconnected_Ioo.intermediate_value m n c ?_⟩
  exact ⟨by simpa using p.le,r.le⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
