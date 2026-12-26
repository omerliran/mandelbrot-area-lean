module

public import MandelbrotArea.RayFoldBasic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.OrderClosed

/-!
# Choosing the transverse width of a marked strip

Use an open set of coordinates where the chart takes values in the
given neighborhood. Half the distance to its complement and the far
endpoint controls each transverse interval. Capping by the longitudinal
coordinate makes the width exact near the initial point.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M O : Set ℂ} {L : ℝ} {α : C(ℝ,ℂ)} {C₀ : ℝ × ℝ → ℂ}

public theorem RayChart.taper (h : RayChart M α L C₀)
    (o : IsOpen O) (p : α '' Ici 0 ⊆ O) : ∃ w, Taper C₀ L O w := by
  obtain ⟨K,k,eq⟩ := continuousOn_iff_isClosed.mp h.cont Oᶜ o.isClosed_compl
  have bad (y) (u : y ∈ insert (0,0) (band L)) : y ∈ K ↔ C₀ y ∉ O := by
    simpa only [mem_inter_iff,u,and_true,mem_preimage,mem_compl_iff] using (Set.ext_iff.mp eq y).symm
  have center (s : ℝ) (hs : s ∈ Ico 0 L) : (s,0) ∉ K := by
    rcases hs.1.eq_or_lt with rfl|q
    · rw [bad _ (mem_insert _ _),h.start]
      exact not_not.mpr (p ⟨0,le_rfl,rfl⟩)
    have inside : (s,0) ∈ band L := ⟨⟨q,hs.2⟩,neg_lt_zero.mpr h.pos,h.pos⟩
    obtain ⟨θ,_,_,r,line⟩ := h.line
    obtain ⟨t,a,e⟩ := (show s ∈ θ '' Ioi 0 from r.symm ▸ (show s ∈ Ioo 0 L from ⟨q,hs.2⟩))
    rw [bad _ (mem_insert_of_mem _ inside),← e,line t a]
    exact not_not.mpr (p ⟨t,(show 0 < t from a).le,rfl⟩)
  let B := K ∪ {(L,(0:ℝ))}
  have tip : (L,0) ∈ B := Or.inr rfl
  let d := fun s : ℝ => infDist (s,0) B
  have c : Continuous d := (continuous_infDist_pt B).comp (continuous_id.prodMk continuous_const)
  have pos (s : ℝ) (hs : s ∈ Ico 0 L) : 0 < d s := by
    refine ((k.union isClosed_singleton).notMem_iff_infDist_pos ⟨_,tip⟩).mp ?_
    rintro (q|q)
    · exact center s hs q
    exact hs.2.ne (congrArg Prod.fst q)
  have zero := half_pos (pos 0 ⟨le_rfl,h.pos⟩)
  let w := fun s => min s (d s / 2)
  have small (s : ℝ) (hs : s ∈ Ioo 0 L) : w s < d s :=
    (min_le_right _ _).trans_lt (half_lt_self (pos s ⟨hs.1.le,hs.2⟩))
  refine ⟨w,continuous_id.min (c.div_const 2),min_eq_left zero.le,?_,
    fun _ _ => min_le_left _ _,?_,?_,?_⟩
  · exact fun s hs => lt_min hs.1 (half_pos (pos s ⟨hs.1.le,hs.2⟩))
  · intro s hs
    have bound : d s ≤ dist (s,0) (L,(0:ℝ)) := infDist_le_dist_of_mem tip
    rw [dist_comm] at bound
    refine (small s hs).le.trans ?_
    simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hs.2),
      max_eq_left (sub_nonneg.mpr hs.2.le)] using bound
  · filter_upwards [tendsto_id.eventually_lt ((c.div_const 2).tendsto 0) zero] with s hs
    exact min_eq_left hs.le
  intro s hs v hv
  have u : (s,v) ∈ band L :=
    ⟨hs,abs_lt.mp ((hv.trans (min_le_left _ _)).trans_lt hs.2)⟩
  have e : dist (s,(0:ℝ)) (s,v) = |v| := by simp [Prod.dist_eq,Real.dist_eq]
  have out : (s,v) ∉ B := notMem_of_dist_lt_infDist (e.trans_lt (hv.trans_lt (small s hs)))
  exact by_contra fun n => out (Or.inl ((bad _ (mem_insert_of_mem _ u)).mpr n))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
