module

public import MandelbrotArea.HullArcBasic

/-!
# Cutting an injective arc at two times
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open Visits.Rescaling.Span

variable {D : Set ℂ} {a b α β : ℝ} {L : ℝ → ℂ}

public theorem aroundArc_union (D : Set ℂ) (L : ℝ → ℂ) (l : a ≤ α) (m : α ≤ β)
    (r : β ≤ b) :
    L '' Icc α β ∪ aroundArc D L a α β b = D ∪ L '' Icc a b := by
  rw [aroundArc, ← Icc_union_Icc_eq_Icc (l.trans m) r, ← Icc_union_Icc_eq_Icc l m,
    image_union, image_union]
  ac_rfl

public theorem aroundArc_inter (i : InjOn L (Icc a b))
    (l : a ≤ α) (m : α ≤ β) (r : β ≤ b) (d : Disjoint (L '' Icc α β) D) :
    L '' Icc α β ∩ aroundArc D L a α β b = {L α,L β} := by
  have mid := Icc_subset_Icc l r
  have left : Icc a α ⊆ Icc a b := Icc_subset_Icc le_rfl (m.trans r)
  have right : Icc β b ⊆ Icc a b := Icc_subset_Icc (l.trans m) le_rfl
  rw [aroundArc, inter_union_distrib_left, inter_union_distrib_left,
    disjoint_iff_inter_eq_empty.mp d, empty_union, ← i.image_inter mid left,
    ← i.image_inter mid right, inter_comm (Icc α β) (Icc a α),
    Icc_inter_Icc_eq_singleton l m, Icc_inter_Icc_eq_singleton m r,
    image_singleton, image_singleton, singleton_union]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
