module

public import MandelbrotArea.RayFoldBasic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Deforming each side of a row onto the rerouted interval

At half time each side has reached its outer edge, where the two
parametrizations agree. Along the collapsed row both sides have
the same value at every time.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M S O : Set ℂ} {L : ℝ} {R R' : Row L → ℂ}

private def phase (t : I) : I :=
  ⟨1 - |2*t.val - 1|, sub_nonneg.mpr (abs_le.mpr
    ⟨by linarith only [t.2.1],by linarith only [t.2.2]⟩),
    sub_le_self _ (abs_nonneg _)⟩

private lemma phase_zero : phase 0 = 0 := by
  apply Subtype.ext
  norm_num [phase]

private lemma phase_one : phase 1 = 0 := by
  apply Subtype.ext
  norm_num [phase]

private lemma phase_half (t : I) (e : t.val = 1/2) : phase t = 1 := by
  apply Subtype.ext
  norm_num [phase,e]

private def sideRow (e : I) (p : I × Row L) : Row L :=
  (p.2.1,Icc.convexComb p.2.2 e (phase p.1))

private def sideSlide (R R' : Row L → ℂ) (e : I) (p : I × Row L) : ℂ :=
  if p.1.val ≤ 1/2 then R (sideRow e p) else R' (sideRow e p)

private lemma sideSlide_cont (h : Panel M S O L R) (k : Reroute M S O L R R')
    (e : I) (edge : e = 0 ∨ e = 1) : Continuous (sideSlide R R' e) := by
  have c : Continuous phase := by unfold phase; fun_prop
  have row : Continuous (sideRow (L := L) e) :=
    continuous_snd.fst.prodMk (Icc.continuous_convexComb_prod.comp
      (continuous_snd.snd.prodMk (continuous_const.prodMk (c.comp continuous_fst))))
  refine Continuous.if_le (h.proper.continuous.comp row) (k.co.comp row)
    (continuous_subtype_val.comp continuous_fst) continuous_const ?_
  intro p eq
  apply (k.fixed _ _).symm
  simp only [openRows,mem_ofPred_eq,sideRow,phase_half _ eq,Icc.convexComb_one]
  exact fun l ↦ edge.elim l.2.1 l.2.2

private lemma sideSlide_tip (h : Panel M S O L R) (k : Reroute M S O L R R')
    (e : I) (p : I × Row L) (a : p.2.1.val = 0) : sideSlide R R' e p = R p.2 := by
  have f : R' (sideRow e p) = R (sideRow e p) :=
    k.fixed _ (fun l ↦ l.1.ne a.symm)
  rw [sideSlide,f,ite_self]
  exact h.tip _ a _

private lemma sideSlide_free (h : Panel M S O L R) (k : Reroute M S O L R R')
    (e : I) (p : I × Row L) (a : 0 < p.2.1.val) (b : (sideRow e p).2.val ≠ 1/2) :
    sideSlide R R' e p ∉ M ∧ sideSlide R R' e p ∉ S := by
  unfold sideSlide
  split
  · exact ⟨fun l ↦ a.ne ((h.marks _).mp l).symm,fun l ↦ b ((h.middle _).mp l).2⟩
  exact k.free _ a

public theorem Panel.slide (h : Panel M S O L R) (k : Reroute M S O L R R') :
    ∃ H : I × Row L → ℂ, ContinuousOn H {z | R z.2 ∉ S} ∧
      (∀ z, R z ∉ S → H (0,z) = R z) ∧
      (∀ z, R z ∉ S → H (1,z) = R' z) ∧
      (∀ t z, z ∉ openRows L → H (t,z) = R z) ∧
      (∀ t z, 0 < z.1.val → R z ∉ S → H (t,z) ∉ M ∧ H (t,z) ∉ S) ∧
      (∀ t z, R z ∉ S → H (t,z) ∈ O) := by
  let H (p : I × Row L) :=
    if p.2.2.val ≤ 1/2 then sideSlide R R' 0 p else sideSlide R R' 1 p
  refine ⟨H,?_,?_,?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.if_le ((sideSlide_cont h k 0 (.inl rfl)).comp continuous_subtype_val)
      ((sideSlide_cont h k 1 (.inr rfl)).comp continuous_subtype_val)
      (continuous_subtype_val.comp continuous_subtype_val.snd.snd) continuous_const ?_
    intro p eq
    have a : p.val.2.1.val = 0 := le_antisymm
      (le_of_not_gt fun l ↦ p.property ((h.middle _).mpr ⟨l,eq⟩)) p.val.2.1.property.1
    exact (sideSlide_tip h k _ _ a).trans (sideSlide_tip h k _ _ a).symm
  · intro z _
    norm_num [H,sideSlide,sideRow,phase_zero]
  · intro z _
    norm_num [H,sideSlide,sideRow,phase_one]
  · rintro t ⟨s,u⟩ outside
    rcases s.property.1.eq_or_lt with a|a
    · unfold H
      split <;> exact sideSlide_tip h k _ _ a.symm
    have edge : u = 0 ∨ u = 1 := by
      by_contra! y
      exact outside ⟨a,y⟩
    rcases edge with rfl|rfl <;> norm_num [H,sideSlide,sideRow,k.fixed _ outside]
  · intro t z a avoid
    unfold H
    split
    · rename_i l
      apply sideSlide_free h k _ _ a
      have q : z.2.val < 1/2 := lt_of_le_of_ne l fun e ↦ avoid ((h.middle _).mpr ⟨a,e⟩)
      have bound : (sideRow 0 (t,z)).2 ≤ z.2 := by
        rw [sideRow]
        exact (Icc.convexComb_symm 0 z.2 _).symm.trans_le
          (Icc.convexComb_le unitInterval.nonneg' _)
      exact (lt_of_le_of_lt (Subtype.coe_le_coe.mpr bound) q).ne
    · rename_i l
      apply sideSlide_free h k _ _ a
      have bound : z.2 ≤ (sideRow 1 (t,z)).2 :=
        Icc.le_convexComb unitInterval.le_one' _
      exact (lt_of_lt_of_le (not_le.mp l) (Subtype.coe_le_coe.mpr bound)).ne'
  · intro t z _
    unfold H sideSlide
    split_ifs <;> first | exact h.inside _ | exact k.inside _

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
