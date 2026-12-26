module

public import MandelbrotArea.DiskPairBasic

/-!
# Choosing the two signs of a pointed inverse disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a b z w : ℂ} {P : ℂ ≃ₜ ℂ} {K Y : Set ℂ}

public theorem PointedChart.opposite (p : PointedChart K a) :
    PointedChart (Neg.neg ⁻¹' K) (-a) := by
  obtain ⟨C,d,rfl⟩ := p
  obtain ⟨r,l,h,j⟩ := d.extend
  refine ⟨fun z ↦ -C z,⟨⟨r,l,fun z u ↦ (h z u).neg,?_⟩,?_⟩,rfl⟩
  · exact fun _ u _ v e ↦ j u v (neg_inj.mp e)
  rw [← d.image]
  ext y
  constructor
  · rintro ⟨z,m,rfl⟩
    exact ⟨z,m,(neg_neg _).symm⟩
  · rintro ⟨z,m,e⟩
    exact ⟨z,m,(congrArg Neg.neg e).trans (neg_neg _)⟩

public theorem DiskPair.choose (p : DiskPair x P Y b K a) (e : (P ∘ quad x) z = b) :
    DiskPair x P Y b (signDisk K a z) z := by
  by_cases eq : z = a
  · rw [signDisk,ite_eq_left eq,eq]
    exact p
  have s := (p.signs e).resolve_left eq
  rw [signDisk,ite_eq_right eq]
  have ne : a ≠ 0 := by
    intro h
    exact eq (s.trans (by rw [h,neg_zero]))
  have nn : z ≠ 0 := by rw [s]; exact neg_ne_zero.mpr ne
  refine ⟨by rw [s]; exact p.chart.opposite,e,?_,p.stable,fun f ↦ (nn f).elim,?_⟩
  · rw [← p.onto]
    ext y
    constructor
    · rintro ⟨t,m,rfl⟩
      exact ⟨-t,m,quad_even x t⟩
    · rintro ⟨t,m,rfl⟩
      exact ⟨-t,by simpa only [mem_preimage,neg_neg] using m,quad_even x t⟩
  · intro _
    have n : Neg.neg ⁻¹' (Neg.neg ⁻¹' K) = K := by
      ext t
      simp only [mem_preimage,neg_neg]
    rw [n]
    exact (p.apart ne).symm

public theorem DiskPair.distinct (p : DiskPair x P Y b K a) (e : (P ∘ quad x) z = b)
    (f : (P ∘ quad x) w = b) (l : z ≠ w) :
    Disjoint (signDisk K a z) (signDisk K a w) := by
  have n : a ≠ 0 := by
    intro h
    have u := p.signs e
    have v := p.signs f
    simp only [h,neg_zero,or_self] at u v
    exact l (u.trans v.symm)
  by_cases q : z = a
  · have t : w ≠ a := fun g ↦ l (q.trans g.symm)
    rw [signDisk,ite_eq_left q,signDisk,ite_eq_right t]
    exact p.apart n
  have t : w = a := (p.signs f).resolve_right
    (fun g ↦ l (((p.signs e).resolve_left q).trans g.symm))
  rw [signDisk,ite_eq_right q,signDisk,ite_eq_left t]
  exact (p.apart n).symm

end MandelbrotArea.Periods.Renorm.Coverage.Surface
