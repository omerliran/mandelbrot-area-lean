module

public import MandelbrotArea.DiskLayerBasic

/-!
# Counting preimages of a finite set on one marked disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a b : ℂ} {P : ℂ ≃ₜ ℂ} {K U Y : Set ℂ}

public theorem DiskPair.count (p : DiskPair x P Y b K a) (f : U.Finite) :
    (K ∩ (quad x ⁻¹' U)).Finite ∧
      (K ∩ (quad x ⁻¹' U)).ncard ≤ (if a = 0 then 2 else 1) * (Y ∩ U).ncard := by
  have fin := f.inter_of_right Y
  have maps : MapsTo (quad x) (K ∩ (quad x ⁻¹' U)) (Y ∩ U) := by
    intro z v
    exact ⟨p.onto ▸ mem_image_of_mem (quad x) v.1, v.2⟩
  by_cases c : a = 0
  · let g := invFunOn (quad x) K
    have sub : K ∩ (quad x ⁻¹' U) ⊆ g '' (Y ∩ U) ∪ (fun y => -g y) '' (Y ∩ U) := by
      intro z v
      have eq : quad x z = quad x (g (quad x z)) := (invFunOn_apply_eq v.1).symm
      have sq : z^2 = (g (quad x z))^2 := add_right_cancel eq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e
      · exact Or.inl ⟨_, maps v, e.symm⟩
      · exact Or.inr ⟨_, maps v, e.symm⟩
    have cover := (fin.image g).union (fin.image (fun y => -g y))
    rw [ite_eq_left c, two_mul]
    exact ⟨cover.subset sub, (ncard_le_ncard sub cover).trans
      ((ncard_union_le _ _).trans (Nat.add_le_add (ncard_image_le fin) (ncard_image_le fin)))⟩
  have inj : InjOn (quad x) (K ∩ (quad x ⁻¹' U)) := by
    intro z v w t e
    have sq : z^2 = w^2 := add_right_cancel e
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_right fun neg => ?_
    exact disjoint_left.mp (p.apart c) t.1 (show -w ∈ K from neg ▸ v.1)
  rw [ite_eq_right c, one_mul]
  exact ⟨fin.of_injOn maps inj, ncard_le_ncard_of_injOn (quad x) (fun _ v => maps v) inj fin⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
