module

public import MandelbrotArea.RimExistBasic

/-!
# Disk lift over the open part of a projected path

Lift on the contractible open real interval. The values at the two
endpoints of the unit interval play no role in the lift.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type}

public theorem Layout.open_lift (S : Layout Idx) (Q : ℂ → ℂ) (η : C(I,ℂ))
    (c : Continuous Q) (q : MapsTo (Q ∘ η) (Ioo 0 1) S.region) :
    ∃ v : I → ℂ, ContinuousOn v (Ioo 0 1) ∧ MapsTo v (Ioo 0 1) disk ∧
      ∀ t ∈ Ioo (0:I) 1, S.proj (v t) = Q (η t) := by
  let V := Ioo (0:ℝ) 1
  let inc : V → I := fun t ↦ ⟨t.val,t.property.1.le,t.property.2.le⟩
  have ct : Continuous inc := continuous_subtype_val.subtype_mk _
  have mid (t : V) : inc t ∈ Ioo (0:I) 1 := t.property
  obtain ⟨t,h⟩ := nonempty_Ioo.mpr (show (0:ℝ) < 1 from zero_lt_one)
  let t₀ : V := ⟨t,h⟩
  let _ : ContractibleSpace V := (convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t,h⟩
  let _ : LocallyPathConnectedSpace V := (show IsOpen V from isOpen_Ioo).locallyPathConnectedSpace
  obtain ⟨z,m,e⟩ := S.over_time q (mid t₀)
  let F : C(V,ℂ) := ⟨(Q ∘ η) ∘ inc,(c.comp η.continuous).comp ct⟩
  obtain ⟨G,⟨_,over⟩,_⟩ := (S.cover.cover S.domain).existsUnique_continuousMap_lifts F
    (a₀ := t₀) (e₀ := ⟨z,m⟩) e (fun u ↦ q (mid u))
  let v (u : I) := if p : u ∈ Ioo (0:I) 1 then (G ⟨u.val,p⟩).val else z
  have eq (u : I) (p : u ∈ Ioo (0:I) 1) : v u = (G ⟨u.val,p⟩).val := dite_eq_left p
  refine ⟨v,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have back : Continuous (fun u : Ioo (0:I) 1 ↦ (⟨u.val.val,u.property⟩ : V)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (continuous_subtype_val.comp (G.continuous.comp back)).congr
      (fun u ↦ (eq u.val u.property).symm)
  · intro u p
    rw [eq u p]
    exact (G ⟨u.val,p⟩).property
  · intro u p
    rw [eq u p]
    exact congrFun over ⟨u.val,p⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
