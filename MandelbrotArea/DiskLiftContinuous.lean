module

public import MandelbrotArea.DiskLiftBasic

/-!
# Continuous lifts to the disk

Lift on the domain subtype with the specified initial value, then
view the resulting lift as a complex function continuous there.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U V : Set ℂ} {P f : ℂ → ℂ} {x y : ℂ}

public theorem Projection.cont_lift (p : Projection U P) (o : IsOpen U)
    (d : IsOpen V) (s : IsSimplyConnected V) (c : ContinuousOn f V) (k : MapsTo f V U)
    (i : x ∈ V) (a : y ∈ disk) (e : P y = f x) :
    ∃ g : ℂ → ℂ, ContinuousOn g V ∧ MapsTo g V disk ∧
      (∀ z ∈ V, P (g z) = f z) ∧ g x = y := by
  let _ : SimplyConnectedSpace V := s
  let _ : LocallyPathConnectedSpace V := d.locallyPathConnectedSpace
  let F : C(V,ℂ) := ⟨fun z ↦ f z,c.domRestrict⟩
  obtain ⟨G,⟨base,over⟩,_⟩ := (p.cover o).existsUnique_continuousMap_lifts F
    (a₀ := ⟨x,i⟩) (e₀ := ⟨y,a⟩) e (fun z ↦ k z.property)
  let g (z : ℂ) := if h : z ∈ V then (G ⟨z,h⟩).val else y
  have eq (z : ℂ) (h : z ∈ V) : g z = (G ⟨z,h⟩).val := dite_eq_left h
  refine ⟨g,?_,?_,?_,(eq x i).trans (congrArg Subtype.val base)⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp G.continuous).congr fun z ↦ (eq z z.property).symm
  · intro z h
    rw [eq z h]
    exact (G ⟨z,h⟩).property
  · intro z h
    rw [eq z h]
    exact congrFun over ⟨z,h⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
