module

public import MandelbrotArea.LaneDeformBasic

/-!
# Moving a disk lift along a homotopy on an arbitrary parameter set
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {K U : Set ℂ} {P F : ℂ → ℂ}

public theorem Projection.deform {H : I × ℂ → ℂ} (q : Projection U P) (o : IsOpen U)
    (c : ContinuousOn H (univ ×ˢ K)) (k : MapsTo H (univ ×ˢ K) U)
    (d : LiftsOn P K (fun z => H (0,z)) F) :
    ∃ G, LiftsOn P K (fun z => H (1,z)) G := by
  let incl (p : I × K) : I × ℂ := (p.1,p.2.val)
  have ci : Continuous incl :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have mi (p : I × K) : incl p ∈ univ ×ˢ K := ⟨mem_univ _,p.2.property⟩
  let h : C(I × K,U) := ⟨fun p => ⟨H (incl p),k (mi p)⟩,
    (c.comp_continuous ci mi).subtype_mk _⟩
  let f : C(K,↥(onDisk P ⁻¹' U)) :=
    ⟨fun z => ⟨⟨F z,d.into z.property⟩,q.into (d.into z.property)⟩,
      (d.cont.domRestrict.subtype_mk _).subtype_mk _⟩
  have start (z : K) : h (0,z) = U.restrictPreimage (onDisk P) (f z) :=
    Subtype.ext (d.proj z z.property).symm
  have cov := (q.cover o).isCoveringMap_restrictPreimage
  let lift := cov.liftHomotopy h f start
  let G (z : ℂ) := if v : z ∈ K then (lift (1,⟨z,v⟩)).val.val else 0
  have eq (z : ℂ) (v : z ∈ K) : G z = (lift (1,⟨z,v⟩)).val.val := dite_eq_left v
  refine ⟨G,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have last : Continuous (fun z : K => lift (1,z)) :=
      lift.continuous.comp (continuous_const.prodMk continuous_id')
    exact (continuous_subtype_val.comp (continuous_subtype_val.comp last)).congr
      fun z => (eq z z.property).symm
  · intro z v
    rw [eq z v]
    exact (lift (1,⟨z,v⟩)).val.property
  · intro z v
    rw [eq z v]
    exact congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts h f start) (1,⟨z,v⟩))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
