module

public import MandelbrotArea.CoverDomain
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# Lifting the entire disk of multipliers

The compact marked domain restricts the cycle system without cutting
through any exact attracting solution. Its local inverses therefore
form a covering over the multiplier disk.
-/

open Set Function Filter Metric Topology

namespace MandelbrotArea.Periods
noncomputable section

variable {n : ℕ}

public lemma restrict_open {K : Set (ℂ × ℂ)} {s : Set K}
    (h : ∀ x ∈ s, x.val ∈ interior K) :
    IsLocalHomeomorphOn (Subtype.val : K → ℂ × ℂ) s := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hx
  let U := (Subtype.val : K → ℂ × ℂ) ⁻¹' interior K
  have op : IsOpen U := isOpen_interior.preimage continuous_subtype_val
  refine ⟨U,op.mem_nhds (h x hx),IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,?_⟩
  rw [range_domRestrict,image_preimage_eq_inter_range,Subtype.range_val,
    inter_eq_self_of_subset_left interior_subset]
  exact isOpen_interior

public lemma domain_regular {x : ℂ × ℂ} (hx : x ∈ markDomain n)
    (ht : cycleSystem n x ∈ targetDisk) :
    x ∈ interior (markDomain n) ∧ Bijective (fderiv ℂ (cycleSystem n) x) := by
  obtain ⟨c,p⟩ := x
  have a := in_target.mp ht
  have h := exact_of_domain a hx
  exact ⟨domain_interior a h,marked_regular a h⟩

public theorem multiplier_cover (n : ℕ) :
    IsCoveringMapOn ((markDomain n).domRestrict (cycleSystem n)) targetDisk := by
  let K := markDomain n
  let s := K ∩ cycleSystem n ⁻¹' targetDisk
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (domain_compact n)
  have loc : IsLocalHomeomorphOn (cycleSystem n) s := by
    intro x hx
    let L := fderiv ℂ (cycleSystem n) x
    let i := (LinearEquiv.ofBijective L.toLinearMap
      (domain_regular hx.1 hx.2).2).toContinuousLinearEquiv
    have d : HasStrictFDerivAt (cycleSystem n) i.toContinuousLinearMap x :=
      (cycleSystem_analytic n x).hasStrictFDerivAt
    exact ⟨d.toOpenPartialHomeomorph _,d.mem_toOpenPartialHomeomorph_source,rfl⟩
  have co : Continuous (cycleSystem n) :=
    continuous_iff_continuousAt.mpr fun x ↦ (cycleSystem_analytic n x).continuousAt
  change IsCoveringMapOn (cycleSystem n ∘ (Subtype.val : K → ℂ × ℂ)) targetDisk
  apply IsCoveringMapOn.of_isLocalHomeomorphOn (co.comp continuous_subtype_val)
  exact loc.comp (restrict_open fun x hx ↦ (domain_regular x.property hx).1)
    (fun x hx ↦ ⟨x.property,hx⟩)

public theorem continuous_lift {x : ℂ × ℂ} (hx : x ∈ markDomain n)
    {t₀ : ℂ} (h₀ : t₀ ∈ ball (0:ℂ) 1) (start : cycleSystem n x = (0,t₀)) :
    ∃ v : ℂ → ℂ × ℂ, ContinuousOn v (ball 0 1) ∧ v t₀ = x ∧
      ∀ t ∈ ball (0:ℂ) 1, v t ∈ markDomain n ∧ cycleSystem n (v t) = (0,t) := by
  classical
  let D := ball (0:ℂ) 1
  let o : D := ⟨t₀,h₀⟩
  let _ : ContractibleSpace D := (convex_ball (0:ℂ) 1).contractibleSpace ⟨o.val,o.property⟩
  let _ : LocallyPathConnectedSpace D := isOpen_ball.locallyPathConnectedSpace
  let f : C(D,ℂ × ℂ) := ⟨fun t ↦ (0,t.val),continuous_const.prodMk continuous_subtype_val⟩
  let e : markDomain n := ⟨x,hx⟩
  obtain ⟨v,⟨hv,lift⟩,_⟩ := (multiplier_cover n).existsUnique_continuousMap_lifts f
    (a₀ := o) (e₀ := e) start (fun t ↦ ⟨rfl,mem_ball_zero_iff.mp t.property⟩)
  let V : ℂ → ℂ × ℂ := fun t ↦ if h : t ∈ D then (v ⟨t,h⟩).val else x
  have val (t) (ht : t ∈ D) : V t = (v ⟨t,ht⟩).val := by simp [V,ht]
  refine ⟨V,?_,(val t₀ o.property).trans (congrArg Subtype.val hv),?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp v.continuous).congr (fun t ↦ (val t t.property).symm)
  · intro t ht
    rw [val t ht]
    exact ⟨(v ⟨t,ht⟩).property, congrFun lift ⟨t,ht⟩⟩

end
end MandelbrotArea.Periods
