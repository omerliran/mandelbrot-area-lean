module

public import MandelbrotArea.PerturbSeparate
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Covering the bidisk of deformation and multiplier
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open Topology

public structure Domain (T : ℂ → ℂ × ℂ → ℂ) (k : ℕ) (K : Set (ℂ × ℂ × ℂ)) : Prop where
  compact : IsCompact K
  region : K ⊆ {p | Stays T k p}
  contains : exactSet T k ⊆ interior K
  exact : ∀ p ∈ K, system T k p ∈ target → p ∈ exactSet T k

public lemma Deformation.domain (d : Deformation T) (o : 0 < k) :
    ∃ K, Domain T k K := by
  obtain ⟨U,V,u,v,a,b,c⟩ := d.separate o
  let K := {p | Stays T k p} ∩ Vᶜ
  refine ⟨K,(d.compact k).inter_right v.isClosed_compl,inter_subset_left,?_,?_⟩
  · intro p hp
    rw [mem_interior_iff_mem_nhds]
    exact inter_mem (d.interior_stays hp)
      (mem_of_superset (u.mem_nhds (a hp)) (disjoint_left.mp c))
  · intro p hp t
    by_contra l
    exact hp.2 (b ⟨⟨hp.1,t⟩,l⟩)

public lemma restrict_local {K : Set (ℂ × ℂ × ℂ)} {s : Set K}
    (h : ∀ x ∈ s, x.val ∈ interior K) :
    IsLocalHomeomorphOn (Subtype.val : K → ℂ × ℂ × ℂ) s := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hx
  let U := (Subtype.val : K → ℂ × ℂ × ℂ) ⁻¹' interior K
  have op : IsOpen U := isOpen_interior.preimage continuous_subtype_val
  refine ⟨U,op.mem_nhds (h x hx),IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,?_⟩
  rw [range_domRestrict,image_preimage_eq_inter_range,Subtype.range_val,
    inter_eq_self_of_subset_left interior_subset]
  exact isOpen_interior

public theorem Deformation.cover {K : Set (ℂ × ℂ × ℂ)}
    (d : Deformation T) (v : Domain T k K) :
    IsCoveringMapOn (K.domRestrict (system T k)) target := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp v.compact
  have loc : IsLocalHomeomorphOn (system T k) (exactSet T k) := by
    intro x hx
    let L := fderiv ℂ (system T k) x
    let i := (LinearEquiv.ofBijective L.toLinearMap (d.regular hx)).toContinuousLinearEquiv
    have h : HasStrictFDerivAt (system T k) i.toContinuousLinearMap x :=
      (d.analytic_system (solves hx).1).hasStrictFDerivAt
    exact ⟨h.toOpenPartialHomeomorph _,h.mem_toOpenPartialHomeomorph_source,rfl⟩
  have co : ContinuousOn (system T k) K := fun _ hx ↦
    (d.analytic_system (v.region hx)).continuousAt.continuousWithinAt
  change IsCoveringMapOn (system T k ∘ (Subtype.val : K → ℂ × ℂ × ℂ)) target
  apply IsCoveringMapOn.of_isLocalHomeomorphOn (continuousOn_iff_continuous_domRestrict.mp co)
  exact loc.comp (restrict_local fun x hx ↦ v.contains (v.exact x x.property hx))
    (fun x hx ↦ v.exact x x.property hx)

end
end MandelbrotArea.Periods.Perturbation
