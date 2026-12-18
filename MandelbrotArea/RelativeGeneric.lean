module

public import MandelbrotArea.DenseScore
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.GDelta.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Coverage in the relative topology of infinite renormalization

The repeated score condition is dense and Gδ among infinitely
renormalizable boundary parameters. On the entire locus, density
of coverage is equivalent to containment in the boundary. Neither
density nor category is used as a substitute for full measure.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open Imaginary

@[expose] public def repeated (T : Set ℂ) := {c : T | c.val ∈ oftenSmall}

public theorem repeated_gδ (T : Set ℂ) : IsGδ (repeated T) :=
  small_gδ.preimage continuous_subtype_val

public theorem repeated_null (T : Set ℂ) : volume (Subtype.val '' repeated T) = 0 := by
  refine measure_mono_null ?_ all_ample_null
  rintro _ ⟨x,h,rfl⟩
  exact small_coverage h

variable {T : Set ℂ}

public theorem closure_criterion (i : certified 0 ⊆ T) :
    closure (repeated T) = {x : T | x.val ∈ frontier M} := by
  refine Subset.antisymm (closure_minimal (fun _ h ↦ ample_boundary (small_coverage h))
    (isClosed_frontier.preimage continuous_subtype_val)) ?_
  intro x hx
  refine Metric.mem_closure_iff.mpr fun r p ↦ ?_
  obtain ⟨W,t,g,k⟩ := windows hx p 0
  let v := fun _ : ℕ ↦ (0 : Fin 32)
  have y := Tree.certified_inside ⟨W,g⟩ t (encode v)
  refine ⟨⟨_,i y.2⟩,Tree.small ⟨W,g⟩ v,?_⟩
  exact (dist_comm _ _).trans_lt (mem_ball.mp (k y.1))

public theorem dense_iff (i : certified 0 ⊆ T) :
    Dense {x : T | Ample x.val} ↔ T ⊆ frontier M := by
  constructor
  · intro h x u
    exact closure_minimal (s := {x : T | Ample x.val}) (fun _ t ↦ ample_boundary t)
      (isClosed_frontier.preimage continuous_subtype_val) (h ⟨x,u⟩)
  · intro h x
    apply closure_mono (s := repeated T) (fun _ t ↦ small_coverage t)
    rw [closure_criterion i]
    exact h x.property

public theorem generic (i : certified 0 ⊆ T) (k : T ⊆ frontier M) :
    IsGδ (repeated T) ∧ Dense (repeated T) ∧
    (∀ᶠ x : T in _root_.residual T, Ample x.val) ∧ volume (Subtype.val '' repeated T) = 0 := by
  have e : Dense (repeated T) := fun x ↦ by rw [closure_criterion i]; exact k x.property
  exact ⟨repeated_gδ _,e,mem_of_superset (residual_of_dense_Gδ (repeated_gδ T) e)
    (fun _ t ↦ small_coverage t),repeated_null T⟩

@[expose] public def renormalized := {c : ℂ | UnboundedLevels c ∧ c ∈ frontier M}
@[expose] public def primitive := {c : ℂ | PrimitiveInfinite c ∧ c ∈ frontier M}

public theorem boundary_levels :
    IsGδ (repeated renormalized) ∧ Dense (repeated renormalized) ∧
    (∀ᶠ x : renormalized in _root_.residual renormalized, Ample x.val) ∧
    volume (Subtype.val '' repeated renormalized) = 0 :=
  generic (fun _ h ↦ ⟨h.2.1.unbounded,h.1⟩) (fun _ h ↦ h.2)

public theorem boundary_primitive :
    IsGδ (repeated primitive) ∧ Dense (repeated primitive) ∧
    (∀ᶠ x : primitive in _root_.residual primitive, Ample x.val) ∧
    volume (Subtype.val '' repeated primitive) = 0 :=
  generic (fun _ h ↦ ⟨h.2.1,h.1⟩) (fun _ h ↦ h.2)

end
end MandelbrotArea.Periods.Renorm.Landing
