module

public import MandelbrotArea.SeamLiftUniform
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
/-!
# A collar excluding the core and the exterior image
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Seam
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex Corridor
open MandelbrotArea.Periods.Parapuzzle.Collar
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}
variable {D : Set (ℂ × ℂ)} {W Y : Set ℂ} {P : ℂ × ℂ → ℂ → ℂ} {J : ℂ → ℂ → ℂ} {p : ℂ × ℂ}
variable {L : ℂ → Set ℂ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  {u : Z} {A : Z → ℂ → ℂ}
variable {ρ : ℂ → ℂ} {B₀ : (ℂ × ℂ) × ℂ → ℂ}
variable {Δ : ℂ × ℂ → ℂ → ℂ}

/-- An open band about the outer seam. The core and the exterior are
both untouched. U is the original source disk and S is the inner disk. -/
public structure Band (f : ℂ → ℂ) (S U B C : Set ℂ) : Prop where
  outer : IsOpen B
  inner : IsOpen C
  contains : closure S ⊆ B
  guard : closure B ⊆ U
  enclosed : C ⊆ S
  core : filled f U ⊆ C
  zero : (0:ℂ) ∈ C
  boundary : ∀ x ∈ frontier S, f x ∉ closure U
  returns : MapsTo f C U

public theorem band (q : QuadraticLike f U V) (h : (0:ℂ) ∈ filled f U)
    (o : IsOpen S) (k : filled f U ⊆ S) (i : closure S ⊆ U)
    (m : ∀ x ∈ frontier S, f x ∉ closure U) :
    ∃ B C, Band f S U B C := by
  obtain ⟨B,u,l,v⟩ := normal_exists_closure_subset isClosed_closure q.open_source i
  have a : filled f U ⊆ S ∩ f ⁻¹' U := fun _ y ↦ ⟨k y,y 1⟩
  exact ⟨B,_,u,(q.analytic.continuousOn.mono (subset_closure.trans i)).isOpen_inter_preimage
    o q.open_source,l,v,inter_subset_left,a,a h,m,fun _ y ↦ y.2⟩

variable {B₁ C₁ : Set ℂ}

/-- The support may be confined to those points already leaving the
old source at the next step. -/
public theorem Band.support (b : Band f S U B₁ C₁) (q : QuadraticLike f U V) :
    ∃ Y, IsOpen Y ∧ frontier S ⊆ Y ∧ Y ⊆ B₁ ∧
      (∀ z ∈ C₁, z ∉ Y) ∧ ∀ z ∈ Y, deriv f z ≠ 0 := by
  have u := subset_closure.trans b.guard
  let Y := B₁ ∩ f ⁻¹' (closure U)ᶜ
  have t (z) (i : z ∈ C₁) : z ∉ Y := fun e ↦ e.2 (subset_closure (b.returns i))
  exact ⟨Y,(q.analytic.continuousOn.mono u).isOpen_inter_preimage
    b.outer isClosed_closure.isOpen_compl,
    fun z h ↦ ⟨b.contains (frontier_subset_closure h),b.boundary _ h⟩,
    inter_subset_left,t,fun z j ↦ Trail.regular q (u j.1)
      (fun e ↦ t _ b.zero (e ▸ j))⟩

end Seam
end
end MandelbrotArea.Periods.Parapuzzle
