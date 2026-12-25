module

public import MandelbrotArea.SeamLiftBand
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
# Retention of the exact filled set during the movement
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
variable {B₁ C₁ : Set ℂ}

public lemma Band.nearby (b : Band (P p) S (W ∩ P p ⁻¹' T) B₁ C₁)
    (d : Region P D W T) (m : p ∈ D) :
    ∀ᶠ t in 𝓝 p, closure B₁ ⊆ W ∩ P t ⁻¹' T ∧ filled (P t) W ⊆ C₁ := by
  have a : filled (P p) W ⊆ C₁ := by rw [← d.filled_eq];exact b.core
  have k := (d.fiber _ m).relatively_compact.of_isClosed_subset isClosed_closure
    (b.guard.trans subset_closure)
  have h : ∀ᶠ t in 𝓝 p, ∀ z ∈ closure B₁, P t z ∈ T := by
    apply DiskIndex.tube k
    intro z i
    exact (d.joint _ m _ (subset_closure (b.guard i).1)).continuousAt.eventually
      ((d.fiber _ m).open_target.eventually_mem (b.guard i).2)
  filter_upwards [h,(d.limit m).upper (P:=fun _ z ↦ z ∈ C₁)
    (fun z i ↦ continuousAt_snd.eventually (b.inner.eventually_mem (a i)))] with t i j
  exact ⟨fun _ v ↦ ⟨(b.guard v).1,i _ v⟩,fun _ v ↦ j _ v⟩

/-- The moved source keeps exactly the same bounded orbits as the
whole member at the new parameter. -/
public theorem Band.moved (b : Band f S U B₁ C₁) (j : closure B₁ ⊆ W ∩ g ⁻¹' T)
    (h : filled g W ⊆ C₁) (A : ℂ ≃ₜ ℂ)
    (v : ∀ z ∉ B₁, A z = z) (k : ∀ z ∈ C₁, A z = z) :
    A 0 = 0 ∧ closure (A '' S) ⊆ W ∩ g ⁻¹' T ∧ filled g W ⊆ A '' S ∧
      filled g (A '' S) = filled g W := by
  have l : closure (A '' S) ⊆ W ∩ g ⁻¹' T := by
    rw [← A.image_closure]
    rintro _ ⟨x,m,rfl⟩
    apply j
    apply subset_closure
    by_contra e
    exact e (show A x ∈ B₁ from (A.injective (v _ e)).symm ▸ b.contains m)
  have a : filled g W ⊆ A '' S := fun x i ↦ ⟨_,b.enclosed (h i),k x (h i)⟩
  exact ⟨k 0 b.zero,l,a,sandwich ((subset_closure.trans l).trans inter_subset_left) a⟩

end Seam
end
end MandelbrotArea.Periods.Parapuzzle
