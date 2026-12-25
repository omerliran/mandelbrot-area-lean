module

public import MandelbrotArea.NormalFamilyAsymptotic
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
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Piecewise
import Ray.Hartogs.Hartogs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Average

import Ray.Multibrot.Basic
import Ray.Multibrot.Isomorphism
import Ray.Misc.Cobounded
/-!
# Exterior conformality of the limit comparison
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Temperate
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex Corridor Seam Bornology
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
variable {Φ Ψ : ℂ ≃ₜ ℂ} {t : ℂ × ℂ}
open MomentDbar Normalize
variable {A₀ : ℂ ≃ₜ ℂ}

variable {J₀ L₀ : ℂ × ℂ → ℂ → ℂ} {q : ℂ × ℂ}

variable {D₀ : ℂ →L[ℝ] ℂ} {β : ℂ → ℝ} {v : ℂ}

variable {H₁ H₂ Y₀ : ℂ ≃ₜ ℂ} {S₁ S₂ U₁ U₂ V₁ V₂ : Set ℂ}

open AccessPlane
open MandelbrotArea.Periods.Susceptibility.Phase.Blocks.TestResponse
variable {τ : ℂ} {L : ℂ → ℂ ≃ₜ ℂ} {D₁ : ℂ →L[ℝ] ℂ}

open RiemannSphere OneDimension Renorm.Julia
open scoped OnePoint RiemannSphere

open Variation
variable {α C₀ : ℝ} {β₀ : ℝ → ℝ}

variable {ι₀ : Type} {A₁ : ι₀ → ℂ → ℂ ≃ₜ ℂ} {u₀ : Ultrafilter ι₀} {ω : ℝ → ℝ}
/-- At infinity both charts are conformal. The inverse chart is
conformal there as well by univalence. -/
public lemma relative_outside (e : ∀ z ∉ closedBall (0:ℂ) R, DifferentiableAt ℂ H₁ z)
    (v : ∀ z ∉ closedBall (0:ℂ) R, DifferentiableAt ℂ H₂ z) :
    ∃ A : ℝ, 0 < A ∧ ∀ z ∉ closedBall (0:ℂ) A,
      DifferentiableAt ℂ (H₁.symm.trans H₂) z := by
  have o : IsOpen (closedBall (0:ℂ) R)ᶜ := isClosed_closedBall.isOpen_compl
  have d : DifferentiableOn ℂ H₁ (closedBall (0:ℂ) R)ᶜ :=
    fun z i ↦ (e z i).differentiableWithinAt
  obtain ⟨A,b⟩ := ((isCompact_closedBall (0:ℂ) R).image H₁.continuous).isBounded.exists_norm_le
  refine ⟨max A 1,zero_lt_one.trans_le (le_max_right _ _),fun z i ↦ ?_⟩
  have m : H₁.symm z ∈ (closedBall (0:ℂ) R)ᶜ := by
    intro k
    exact i (mem_closedBall_zero_iff.mpr ((b z ⟨_,k,H₁.apply_symm_apply z⟩).trans
      (le_max_left _ _)))
  have j := H₁.injective.injOn.deriv_ne_zero o m (d.analyticOnNhd o _ m)
  have l : HasDerivAt H₁ (deriv H₁ (H₁.symm z)) (H₁.symm z) := (e _ m).hasDerivAt
  have t := HasDerivAt.of_local_left_inverse (g:=H₁.symm) H₁.symm.continuous.continuousAt l j
    (Eventually.of_forall H₁.apply_symm_apply)
  exact (v _ m).comp z t.differentiableAt

public lemma relative_change (e : Oriented H₁) (v : Oriented H₂)
    (d : ∃ C : ℝ, ∀ z, ‖H₁ z - z‖ ≤ C) (j : ∃ C : ℝ, ∀ z, ‖H₂ z - z‖ ≤ C) :
    Rim.Bridge.Change (H₁.symm.trans H₂) ∅ := by
  have l : Rim.Bridge.Change H₁.symm ∅ := Rim.Bridge.reverse e.join d (S:=∅)
    (Eventually.of_forall fun _ i ↦ i.elim) (by simp)
  exact l.trans (Rim.Bridge.direct v.join j (S:=∅)
    (Eventually.of_forall fun _ i ↦ i.elim)) (fun _ i ↦ i.elim)

end Temperate
end
end MandelbrotArea.Periods.Parapuzzle
