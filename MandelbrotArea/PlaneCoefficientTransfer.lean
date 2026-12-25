module

public import MandelbrotArea.PlaneCoefficientRelative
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
# Bounded distortion for changes between endpoints of holomorphic motions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Variation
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
/-- Quantitative control after changing the reference coordinate. -/
public structure Distorted (H : ℂ ≃ₜ ℂ) : Prop where
  regular : ∀ᵐ x ∂volume, dz (fderiv ℝ H x) ≠ 0
  bound : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ᵐ x ∂volume, ‖ratio H x‖ ≤ k

public theorem relative (a : Oriented H₁) (b : Oriented H₂) :
    Distorted (H₁.symm.trans H₂) := by
  obtain ⟨r,p,u,l⟩ := a.bound
  obtain ⟨R,q,v,m⟩ := b.bound
  obtain ⟨k,y,h,j⟩ := compact_bound p u q v
  let G := H₁.symm.trans H₂
  have w : ∀ᵐ z ∂volume, dz (fderiv ℝ G (H₁ z)) ≠ 0 ∧ ‖ratio G (H₁ z)‖ ≤ k := by
    filter_upwards [a.join.ae_both,b.join.differentiable,a.regular,b.regular,l,m]
      with z d e f g s t
    have e' : DifferentiableAt ℝ H₂ (H₁.symm (H₁ z)) := by simpa using e
    have c : DifferentiableAt ℝ G (H₁ z) := e'.comp _ d.2
    let D := fderiv ℝ G (H₁ z)
    let E := fderiv ℝ H₁ z
    have i : D.comp E = fderiv ℝ H₂ z := by
      have r₀ := (c.hasFDerivAt.comp z d.1.hasFDerivAt).fderiv
      rw [show (G ∘ H₁ : ℂ → ℂ) = H₂ from funext fun x ↦ by simp [G]] at r₀
      exact r₀.symm
    obtain ⟨r₁,r₂⟩ := compose D E
    rw [i,show db E = ratio H₁ z * dz E from (div_mul_cancel₀ _ f).symm] at r₁ r₂
    have t₀ := relation (dz E) (ratio H₁ z) (dz D) (db D) (ratio H₂ z) f
      (t.trans_lt v) (s.trans_lt u) (r₁ ▸ g) (by
        rw [← r₁,← r₂];exact (div_mul_cancel₀ _ g).symm)
    exact ⟨t₀.1,t₀.2.trans_le (j _ _ s t)⟩
  have n : ∀ᵐ z ∂volume, dz (fderiv ℝ G z) ≠ 0 ∧ ‖ratio G z‖ ≤ k := by
    filter_upwards [a.join.symm.ae_pull w] with z i
    simpa only [Homeomorph.apply_symm_apply] using i
  exact ⟨n.mono fun _ e ↦ e.1,k,y,h,n.mono fun _ e ↦ e.2⟩

end Variation
end
end MandelbrotArea.Periods.Parapuzzle
