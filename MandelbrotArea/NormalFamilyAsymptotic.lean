module

public import MandelbrotArea.NormalFamilyLimit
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
# The conjugacy itself gives the normalization at infinity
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
/-- The normalization passes to a conjugacy limit even if the decay
estimate at infinity was not uniform along the approximating sequence. -/
public lemma normalize (d : ∀ z, ‖H₁ z - z‖ ≤ B)
    (e : ∀ᶠ z in cocompact ℂ, H₁ (quad 0 z) = quad a (H₁ z)) :
    Tendsto (fun z ↦ H₁ z - z) (cocompact ℂ) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε p ↦ ?_
  filter_upwards [e,tendsto_norm_cocompact_atTop.eventually
    (eventually_gt_atTop ((B+‖a‖)/ε+B))] with z h i
  have y := d (quad 0 z)
  rw [h] at y
  have o : ‖H₁ z - z‖ * ‖H₁ z + z‖ ≤ B + ‖a‖ := by
    rw [← norm_mul,show (H₁ z-z)*(H₁ z+z) = (quad a (H₁ z)-quad 0 z)-a by unfold quad;ring]
    exact (norm_sub_le _ _).trans (add_le_add_left y _)
  have f : ‖(2:ℂ)*z‖ ≤ ‖H₁ z + z‖ + ‖H₁ z - z‖ := by
    simpa only [show H₁ z + z - (H₁ z - z) = (2:ℂ)*z by ring] using
      norm_sub_le (H₁ z + z) (H₁ z - z)
  rw [norm_mul,Complex.norm_ofNat] at f
  have j : B + ‖a‖ < ‖H₁ z + z‖ * ε :=
    (div_lt_iff₀ p).mp (by linarith [d z,norm_nonneg z])
  rw [dist_zero_right]
  by_contra! g
  exact j.not_ge ((mul_comm _ _).le.trans
    ((mul_le_mul_of_nonneg_right g (norm_nonneg _)).trans o))

public lemma conjugate (e : ∀ z, H₁ (f z) = quad a (H₁ z))
    (v : ∀ z, H₂ (f z) = quad b (H₂ z)) :
    ∀ z, (H₁.symm.trans H₂) (quad a z) = quad b ((H₁.symm.trans H₂) z) := by
  intro z
  obtain ⟨x,rfl⟩ := H₁.surjective z
  rw [← e,Homeomorph.trans_apply,Homeomorph.trans_apply,H₁.symm_apply_apply,
    H₁.symm_apply_apply,v]

public lemma relative_limit (d : Tendsto (fun z ↦ H₁ z - z) (cocompact ℂ) (𝓝 0))
    (e : Tendsto (fun z ↦ H₂ z - z) (cocompact ℂ) (𝓝 0)) :
    Tendsto (fun z ↦ (H₁.symm.trans H₂) z - z) (cocompact ℂ) (𝓝 0) := by
  have g := (e.sub d).comp (show Tendsto H₁.symm (cocompact ℂ) (cocompact ℂ)
    from H₁.symm.map_cocompact.le)
  simpa only [Function.comp_def,sub_sub_sub_cancel_right,sub_self,
    Homeomorph.apply_symm_apply,Homeomorph.trans_apply] using g

end Temperate
end
end MandelbrotArea.Periods.Parapuzzle
