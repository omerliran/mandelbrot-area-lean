module

public import MandelbrotArea.NormalFamilyControl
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
# Limits of plane motions retain both injectivity and surjectivity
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
/-- Holomorphic motion on a disk, with uniform spatial control. -/
public structure Family (A : ι₀ → ℂ → ℂ ≃ₜ ℂ) (r B : ℝ) (ω : ℝ → ℝ) : Prop where
  large : 1 < r
  disk : ∀ i, Disk (A i) r
  control : ∀ i, ∀ t ∈ ball (0:ℂ) r, Control (A i t) B ω

public lemma Family.ends (h : Family A₁ r B ω) : (1:ℂ) ∈ ball (0:ℂ) r :=
  mem_ball_zero_iff.mpr (by rw [norm_one];exact h.large)

public lemma Family.surj (h : Family A₁ r B ω) (t : a ∈ ball (0:ℂ) r)
    (e : ∀ z, Tendsto (fun i ↦ A₁ i a z) (u₀ : Filter ι₀) (𝓝 (f z))) : Surjective f := by
  intro y
  obtain ⟨x,j⟩ := Univalent.cluster u₀ (fun i ↦ (A₁ i a).symm y)
    (fun i ↦ (h.control i _ t).inverse y)
  refine ⟨x,tendsto_nhds_unique
    (evaluation (F:=fun i ↦ A₁ i a) (fun i ↦ h.control i _ t) (e x) j) ?_⟩
  simpa only [Homeomorph.apply_symm_apply] using
    (tendsto_const_nhds (f:=(u₀ : Filter ι₀)) (x:=y))

/-- If one pair coalesced in the limit, the normalized triple estimate
would collapse the entire slice to one point. Surjectivity excludes this. -/
public lemma Family.inj (h : Family A₁ r B ω) (t : a ∈ ball (0:ℂ) r)
    (e : ∀ z, Tendsto (fun i ↦ A₁ i a z) (u₀ : Filter ι₀) (𝓝 (f z))) : Injective f := by
  intro z w i
  by_contra m
  obtain ⟨x,b⟩ := h.surj t e (f z+1)
  let K := max (dist z x / dist z w) 1
  have y : dist z x ≤ K * dist z w := (div_le_iff₀ (dist_pos.mpr m)).mp (le_max_left _ _)
  obtain ⟨C,_,g⟩ := AccessPlane.uniform (mem_ball_zero_iff.mp t) (show 1 ≤ K from le_max_right _ _)
  have s (j) : dist (A₁ j a z) (A₁ j a x) ≤ C * dist (A₁ j a z) (A₁ j a w) := by
    apply g (A₁ j) (h.disk j).point 0 (mem_closedBall_self (norm_nonneg a))
      a (mem_closedBall_zero_iff.mpr (le_refl _))
    simpa only [(h.disk j).start] using y
  have l := le_of_tendsto_of_tendsto' ((e z).dist (e x)) (((e z).dist (e w)).const_mul C) s
  rw [← i,dist_self,mul_zero,b] at l
  exact one_ne_zero (add_eq_left.mp (dist_eq_zero.mp (le_antisymm l dist_nonneg)).symm)

public theorem Family.homeo (h : Family A₁ r B ω) (u₀ : Ultrafilter ι₀)
    (t : a ∈ ball (0:ℂ) r) :
    ∃ H : ℂ ≃ₜ ℂ, ∀ z, Tendsto (fun i ↦ A₁ i a z) (u₀ : Filter ι₀) (𝓝 (H z)) := by
  choose f e using fun z ↦ Univalent.cluster u₀ (fun i ↦ A₁ i a z)
    (fun i ↦ (h.control i _ t).size z)
  have v := control_limit (F:=fun i ↦ A₁ i a) (fun i ↦ h.control i _ t) e
  exact ⟨(Equiv.ofBijective f ⟨h.inj t e,h.surj t e⟩).toHomeomorphOfContinuousClosed
    v.continuous v.proper.isClosedMap,e⟩

end Temperate
end
end MandelbrotArea.Periods.Parapuzzle
