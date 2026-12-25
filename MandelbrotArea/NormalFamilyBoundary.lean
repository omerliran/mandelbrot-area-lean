module

public import MandelbrotArea.NormalFamilyGlue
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
# Continuity off the interior connected locus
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
/-- The cluster-label property that comes from compactness and the
invariant-disk rigidity theorem. -/
@[expose] public def Cluster (χ : ι → ℂ) (p : ι) : Prop :=
  ∀ l : Ultrafilter ι, (l : Filter ι) ≤ 𝓝 p → ∃ v : ℂ, Tendsto χ (l : Filter ι) (𝓝 v) ∧
    (χ p ∉ interior M ∨ v ∉ interior M → χ p = v)

variable {χ : ι → ℂ}

public lemma Cluster.boundary (h : Cluster χ s) (d : χ s ∉ interior M) : ContinuousAt χ s := by
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun l i ↦ ?_
  obtain ⟨v,k,y⟩ := h l i
  rwa [y (Or.inl d)]

/-- An interior label forces an open neighborhood of connected labels.
This does not assume continuity of the straightening at interior points. -/
public lemma Cluster.inside (h : Cluster χ s) (d : χ s ∈ interior M) :
    s ∈ interior (χ ⁻¹' interior M) := by
  by_contra m
  let E := (χ ⁻¹' interior M)ᶜ
  have u : s ∈ closure E := by unfold E;rw [closure_compl];exact m
  have := mem_closure_iff_nhdsWithin_neBot.mp u
  let l := Ultrafilter.of (𝓝[E] s)
  have t : (l : Filter ι) ≤ 𝓝[E] s := Ultrafilter.of_le _
  obtain ⟨v,k,y⟩ := h l (t.trans nhdsWithin_le_nhds)
  have w : v ∈ (interior M)ᶜ := isOpen_interior.isClosed_compl.mem_of_tendsto k
    (t self_mem_nhdsWithin)
  exact w (y (Or.inr w) ▸ d)

public theorem Cluster.continuous (h : Cluster χ s)
    (e : s ∈ interior (χ ⁻¹' M) → ContinuousAt χ s) : ContinuousAt χ s := by
  by_cases m : χ s ∈ interior M
  · exact e (interior_mono (preimage_mono interior_subset) (h.inside m))
  exact h.boundary m

public theorem Cluster.off (h : Cluster χ s) (e : s ∉ interior (χ ⁻¹' M)) :
    ContinuousAt χ s :=
  h.continuous fun i ↦ (e i).elim

end Temperate
end
end MandelbrotArea.Periods.Parapuzzle
