module

public import MandelbrotArea.PlaneCoefficientPin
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
# Uniform control under limits, including at moving points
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
/-- A common spatial modulus and displacement estimate for a slice. -/
public structure Control (f : ℂ → ℂ) (B : ℝ) (ω : ℝ → ℝ) : Prop where
  near : Tendsto ω (𝓝 0) (𝓝 0)
  displacement : ∀ z, ‖f z - z‖ ≤ B
  variation : ∀ z w, dist (f z) (f w) ≤ ω (dist z w)

public lemma Control.size (h : Control f B ω) (x) : ‖f x‖ ≤ B + ‖x‖ := by
  linarith [norm_sub_norm_le (f x) x,h.displacement x]

public lemma Control.inverse (h : Control H₁ B ω) (x) : ‖H₁.symm x‖ ≤ B + ‖x‖ := by
  have k := h.displacement (H₁.symm x)
  rw [H₁.apply_symm_apply,norm_sub_rev] at k
  linarith [norm_sub_norm_le (H₁.symm x) x]

public lemma Control.continuous (h : Control f B ω) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun z ↦ tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun w ↦ h.variation w z) ?_
  exact h.near.comp (tendsto_iff_dist_tendsto_zero.mp tendsto_id)

public lemma Control.proper (h : Control f B ω) : IsProperMap f := by
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨h.continuous,?_⟩
  rw [← cobounded_eq_cocompact]
  refine tendsto_cobounded.mpr fun r ↦ ?_
  filter_upwards [eventually_cobounded (r+B)] with x m
  have u := h.displacement x
  rw [norm_sub_rev] at u
  linarith [norm_sub_norm_le x (f x)]

public lemma control_limit {F : ι₀ → ℂ → ℂ} {l : Filter ι₀} [l.NeBot]
    (d : ∀ i, Control (F i) B ω) (e : ∀ z, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) :
    Control f B ω := by
  obtain ⟨i⟩ := l.nonempty_of_neBot
  refine ⟨(d i).near,fun z ↦ ?_,fun z w ↦ ?_⟩
  · exact le_of_tendsto ((e z).sub_const z).norm
      (Eventually.of_forall fun j ↦ (d j).displacement z)
  exact le_of_tendsto ((e z).dist (e w)) (Eventually.of_forall fun j ↦ (d j).variation z w)

public lemma evaluation {F : ι₀ → ℂ → ℂ} {l : Filter ι₀} {v : ι₀ → ℂ}
    (d : ∀ i, Control (F i) B ω) (e : Tendsto (fun i ↦ F i x) l (𝓝 y))
    (u : Tendsto v l (𝓝 x)) [l.NeBot] : Tendsto (fun i ↦ F i (v i)) l (𝓝 y) := by
  obtain ⟨i⟩ := l.nonempty_of_neBot
  have p := (d i).near.comp (tendsto_iff_dist_tendsto_zero.mp u)
  have q := p.add (tendsto_iff_dist_tendsto_zero.mp e)
  rw [zero_add] at q
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) ?_ q)
  exact fun j ↦ (dist_triangle _ (F j x) _).trans (add_le_add_left
    ((d j).variation _ _) _)

end Temperate
end
end MandelbrotArea.Periods.Parapuzzle
