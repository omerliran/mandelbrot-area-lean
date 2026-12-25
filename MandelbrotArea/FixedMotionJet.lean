module

public import MandelbrotArea.MarkedPlaneModel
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
/-!
# Regularity at fixed labels and on parameter axes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Drive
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

/-- A smooth family with bounded support, recording parameter
regularity only in directions needed in the Beltrami equation. -/
public structure Supported (J₀ : ℂ × ℂ → ℂ → ℂ) (t : ℂ × ℂ) (R : ℝ) : Prop where
  near : ∀ z, ContinuousAt (fun y : (ℂ × ℂ) × ℂ ↦ fderiv ℝ (J₀ y.1) y.2) (t,z)
  point : ∀ z, AnalyticAt ℂ (fun s ↦ J₀ s z) t
  tangent : ∀ z v, AnalyticAt ℂ (fun s ↦ fderiv ℝ (J₀ s) z v) t
  fixed : ∀ z, R ≤ ‖z‖ → J₀ t z = z

public theorem supported (h : ∀ᶠ s in 𝓝 t, Move P p W T S Δ s ∧ ∀ z, J₀ s z = z + Δ s z)
    (b : ∀ z ∈ W, ‖z‖ < R) : Supported J₀ t R := by
  have u : ∀ᶠ s in 𝓝 t, ∀ x,
      fderiv ℝ (J₀ s) x = ContinuousLinearMap.id ℝ ℂ + fderiv ℝ (Δ s) x := by
    filter_upwards [h] with s i
    intro x
    rw [show J₀ s = id + Δ s from funext i.2,
      fderiv_add differentiableAt_id (i.1.smooth.differentiable (by decide) x),fderiv_id]
  obtain ⟨a,e⟩ := h.self_of_nhds
  refine ⟨fun x ↦ ?_,fun x ↦ ?_,fun x v ↦ ?_,fun z l ↦ ?_⟩
  · apply (continuousAt_const.add (a.jet x).cont).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually u] with y i
    exact i y.2
  · apply (analyticAt_const.fun_add (a.jet x).2.1).congr
    exact h.mono fun _ i ↦ (i.2 x).symm
  · apply (analyticAt_const.fun_add ((a.jet x).2.2 v)).congr
    filter_upwards [u] with y i
    rw [i x];rfl
  rw [e,a.support _ (fun i ↦ (b _ i.1).not_ge l),add_zero]

public lemma axes (o : IsOpen D) {Y : ℂ × ℂ → ℂ}
    (h : ∀ (f : ℂ → ℂ × ℂ), AnalyticOnNhd ℂ f univ →
      DifferentiableOn ℂ (fun z ↦ Y (f z)) (f ⁻¹' D)) : AnalyticOnNhd ℂ Y D := by
  intro q m
  apply Pair.hartogs_at
  · filter_upwards [o.eventually_mem m] with p i
    exact (Complex.analyticOnNhd_iff_differentiableOn
      (o.preimage (continuous_id.prodMk (continuous_const (y:=p.2))))).mpr
      (h (fun z ↦ (z,p.2)) (fun _ _ ↦ analyticAt_id.prod analyticAt_const)) _ i
  filter_upwards [o.eventually_mem m] with p i
  exact (Complex.analyticOnNhd_iff_differentiableOn
    (o.preimage ((continuous_const (y:=p.1)).prodMk continuous_id))).mpr
    (h (fun z ↦ (p.1,z)) (fun _ _ ↦ analyticAt_const.prod analyticAt_id)) _ i

end Drive
end
end MandelbrotArea.Periods.Parapuzzle
