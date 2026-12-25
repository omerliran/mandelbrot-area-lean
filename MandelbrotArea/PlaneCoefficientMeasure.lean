module

public import MandelbrotArea.PlaneCoefficientEquation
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

/-!
# Measurable derivatives of the motion and uniform distortion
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

/-- The measurable derivative quotient. We use the holomorphic version
for a family, and this version to read off the data of a given map. -/
@[expose] public def ratio (f : ℂ → ℂ) (x : ℂ) :=
  db (fderiv ℝ f x) / dz (fderiv ℝ f x)

public lemma measurable (f : ℂ → ℂ) : Measurable (ratio f) := by
  have d (v : ℂ) : Measurable (fun x ↦ fderiv ℝ f x v) :=
    ((ContinuousLinearMap.apply ℝ ℂ v).continuous.measurable.comp (measurable_fderiv ℝ f))
  exact (((d 1).add (measurable_const.mul (d I))).div measurable_const).div
    (((d 1).sub (measurable_const.mul (d I))).div measurable_const)

public lemma Disk.agree (h : Disk L R) (i : a ∈ ball (0:ℂ) R) :
    ratio (L a) =ᵐ[volume] coeff (L a) := by
  filter_upwards [h.parts i] with x m
  exact (div_eq_iff m.2).mpr m.1

public lemma Disk.measurable (h : Disk L R) (i : a ∈ ball (0:ℂ) R) :
    AEStronglyMeasurable (coeff (L a)) volume :=
  (Variation.measurable _).aestronglyMeasurable.congr (h.agree i)

/-- Uniform distortion for a single map, with nondegenerate real
differential almost everywhere and with exceptional sets preserved. -/
public structure Oriented (H : ℂ ≃ₜ ℂ) : Prop where
  join : Joined H
  regular : ∀ᵐ x ∂volume, dz (fderiv ℝ H x) ≠ 0
  bound : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ᵐ x ∂volume, ‖ratio H x‖ ≤ k

public theorem Disk.oriented (h : Disk L R) (i : a ∈ ball (0:ℂ) R) :
    Oriented (L a) := by
  have l := mem_ball_zero_iff.mp i
  have p := pos_of_mem_ball i
  refine ⟨h.join i,(h.parts i).mono (fun _ t ↦ t.2),
    1/R*‖a‖,by positivity,?_,?_⟩
  · rw [one_div,← div_eq_inv_mul,div_lt_one p];exact l
  filter_upwards [h.agree i,h.holomorphic] with x m n
  rw [m]
  exact n.2 _ i

end Variation
end
end MandelbrotArea.Periods.Parapuzzle
