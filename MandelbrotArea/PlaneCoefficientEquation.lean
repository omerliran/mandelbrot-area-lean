module

public import MandelbrotArea.PlaneCoefficientSide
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
# A common analytic Beltrami coefficient for a plane motion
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

/-- The Cayley transform of the normalized pair of spatial directions. -/
@[expose] public def coeff (f : ℂ → ℂ) (x : ℂ) :=
  (I - angle f x) / (I + angle f x)

public lemma denominator (u : 0 < a.im) : I + a ≠ 0 := by
  intro h
  have m := congrArg Complex.im h
  simp only [Complex.add_im,Complex.I_im,Complex.zero_im] at m
  linarith

public lemma small (u : 0 < a.im) : ‖(I-a)/(I+a)‖ < 1 := by
  rw [norm_div,div_lt_one (norm_pos_iff.mpr (denominator u))]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im]
  nlinarith

public lemma Disk.zero (h : Disk L R) (x : ℂ) : coeff (L 0) x = 0 := by
  rw [coeff,h.base,sub_self,zero_div]

/-- A common holomorphic representative at almost every base point,
with a distortion estimate using the full parameter radius. -/
public theorem Disk.holomorphic (h : Disk L R) :
    ∀ᵐ x ∂volume, AnalyticOnNhd ℂ (fun t ↦ coeff (L t) x) (ball 0 R) ∧
      ∀ t ∈ ball (0:ℂ) R, ‖coeff (L t) x‖ ≤ 1/R * ‖t‖ := by
  filter_upwards [h.upper] with x l
  have a : AnalyticOnNhd ℂ (fun t ↦ coeff (L t) x) (ball 0 R) :=
    fun t i ↦ (analyticAt_const.sub (h.angle x t i)).div
      (analyticAt_const.add (h.angle x t i)) (denominator (l t i))
  refine ⟨a,fun t i ↦ ?_⟩
  have m : MapsTo (fun t ↦ coeff (L t) x) (ball 0 R) (closedBall (coeff (L 0) x) 1) := by
    rw [h.zero]
    exact fun t i ↦ mem_closedBall_zero_iff.mpr (small (l t i)).le
  have e := Complex.dist_le_div_mul_dist_of_mapsTo_ball a.differentiableOn m i
  rwa [h.zero,dist_zero_right,dist_zero_right] at e

public lemma equation (d : HasFDerivAt f D₀ x) (n : D₀ 1 ≠ 0)
    (i : 0 < (angle f x).im) :
    db D₀ = coeff f x * dz D₀ ∧ dz D₀ ≠ 0 := by
  have u := denominator i
  have m := (div_eq_iff n).mp (angle_eq d n).symm
  have q : db D₀ = coeff f x * dz D₀ := by
    rw [coeff,div_mul_eq_mul_div,eq_div_iff u,db,dz,m]
    linear_combination (D₀ 1) * angle f x * Complex.I_mul_I
  refine ⟨q,fun v ↦ n ?_⟩
  rw [split D₀ 1,q,v];simp

public theorem Disk.parts (h : Disk L R) (i : a ∈ ball (0:ℂ) R) :
    ∀ᵐ x ∂volume, db (fderiv ℝ (L a) x) = coeff (L a) x * dz (fderiv ℝ (L a) x) ∧
      dz (fderiv ℝ (L a) x) ≠ 0 := by
  filter_upwards [(h.join i).ae_both,h.upper] with x j k
  exact equation j.1.hasFDerivAt (one_point j.1 j.2) (k a i)

end Variation
end
end MandelbrotArea.Periods.Parapuzzle
