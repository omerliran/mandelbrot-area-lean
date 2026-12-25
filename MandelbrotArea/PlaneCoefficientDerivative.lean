module

public import MandelbrotArea.PlaneCoefficientMotion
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
# Quantitative separation from real directions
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

public lemma direction (d : HasFDerivAt f D₀ x) (v : ℂ) :
    Tendsto (fun r : ℝ ↦ r⁻¹ • (f (x + r • v) - f x)) (𝓝[≠] 0) (𝓝 (D₀ v)) := by
  have h : HasDerivAt (fun r : ℝ ↦ x + r • v) v 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have u : HasFDerivAt f D₀ (x + (0:ℝ) • v) := by simpa
  simpa only [comp_apply,zero_add,zero_smul,add_zero] using
    (u.comp_hasDerivAt 0 h).tendsto_slope_zero

public lemma angle_eq (d : HasFDerivAt f D₀ x) (n : D₀ 1 ≠ 0) :
    angle f x = D₀ I / D₀ 1 := by
  have t := (direction d I).div (direction d 1) n
  have q : Tendsto (turn f x) (𝓝[≠] (0:ℝ)) (𝓝 (D₀ I / D₀ 1)) := by
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with r i
    have b : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr i
    simp only [turn,Complex.real_smul,Complex.ofReal_inv]
    exact mul_div_mul_left _ _ (inv_ne_zero b)
  exact (q.mono_left (Ultrafilter.of_le _)).limUnder_eq

public lemma one_point (h : DifferentiableAt ℝ H₁ x)
    (k : DifferentiableAt ℝ H₁.symm (H₁ x)) : fderiv ℝ H₁ x 1 ≠ 0 := by
  have u := (k.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  have v : (H₁.symm : ℂ → ℂ) ∘ H₁ = id := by funext z;exact H₁.symm_apply_apply z
  rw [v,fderiv_id] at u
  have t := DFunLike.congr_fun u (1:ℂ)
  intro m
  simp [m] at t

public lemma lower (d : HasFDerivAt f D₀ x) (n : D₀ 1 ≠ 0)
    (u : ∀ y z, dist x y ≤ dist x z → dist (f x) (f y) ≤ C * dist (f x) (f z)) :
    1 ≤ C * |(angle f x).im| := by
  let a := angle f x
  let y := I - (a.re:ℂ)
  have i : 1 ≤ ‖y‖ := by simpa [y] using Complex.im_le_norm y
  have e : D₀ y = (a.im:ℂ) * I * D₀ 1 := by
    have q : D₀ I = a * D₀ 1 := (div_eq_iff n).mp (angle_eq d n).symm
    have b : (a.re:ℂ) = a.re • (1:ℂ) := by simp
    rw [show y = I - a.re • (1:ℂ) by rw [← b],map_sub,map_smul,Complex.real_smul,q]
    linear_combination -(D₀ 1) * a.re_add_im
  have j : ‖D₀ 1‖ ≤ C * ‖D₀ y‖ := by
    apply le_of_tendsto_of_tendsto (direction d 1).norm ((direction d y).norm.const_mul C)
    filter_upwards with r
    simp only [norm_smul]
    rw [mul_left_comm C]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← dist_eq_norm,← dist_eq_norm,dist_comm _ (f x),dist_comm _ (f x)]
    apply u
    rw [dist_comm,dist_comm x,dist_eq_norm,dist_eq_norm,add_sub_cancel_left,
      add_sub_cancel_left,norm_smul,norm_smul,norm_one,mul_one]
    exact le_mul_of_one_le_right (norm_nonneg _) i
  rw [e,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,← mul_assoc] at j
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.mpr n)

end Variation
end
end MandelbrotArea.Periods.Parapuzzle
