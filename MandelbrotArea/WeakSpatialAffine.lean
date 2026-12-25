module

public import MandelbrotArea.WeakSpatialTest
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
# Testing the affine tangent by integration by parts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Spatial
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

/-- The distributional identity for the complex derivative component.
We test only against smooth compactly supported functions. -/
@[expose] public def Weak (f g : ℂ → ℂ) : Prop :=
  ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    (∫ z, f z * part φ z) = -∫ z, g z * φ z

public lemma Test.compact (h : Test φ x r C) : HasCompactSupport φ :=
  .intro (isCompact_closedBall x r) h.vanish

public lemma Test.out (h : Test φ x r C) (z : ℂ) (i : z ∉ closedBall x r) :
    part φ z = 0 := by
  have e : φ =ᶠ[𝓝 z] fun _ ↦ 0 :=
    (isClosed_closedBall.isOpen_compl.eventually_mem i).mono fun _ k ↦ h.vanish _ k
  simp [part,e.fderiv_eq,dz]

public lemma Test.cont (h : Test φ x r C) : Continuous (part φ) := by
  have d := h.smooth.continuous_fderiv (by simp)
  exact ((d.clm_apply continuous_const).sub
    (continuous_const.mul (d.clm_apply continuous_const))).div_const _

public lemma Weak.ball (a : Weak f g) (h : Test φ x r C) :
    (∫ z in closedBall x r, f z * part φ z) = -∫ z in closedBall x r, g z * φ z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z i ↦ by rw [h.out z i,mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z i ↦ by rw [h.vanish z i,mul_zero])]
  exact a _ h.smooth h.compact

public lemma affine (D : ℂ →L[ℝ] ℂ) (a x : ℂ) :
    Weak (fun z ↦ a + D (z-x)) (fun _ ↦ dz D) := by
  intro φ s k
  let L := fun z ↦ a + D (z-x)
  have d (z) : HasFDerivAt L D z := by
    have l := (D.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜:=ℝ) z).sub_const x)).const_add a
    rw [ContinuousLinearMap.comp_id] at l
    exact l
  have c : Continuous L := continuous_iff_continuousAt.mpr fun z ↦ (d z).continuousAt
  have p := s.continuous_fderiv (by simp)
  have i (v : ℂ) : Integrable (fun z ↦ L z * fderiv ℝ φ z v) volume :=
    (c.mul (p.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (((k.fderiv ℝ).comp_left (g:=fun e : ℂ →L[ℝ] ℂ ↦ e v) rfl).mul_left (f:=L))
  have j (v : ℂ) : (∫ z, L z * fderiv ℝ φ z v) = -(D v * ∫ z, φ z) := by
    have m : Integrable (fun z ↦ fderiv ℝ L z v * φ z) volume := by
      simp_rw [fun z ↦ (d z).fderiv]
      exact (s.continuous.integrable_of_hasCompactSupport k).const_mul _
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable m (i v)
      ((c.mul s.continuous).integrable_of_hasCompactSupport k.mul_left)
      (fun z _ ↦ (d z).differentiableAt) (fun z _ ↦ s.differentiable (by simp) z)]
    simp_rw [fun z ↦ (d z).fderiv,integral_const_mul]
  change (∫ z, L z * part φ z) = _
  have e (z) : L z * part φ z =
      (L z * fderiv ℝ φ z 1 - I * (L z * fderiv ℝ φ z I))/2 := by unfold part dz;ring
  simp_rw [e]
  rw [integral_div,integral_sub (i 1) ((i I).const_mul I),integral_const_mul,
    j,j,integral_const_mul]
  unfold dz
  ring

end Spatial
end
end MandelbrotArea.Periods.Parapuzzle
