module

public import MandelbrotArea.FixedMotionJet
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
# Fixed-scale tests for recovering the spatial derivative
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

/-- The holomorphic derivative component of a complex-valued test. -/
@[expose] public def part (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  dz (fderiv ℝ f x)

public lemma part_le (f : ℂ → ℂ) (x : ℂ) : ‖part f x‖ ≤ ‖fderiv ℝ f x‖ := by
  rw [part,dz,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  apply ((add_le_add ((fderiv ℝ f x).le_opNorm 1) ((fderiv ℝ f x).le_opNorm I))).trans
  rw [Complex.norm_I,norm_one];linarith

/-- A compactly supported test with a flat core. The derivative
estimate is uniform after rescaling by the radius. -/
public structure Test (φ : ℂ → ℂ) (x : ℂ) (r C : ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  lower : ∀ z, 0 ≤ (φ z).re
  upper : ∀ z, ‖φ z‖ ≤ 1
  core : ∀ z ∈ closedBall x (r/2), φ z = 1
  vanish : ∀ z ∉ closedBall x r, φ z = 0
  bound : ∀ z, ‖part φ z‖ ≤ C / r

public lemma tests : ∃ C : ℝ, 0 < C ∧ ∀ (x : ℂ) (r : ℝ), 0 < r → ∃ φ, Test φ x r C := by
  let a : ContDiffBump (0:ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let b := fun z ↦ (a z : ℂ)
  have h : ContDiff ℝ (⊤ : ℕ∞) b := Complex.ofRealCLM.contDiff.comp a.contDiff
  have k : HasCompactSupport b := a.hasCompactSupport.comp_left (g:=Complex.ofReal) rfl
  obtain ⟨C,e⟩ := (k.fderiv ℝ).exists_bound_of_continuous (h.continuous_fderiv (by simp))
  have p := (norm_nonneg _).trans (e 0)
  refine ⟨C+1,by positivity,?_⟩
  intro x r u
  let A := fun z : ℂ ↦ r⁻¹ • (z - x)
  have d (z) : HasFDerivAt A (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id (𝕜:=ℝ) z).sub_const x).const_smul r⁻¹
  have s (z) : ‖A z‖ = dist z x / r := by
    simp [A,Real.norm_eq_abs,abs_of_pos u,dist_eq_norm,div_eq_inv_mul]
  refine ⟨b ∘ A,h.comp (by unfold A;fun_prop),fun z ↦ a.nonneg,?_,?_,?_,?_⟩
  · intro z
    simpa [b,Real.norm_eq_abs,abs_of_nonneg a.nonneg] using (a.le_one (x:=A z))
  · intro z i
    have m : A z ∈ closedBall (0:ℂ) a.rIn := by
      rw [mem_closedBall_zero_iff,s,div_le_iff₀ u]
      change dist z x ≤ 1 / 2 * r
      linarith [mem_closedBall.mp i]
    simp [b,a.one_of_mem_closedBall m]
  · intro z i
    have m : a.rOut ≤ dist (A z) 0 := by
      rw [dist_zero_right,s,le_div_iff₀ u]
      exact (one_mul r).le.trans (lt_of_not_ge (mt mem_closedBall.mpr i)).le
    simp [b,a.zero_of_le_dist m]
  intro z
  apply (part_le _ _).trans
  rw [((h.differentiable (by simp) (A z)).hasFDerivAt.comp z (d z)).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos u,ContinuousLinearMap.norm_id,mul_one,
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((e _).trans (le_add_of_nonneg_right zero_le_one))
    (by positivity)

end Spatial
end
end MandelbrotArea.Periods.Parapuzzle
