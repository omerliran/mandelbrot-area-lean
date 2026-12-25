module

public import MandelbrotArea.WeakSpatialAffine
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
# A shrinking disk bound for the discrepancy of derivatives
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

public lemma Test.mass (h : Test φ x r C) (p : 0 < r) :
    volume.real (closedBall x r) / 4 ≤ ‖∫ z in closedBall x r, φ z‖ := by
  have k := isCompact_closedBall x r
  have i : IntegrableOn φ (closedBall x r) volume :=
    h.smooth.continuous.continuousOn.integrableOn_compact k
  have d : IntegrableOn (fun z ↦ (φ z).re) (closedBall x r) volume :=
    (Complex.continuous_re.comp h.smooth.continuous).continuousOn.integrableOn_compact k
  have b : closedBall x (r/2) ⊆ closedBall x r := closedBall_subset_closedBall (half_le_self p.le)
  have e := setIntegral_mono_set d (Eventually.of_forall (fun z ↦ h.lower z))
    (Eventually.of_forall fun _ a ↦ b a)
  have l : (∫ z in closedBall x (r/2), (φ z).re) = volume.real (closedBall x (r/2)) := by
    calc
      _ = ∫ _ : ℂ in closedBall x (r/2), (1:ℝ) := by
        exact setIntegral_congr_fun measurableSet_closedBall (fun z m ↦ by rw [h.core z m];rfl)
      _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_one]
  have j : (∫ z in closedBall x r, (φ z).re) = (∫ z in closedBall x r, φ z).re :=
    integral_re i
  rw [l,j,Motion.area x (half_pos p)] at e
  rw [Motion.area x p]
  exact le_trans (le_of_eq (by ring)) (e.trans (Complex.re_le_norm _))

public lemma difference (a : Weak f g) (d : Continuous f) (u : LocallyIntegrable g volume)
    (h : Test φ x r C) (D : ℂ →L[ℝ] ℂ) :
    (dz D - g x) * (∫ z in closedBall x r, φ z) =
      (∫ z in closedBall x r, (f z - (f x + D (z-x))) * part φ z) +
      (∫ z in closedBall x r, (g z - g x) * φ z) := by
  have k := isCompact_closedBall x r
  have m : Continuous (fun z ↦ f x + D (z-x)) := by fun_prop
  have e := h.smooth.continuous
  simp_rw [sub_mul]
  rw [integral_sub (f:=fun z ↦ f z * part φ z) (g:=fun z ↦ (f x + D (z-x))*part φ z) ((d.mul h.cont).continuousOn.integrableOn_compact k)
      ((m.mul h.cont).continuousOn.integrableOn_compact k),
    integral_sub (g:=fun z ↦ g x * φ z) ((u.mul_continuous e).integrableOn_isCompact k)
      ((continuous_const.mul e).continuousOn.integrableOn_compact k),
    a.ball h,(affine D (f x) x).ball h,integral_const_mul,integral_const_mul]
  ring

public lemma estimate (a : Weak f g) (d : Continuous f) (u : LocallyIntegrable g volume)
    (h : Test φ x r C) (p : 0 < r)
    (v : ∀ z ∈ closedBall x r, ‖f z - (f x + D₀ (z-x))‖ ≤ ε*r) :
    ‖dz D₀ - g x‖ / 4 ≤ ε * C + ⨍ z in closedBall x r, ‖g z - g x‖ := by
  have k := isCompact_closedBall x r
  have m : 0 < volume.real (closedBall x r) := by rw [Motion.area x p];positivity
  have l : ‖∫ z in closedBall x r, (f z - (f x + D₀ (z-x))) * part φ z‖ ≤
      ε * C * volume.real (closedBall x r) := by
    apply norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
    intro z i
    rw [norm_mul]
    exact (mul_le_mul (v z i) (h.bound z) (norm_nonneg _)
      ((norm_nonneg _).trans (v z i))).trans_eq (by field_simp)
  have b : LocallyIntegrable (fun z ↦ g z - g x) volume :=
    u.sub (continuous_const.locallyIntegrable)
  have n : ‖∫ z in closedBall x r, (g z - g x) * φ z‖ ≤
      ∫ z in closedBall x r, ‖g z - g x‖ := by
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      ((b.mul_continuous h.smooth.continuous).integrableOn_isCompact k).norm
      (b.integrableOn_isCompact k).norm measurableSet_closedBall ?_)
    intro z _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (h.upper z)
  apply le_of_mul_le_mul_right _ m
  rw [setAverage_eq,smul_eq_mul,add_mul,← div_eq_inv_mul,div_mul_cancel₀ _ m.ne',
    div_mul_eq_mul_div,mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left (h.mass p) (norm_nonneg _)).trans
  rw [← norm_mul,difference a d u h]
  exact (norm_add_le _ _).trans (add_le_add l n)

end Spatial
end
end MandelbrotArea.Periods.Parapuzzle
