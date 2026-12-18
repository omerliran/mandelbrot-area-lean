module

public import MandelbrotArea.SurgeryRuns
import Ray.Misc.Complex
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Dilatation under complex rescaling and real-linear composition
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

public abbrev PlaneMap := ℂ →L[ℝ] ℂ

/-- The operator inequality also allows a vanishing real differential. -/
@[expose] public def Dilatation (A : PlaneMap) (B : ℝ) := ‖A‖^2 ≤ B * |A.det|

variable {F G : PlaneMap}

public lemma det_comp (F G : PlaneMap) : (F.comp G).det = F.det * G.det :=
  LinearMap.det_comp F.toLinearMap G.toLinearMap

public lemma complex_slope {a : ℂ} (d : HasDerivAt f a x) :
    fderiv ℝ f x = a • ContinuousLinearMap.id ℝ ℂ := by
  rw [(d.hasFDerivAt.restrictScalars ℝ).fderiv]
  ext t
  simp [mul_comm]

public lemma det_scale (a : ℂ) :
    (a • ContinuousLinearMap.id ℝ ℂ).det = ‖a‖^2 := by
  have d : HasDerivAt (fun z : ℂ ↦ a*z) a 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).const_mul a
  rw [← complex_slope d, Complex.fderiv_det d.differentiableAt, d.deriv]

public lemma det_rescale (a : ℂ) (F : PlaneMap) : (a • F).det = ‖a‖^2 * F.det := by
  have e : a • F = (a • ContinuousLinearMap.id ℝ ℂ).comp F := rfl
  rw [e,det_comp,det_scale]

public lemma Dilatation.scale (u : Dilatation F B) (a : ℂ) : Dilatation (a • F) B := by
  unfold Dilatation
  rw [norm_smul,det_rescale,abs_mul,abs_sq,mul_pow,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left u (sq_nonneg _)

public lemma scale_iff (e : a ≠ 0) : Dilatation (a • F) B ↔ Dilatation F B := by
  refine ⟨fun d ↦ ?_,fun d ↦ d.scale _⟩
  simpa only [inv_smul_smul₀ e] using d.scale a⁻¹

public lemma Dilatation.one : Dilatation (ContinuousLinearMap.id ℝ ℂ) 1 := by
  simp [Dilatation,ContinuousLinearMap.det]

public lemma Dilatation.holomorphic (d : DifferentiableAt ℂ f x) :
    Dilatation (fderiv ℝ f x) 1 := by
  rw [complex_slope d.hasDerivAt]
  exact one.scale _

public lemma Dilatation.mono (u : Dilatation F B) (l : B ≤ M) :
    Dilatation F M :=
  le_trans u (mul_le_mul_of_nonneg_right l (abs_nonneg _))

public lemma Dilatation.comp (u : Dilatation F B) (v : Dilatation G M) :
    Dilatation (F.comp G) (B*M) := by
  unfold Dilatation at *
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (F.opNorm_comp_le G) 2) ?_
  rw [det_comp,abs_mul,mul_pow,mul_mul_mul_comm B M]
  exact mul_le_mul u v (sq_nonneg _) (le_trans (sq_nonneg _) u)

public lemma Dilatation.compose (d : DifferentiableAt ℝ f (g x))
    (e : DifferentiableAt ℝ g x)
    (u : Dilatation (fderiv ℝ f (g x)) B) (v : Dilatation (fderiv ℝ g x) M) :
    Dilatation (fderiv ℝ (f ∘ g) x) (B*M) := by
  rw [fderiv_comp x d e]
  exact u.comp v

end
end MandelbrotArea.Periods.Surgery
