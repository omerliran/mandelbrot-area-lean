module

public import MandelbrotArea.SurgeryDilate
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
# Relating the least expansion of a real plane map to its exact distortion
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open scoped ComplexConjugate

variable {F : PlaneMap}

public lemma det_plane (F : PlaneMap) :
    F.det = (F 1).re * (F Complex.I).im - (F Complex.I).re * (F 1).im := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,Complex.coe_basisOneI]

public lemma real_columns (F : PlaneMap) (z : ℂ) :
    F z = z.re • F 1 + z.im • F Complex.I := by
  rw [← map_smul,← map_smul,← map_add]
  simp [Complex.real_smul]

public lemma crossing (F : PlaneMap) (x y : ℂ) :
    (conj (F x) * F y).im = F.det * (conj x * y).im := by
  rw [det_plane,real_columns F x, real_columns F y]
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

public lemma quarter_crossing (z : ℂ) : (conj z * (Complex.I*z)).im = ‖z‖^2 := by
  rw [mul_comm (conj z),mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add]

/-- Scaling convention for the inverse differential. -/
@[expose] public def Lower (F : PlaneMap) (s : ℝ) := ∀ z, ‖z‖ ≤ s * ‖F z‖

public lemma Lower.injective (e : Lower F s) : Injective F := by
  intro z w h
  have q := e (z-w)
  rw [map_sub,h,sub_self,norm_zero,mul_zero] at q
  exact sub_eq_zero.mp (norm_le_zero_iff.mp q)

public lemma Lower.surjective (e : Lower F s) : Surjective F :=
  LinearMap.surjective_of_injective (f:=F.toLinearMap) e.injective

/-- In two real dimensions a bound on the inverse operator norm gives a
bound on forward distortion times the *forward* Jacobian, with no loss. -/
public lemma Lower.distortion (e : Lower F s) (h : 0 ≤ s) :
    Dilatation F (s^2 * |F.det|) := by
  have u : ‖F‖ ≤ s * |F.det| := by
    refine F.opNorm_le_bound (by positivity) fun z ↦ ?_
    by_cases w : F z = 0
    · rw [w,norm_zero]
      positivity
    obtain ⟨y,b⟩ := e.surjective (Complex.I * F z)
    have d := crossing F z y
    rw [b,quarter_crossing] at d
    have t := Complex.abs_im_le_norm (conj z * y)
    rw [norm_mul,Complex.norm_conj] at t
    have v := e y
    rw [b,norm_mul,Complex.norm_I,one_mul] at v
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr w)
    rw [← sq,← abs_sq, d,abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_left
      (t.trans (mul_le_mul_of_nonneg_left v (norm_nonneg z))) (abs_nonneg _)) ?_
    exact le_of_eq (by ring)
  unfold Dilatation
  exact (pow_le_pow_left₀ (norm_nonneg _) u 2).trans_eq (by ring)

end
end MandelbrotArea.Periods.Surgery
