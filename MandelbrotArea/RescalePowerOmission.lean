module

public import MandelbrotArea.RescalePowerApprox
public import MandelbrotArea.SurgeryHarnack
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Two estimates for a nonvanishing function inside an arbitrary parameter disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Powers
variable {C U₀ : ℝ}

public lemma inner (v : 0 < R) (p : 0 < δ) (w : (1+δ)*dist a c ≤ R) :
    a ∈ ball c R := by
  apply mem_ball.mpr
  by_contra! h
  linarith only [h,w,mul_pos p (v.trans_le h)]

/-- An analytic function bounded away from zero at the base
point stays bounded away from zero on each smaller disk. -/
public theorem floor (p : 0 < δ) (b : 0 < B) (v : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c a : ℂ} {R : ℝ} {f : ℂ → ℂ},
      0 < R → AnalyticOnNhd ℂ f (ball c R) →
      (∀ x ∈ ball c R, f x ≠ 0) → (∀ x ∈ ball c R, ‖f x‖ ≤ B) → ε ≤ ‖f c‖ →
      (1+δ)*dist a c ≤ R → η ≤ ‖f a‖ := by
  let Q := 1 + B/ε
  let J := Real.exp (2*Real.log Q*(1/δ))
  have t : 1 < Q := lt_add_of_pos_right 1 (div_pos b v)
  have d : 0 < J := Real.exp_pos _
  refine ⟨ε/J,by positivity,?_⟩
  intro c a R f q F u g h w
  have U : AnalyticOnNhd ℂ (fun x ↦ (f x)⁻¹) (ball c R) :=
    fun x e ↦ (F x e).inv (u x e)
  have V (x) (e : x ∈ ball c R) : 1 ≤ B * ‖(f x)⁻¹‖ := by
    rw [norm_inv,← div_eq_mul_inv]
    exact (one_le_div (norm_pos_iff.mpr (u x e))).mpr (g _ e)
  have W : B * ‖(f c)⁻¹‖ ≤ Q := by
    rw [norm_inv,← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left b.le v h).trans (le_add_of_nonneg_left zero_le_one)
  have T : dist c a ≤ 1/δ*(R-dist c a) := by
    rw [dist_comm,one_div,le_inv_mul_iff₀ p]
    linarith only [w]
  have S : ‖(f a)⁻¹‖ ≤ J * ‖(f c)⁻¹‖ :=
    Contacts.harnack (f:=fun x ↦ (f x)⁻¹) q b t U V W (inner q p w) T
  have a₀ := norm_pos_iff.mpr (u _ (inner q p w))
  have c₀ := v.trans_le h
  rw [norm_inv,norm_inv] at S
  field_simp at S
  rw [div_le_iff₀ d]
  linarith only [h,S]

public theorem small_near (p : 0 < δ) (B : ℝ) (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c a z : ℂ} {R : ℝ} {f : ℂ → ℂ}, 0 < R →
      AnalyticOnNhd ℂ f (ball c R) → (∀ x ∈ ball c R, f x ≠ z) →
      (∀ x ∈ ball c R, ‖f x‖ ≤ B) → dist (f c) z < η →
      (1+δ)*dist a c ≤ R → dist (f a) (f c) < ε := by
  let β := 1/(1+δ)
  have h : 0 ≤ β := by unfold β; positivity
  have y : β < 1 := by unfold β; rw [div_lt_one (by positivity)];linarith only [p]
  obtain ⟨σ,q,F⟩ := Surgery.Terminal.small_value h y (half_pos e) (2*B+1)
  refine ⟨min σ (min 1 (ε/2)),by positivity,?_⟩
  intro c a z R f P u g k t w
  rw [lt_min_iff,lt_min_iff] at t
  have X : ‖z‖ < B+1 := by
    have r := norm_sub_norm_le z (f c)
    rw [← dist_eq_norm,dist_comm] at r
    linarith only [r,t.2.1,k _ (mem_ball_self P)]
  have v : a ∈ closedBall c (β*R) := by
    rw [mem_closedBall,show β = 1/(1+δ) from rfl,one_div,le_inv_mul_iff₀ (by positivity)]
    exact w
  have K : ‖f a-z‖ < ε/2 := F (f:=fun x ↦ f x-z) P
    (fun x l ↦ (u x l).sub analyticAt_const) (fun x l ↦ sub_ne_zero.mpr (g x l))
    (fun x l ↦ (norm_sub_le _ _).trans_lt (by linarith only [X,k x l]))
    (by rw [← dist_eq_norm];exact t.1) v
  rw [← dist_eq_norm] at K
  linarith only [K,t.2.2,dist_triangle_right (f a) (f c) z]

end Powers

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
