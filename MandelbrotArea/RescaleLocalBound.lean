module

public import MandelbrotArea.RescaleZoom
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# Variable-scale lower bound and automatic normalization
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

@[expose] public def Control (f : ℂ → ℂ) (a : ℂ) (R b A : ℝ) :=
  ‖f a‖ ≤ A*b ∧ R*‖deriv f a‖ ≤ A*b

@[expose] public def Floor (f : ℂ → ℂ) (z : ℂ) (R b A : ℝ) :=
  b^2 ≤ A * R * ‖deriv f z‖ * (b + ‖f z‖)

public lemma large_one (y : Real.exp 10 ≤ A) : 1 ≤ A :=
  (Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 10)).trans y

public lemma adjust (v : 1 ≤ A) (q : 0 < b) (p : 0 < R)
    (w : b^2 ≤ A*R*s*(b+d)) (l : 0 ≤ s) :
    Real.exp (-5*Real.log A) ≤ R*s/(A^2*b) * (1 + d/(A^2*b)) := by
  have y := one_pos.trans_le v
  rw [show -5*Real.log A = -((5:ℕ)*Real.log A) by norm_num,Real.exp_neg,
    Real.exp_nat_mul,Real.exp_log y]
  have t : b ≤ A^2*b := le_mul_of_one_le_left q.le (one_le_pow₀ v)
  field_simp
  linarith only [w,mul_le_mul_of_nonneg_left t (show 0 ≤ A*R*s by positivity)]

public theorem normalize (u : AnalyticOnNhd ℂ f univ) (p : 0 < R) (q : 0 < b)
    (y : Real.exp 10 ≤ A) (t : Control f a R b A)
    (w : ∀ z ∈ closedBall a R, Floor f z R b A) :
    Normalized (zoom f a R (A^2*b)) 0 (Real.log A) := by
  have v := large_one y
  have l := one_pos.trans_le v
  have d : 0 < A^2*b := by positivity
  refine ⟨(Real.le_log_iff_exp_le l).mpr y,zoom_ana u,?_,?_,?_⟩
  · rw [zoom_value d,mul_zero,add_zero,div_le_one d]
    exact t.1.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ v (by decide : 2 ≠ 0)) q.le)
  · rw [zoom_slope u p d,mul_zero,add_zero,Real.exp_neg,Real.exp_log l,div_le_iff₀ d]
    exact t.2.trans_eq (by field_simp)
  intro z m
  rw [zoom_value d,zoom_slope u p d]
  exact adjust v q p (w _ (zoom_disk p m)) (norm_nonneg _)

public lemma Budget.bounded (h : Budget f a A) (m : dist x a ≤ step) :
    ‖f x‖ ≤ 3 := by
  have t : ‖f x - f a‖ ≤ 2 * ‖x - a‖ :=
    (convex_closedBall a step).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (h.ana z (mem_univ _)).differentiableAt)
      (fun _ v ↦ (h.slope (mem_closedBall.mp v)).le)
      (mem_closedBall_self step_pos.le) (mem_closedBall.mpr m)
  rw [← dist_eq_norm x a] at t
  linarith only [t,m,h.value,step_small,norm_sub_norm_le (f x) (f a)]

public lemma Normalized.bounded (h : Normalized f a A) (m : dist x a ≤ step) :
    ‖f x‖ ≤ 3 := h.budget.bounded m

public theorem extend (u : AnalyticOnNhd ℂ f univ) (p : 0 < R) (q : 0 < b)
    (y : Real.exp 10 ≤ A) (t : Control f a R b A)
    (w : ∀ z ∈ closedBall a R, Floor f z R b A) (e : dist x a ≤ step*R) :
    Control f x R b (3*A^2) := by
  have l := one_pos.trans_le (large_one y)
  have d : 0 < A^2*b := by positivity
  have h := normalize u p q y t w
  obtain ⟨z,v,j⟩ := zoom_point p e
  have v' := h.bounded v
  have k := h.slope v
  rw [zoom_value d,j,div_le_iff₀ d] at v'
  rw [zoom_slope u p d,j,div_lt_iff₀ d] at k
  exact ⟨by linarith only [v'],by linarith only [k,d]⟩

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
