module

public import MandelbrotArea.RescaleLocalBound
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
# Propagation with cubic loss at large values of the holomorphic map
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

/-- Values are measured in units of b, distances in units of R. -/
@[expose] public def CubicFloor (f : ℂ → ℂ) (z : ℂ) (R b A : ℝ) :=
  b^4 ≤ A * R * ‖deriv f z‖ * (b + ‖f z‖)^3

public lemma cubic_adjust (v : 1 ≤ A) (q : 0 < b) (p : 0 < R)
    (w : b^4 ≤ A*R*s*(b+d)^3) (l : 0 ≤ s) (e : 0 ≤ d) :
    Real.exp (-9*Real.log A) ≤ R*s/(A^2*b) * (1 + d/(A^2*b))^3 := by
  have y := one_pos.trans_le v
  rw [show -9*Real.log A = -((9:ℕ)*Real.log A) by norm_num,Real.exp_neg,
    Real.exp_nat_mul,Real.exp_log y]
  have t : b ≤ A^2*b := le_mul_of_one_le_left q.le (one_le_pow₀ v)
  have u := w.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_left t d) 3) (by positivity))
  field_simp
  linarith only [u]

public lemma cubic_budget (u : AnalyticOnNhd ℂ f univ) (p : 10 ≤ A)
    (q : ‖f a‖ ≤ 1) (j : ‖deriv f a‖ ≤ Real.exp (-A))
    (w : ∀ z ∈ closedBall a 1, Real.exp (-9*A) ≤ ‖deriv f z‖*(1+‖f z‖)^3) :
    Budget f a A := by
  have c : a ∈ small f a :=
    ⟨mem_closedBall_self zero_le_one,j.trans
      (Real.exp_le_one_iff.mpr (by linarith only [p]))⟩
  have o {z} (v : z ∈ small f a) : 0 < ‖deriv f z‖ :=
    pos_of_mul_pos_left ((Real.exp_pos _).trans_le (w z v.1)) (by positivity)
  refine ⟨p,u,c,q,o,?_,?_⟩
  · have v := Real.log_le_log (o c) j
    rw [Real.log_exp] at v
    linarith only [v]
  intro z v _
  have t : 0 < 1+‖f z‖ := by positivity
  have e := Real.log_le_log (Real.exp_pos _) (w z v.1)
  rw [Real.log_exp,Real.log_mul (o v).ne' (pow_ne_zero _ t.ne'),Real.log_pow] at e
  norm_num at e
  linarith only [e,p,Real.log_le_sub_one_of_pos t,sq_nonneg (‖f z‖-3/2)]

public theorem cubic_normalize (u : AnalyticOnNhd ℂ f univ) (p : 0 < R) (q : 0 < b)
    (y : Real.exp 10 ≤ A) (t : Control f a R b A)
    (w : ∀ z ∈ closedBall a R, CubicFloor f z R b A) :
    Budget (zoom f a R (A^2*b)) 0 (Real.log A) := by
  have v := large_one y
  have l := one_pos.trans_le v
  have d : 0 < A^2*b := by positivity
  apply cubic_budget (zoom_ana u) ((Real.le_log_iff_exp_le l).mpr y)
  · rw [zoom_value d,mul_zero,add_zero,div_le_one d]
    exact t.1.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ v (by decide : 2 ≠ 0)) q.le)
  · rw [zoom_slope u p d,mul_zero,add_zero,Real.exp_neg,Real.exp_log l,div_le_iff₀ d]
    exact t.2.trans_eq (by field_simp)
  intro z m
  rw [zoom_value d,zoom_slope u p d]
  exact cubic_adjust v q p (w _ (zoom_disk p m)) (norm_nonneg _) (norm_nonneg _)

public theorem cubic_extend (u : AnalyticOnNhd ℂ f univ) (p : 0 < R) (q : 0 < b)
    (y : Real.exp 10 ≤ A) (t : Control f a R b A)
    (w : ∀ z ∈ closedBall a R, CubicFloor f z R b A) (e : dist x a ≤ step*R) :
    Control f x R b (3*A^2) := by
  have l := one_pos.trans_le (large_one y)
  have d : 0 < A^2*b := by positivity
  have h := cubic_normalize u p q y t w
  obtain ⟨z,v,j⟩ := zoom_point p e
  have v' := h.bounded v
  have k := h.slope v
  rw [zoom_value d,j,div_le_iff₀ d] at v'
  rw [zoom_slope u p d,j,div_lt_iff₀ d] at k
  exact ⟨by linarith only [v'],by linarith only [k,d]⟩

public lemma CubicFloor.raise (t : CubicFloor f z R b A)
    (p : 0 < b) (q : 0 < R) (u : A ≤ B) : CubicFloor f z R b B := by
  unfold CubicFloor at t ⊢
  exact t.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u q.le)
      (norm_nonneg _)) (by positivity))

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
