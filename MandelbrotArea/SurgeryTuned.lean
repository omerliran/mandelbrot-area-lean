module

public import MandelbrotArea.SurgeryCertificate
import Mathlib.Analysis.Complex.Liouville
import Ray.Analytic.Log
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
# An adjustable contour radius for the coefficient test
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Detector

open Renorm.Visits

/-- The loss can be adjusted to test a root closer to the outer contour.
Only the Cauchy radius r needs to be strictly inside the exclusion radius s. -/
public theorem flexible_bound (b : Control f n) (v : 0 < n) (p : 0 < r)
    (l : r < s) (q : s ≤ 1) (w : ∀ z, ‖z‖ < s → f z ≠ 0) (m : ℕ) :
    r^(m+1)*‖logarithmic f m‖ ≤
      (2*(n:ℝ)*r/(s-r))*((m:ℝ)+1) := by
  have h : AnalyticOnNhd ℂ f (ball 0 s) :=
    b.analytic.mono ((ball_subset_ball q).trans ball_subset_closedBall)
  have u : ∀ z ∈ ball (0:ℂ) s, f z ≠ 0 := fun z e ↦ w z (mem_ball_zero_iff.mp e)
  obtain ⟨g,a,_,t⟩ := h.exists_log u
  let G := fun z ↦ g z-g 0
  have o := p.trans l
  have e := mem_ball_self (x:=(0:ℂ)) o
  have y : (0:ℝ) < n := by exact_mod_cast v
  have d : AnalyticOnNhd ℂ G (ball 0 s) := fun z m ↦ (a z m).sub analyticAt_const
  have j (z) (k : z ∈ ball (0:ℂ) s) : (G z).re ≤ n := by
    have l₀ := b.bounded z (ball_subset_closedBall (ball_subset_ball q k))
    have z₀ := Real.log_le_log (norm_pos_iff.mpr (u _ k)) l₀
    rw [Real.log_mul (by positivity) (norm_ne_zero_iff.mpr b.nonzero),Real.log_pow,
      t z k,t _ e,Complex.norm_exp,Complex.norm_exp,Real.log_exp,Real.log_exp] at z₀
    unfold G
    rw [Complex.sub_re]
    linarith only [z₀,mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)) y.le]
  have c (z) (k : z ∈ sphere (0:ℂ) r) : ‖G z‖ ≤ 2*(n:ℝ)*r/(s-r) := by
    have x := mem_sphere_zero_iff_norm.mp k
    have b₀ := from_real o y d (sub_self _) j
      (mem_ball_zero_iff.mpr (show ‖z‖ < s from x.trans_lt l))
    rwa [dist_zero_left,x] at b₀
  have c₀ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (m+1) p
    (d.differentiableOn.diffContOnCl_ball (closedBall_subset_ball l)) c
  have c₁ : r^(m+1)*‖coeff G (m+1)‖ ≤ 2*(n:ℝ)*r/(s-r) := by
    rw [coeff,norm_div,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right c₀ (Nat.cast_nonneg (m+1).factorial)) (by positivity)).trans_eq ?_
    have t : 0 < ((m+1).factorial:ℝ) := by positivity
    field_simp
  rw [log_of_exp h a o t,norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_one,
    ← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  unfold G at c₁
  linarith only [mul_le_mul_of_nonneg_right c₁ (by positivity : 0 ≤ (m:ℝ)+1)]

/-- An alternative finite test accepting less variation. -/
@[expose] public def sensitive (f : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ m < 10*n, 4*(n:ℝ)*(m+1)*2^(m+1) < ‖logarithmic f m‖

public lemma signal.sensitive (u : signal f n) : Detector.sensitive f n := by
  obtain ⟨m,d,h⟩ := u
  have e : (2:ℝ) ≤ 4^(m+1) := by
    have v := pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) (Nat.succ_pos m : 1 ≤ m+1)
    norm_num only [pow_one] at v
    exact le_trans (by norm_num : (2:ℝ) ≤ 4) v
  refine ⟨m,d,lt_of_le_of_lt ?_ h⟩
  rw [show (8:ℝ)=4*2 by norm_num,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (n:ℝ)*(m+1)*2^(m+1))]

public theorem Control.sensitive (b : Control f n) (u : Detector.sensitive f n) :
    ∃ z, ‖z‖ < 3/4 ∧ f z = 0 := by
  obtain ⟨m,d,h⟩ := u
  by_contra! w
  have y := flexible_bound b (by omega) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (by norm_num) w m
  rw [one_div,inv_pow,inv_mul_eq_div,div_le_iff₀ (by positivity)] at y
  exact h.not_ge (y.trans_eq (by ring))

end Detector

end
end MandelbrotArea.Periods.Surgery
