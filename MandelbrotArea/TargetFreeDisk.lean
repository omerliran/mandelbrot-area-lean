module

public import MandelbrotArea.FastConvergence
public import MandelbrotArea.LogVariation
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Growth of the repeated-return quotient in disks missing both target types
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnRatio
noncomputable section


open ReturnJet
variable {a c z : ℂ} {n k : ℕ} {r : ℝ}

public lemma ratio_bound (s : a ∈ exceptional) (n k : ℕ) :
    ‖ratio n (k+1) a‖ ≤ 16*6^n := by
  have b := stage_bound s.1 n (k+2)
  rw [stage,← iterate_mul,multiple,norm_mul] at b
  have h := return_lower s n
  rw [div_div,div_lt_iff₀ (by positivity)] at h
  apply le_of_mul_le_mul_left _ (show 0 < ‖critical n a‖ from
    lt_trans (by positivity) (return_lower s n))
  linarith only [b,h]

public lemma free_ratio (s : a ∈ exceptional) (p : 0 < r)
    (d : ∀ c ∈ ball a r, ¬Target n k c) (v : z ∈ ball a (Rigidity.safe r)) :
    ‖ratio n (k+1) z‖ ≤ Real.exp (33+12*(n:ℝ)) := by
  let f := fun c ↦ -ratio n (k+1) c
  have u : AnalyticOnNhd ℂ f (ball a r) := fun x _ ↦ (analytic _ _ x).neg
  have w (x) (m : x ∈ ball a r) := not_or.mp (mt target_iff.mpr (d x m))
  obtain ⟨g,b,_,e⟩ := u.exists_log fun x m ↦ neg_ne_zero.mpr (w x m).1
  have y := Rigidity.slow b p (fun x m h ↦ (w x m).2 (neg_eq_iff_eq_neg.mp
    ((e x m).trans h))) v
  have t (x) (m : x ∈ ball a r) : ‖ratio n (k+1) x‖ = Real.exp (g x).re := by
    rw [← norm_neg,← Complex.norm_exp]
    exact congrArg norm (e x m)
  have h := ratio_bound s n k
  rw [t _ (mem_ball_self p),← Real.log_le_log_iff (Real.exp_pos _) (by positivity),
    Real.log_exp,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
  have q := Complex.re_le_norm (g z-g a)
  rw [Complex.sub_re] at q
  rw [t _ (Rigidity.safe_sub p v),Real.exp_le_exp]
  have t₁ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)
  have t₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show (0:ℝ) < 6 by norm_num)) (Nat.cast_nonneg (α:=ℝ) n)
  rcases le_total 0 (g a).re with l|l
  · rw [abs_of_nonneg l] at y
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [abs_of_nonpos l] at y
  linarith [Nat.cast_nonneg (α:=ℝ) n]

public theorem free_bound (s : a ∈ exceptional) (p : 0 < r)
    (d : ∀ c ∈ ball a r, ¬Target n k c) (v : z ∈ ball a (Rigidity.safe r)) :
    ‖(quad z)^[(n+1)*(k+2)] 0‖ ≤ ‖critical n z‖ * Real.exp (33+12*(n:ℝ)) := by
  rw [multiple,norm_mul]
  exact mul_le_mul_of_nonneg_left (free_ratio s p d v) (norm_nonneg _)

end
end MandelbrotArea.Periods.ReturnRatio
