module

public import MandelbrotArea.CrossAnnulus
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elementary outer bounds for a multiplier chart

Only the polynomial cycle equations are used on the outside.
The exponential bound for the center derivative will cost a
logarithm of the period after interpolation.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace Dirichlet
variable {c z : ℂ} {q : ℕ}

private lemma escapes (a : 6 < ‖c‖) (b : ‖c‖/2 ≤ ‖z‖) :
    ‖z‖ < ‖quad c z‖ := by
  have e := norm_sub_norm_le (z^2) (-c)
  rw [norm_pow,norm_neg,sub_neg_eq_add] at e
  unfold quad
  nlinarith

public lemma periodic_size (a : 6 < ‖c‖) (p : 0 < q) (h : IsPeriodicPt (quad c) q z) :
    3/2 < ‖z‖ := by
  by_contra! k
  have v := norm_sub_norm_le c (-(z^2))
  rw [norm_neg,norm_pow,sub_neg_eq_add,add_comm c] at v
  have t : ‖c‖/2 ≤ ‖quad c z‖ := by unfold quad; nlinarith [norm_nonneg z]
  have b (n : ℕ) : ‖c‖/2 ≤ ‖(quad c)^[n+1] z‖ := by
    induction n with
    | zero => exact t
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ih.trans (escapes a ih).le
  have d := b (q-1)
  rw [Nat.sub_add_cancel p,h.eq] at d
  linarith

public theorem parameter_norm (p : 0 < q)
    (v : (orbit c z q).1 = z) (w : ‖(orbit c z q).2‖ ≤ 3) : ‖c‖ ≤ 6 := by
  by_contra! a
  rw [(state c z q).1] at v
  have h : IsPeriodicPt (quad c) q z := v
  have g (n : ℕ) : 3 < ‖(orbit c z (n+1)).2‖ := by
    induction n with
    | zero =>
      simp only [orbit,mul_one,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
      linarith [periodic_size a p h]
    | succ n ih =>
      rw [orbit]
      simp only [norm_mul,(state _ _ _).1,show ‖(2:ℂ)‖=2 by norm_num]
      nlinarith [periodic_size a p (h.apply_iterate (n+1))]
  have t := g (q-1)
  rw [Nat.sub_add_cancel p] at t
  exact t.not_ge w

public lemma estimates (h : c ∈ M) (n : ℕ) :
    ‖dyn c n‖ ≤ 4^n ∧ ‖deriv (critical n) c‖ ≤ 5^n := by
  induction n with
  | zero => simp [dyn,orbit,critical]
  | succ n ih =>
    have v : ‖2*critical n c‖ ≤ 4 := by
      rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num]; linarith [critical_bound h n]
    rw [dyn_succ,param_succ,pow_succ',pow_succ' (5:ℝ),norm_mul]
    refine ⟨mul_le_mul v ih.1 (norm_nonneg _) (by norm_num),(norm_add_le _ _).trans ?_⟩
    rw [norm_mul,norm_one]
    linarith [mul_le_mul v ih.2 (norm_nonneg _) (by norm_num),
      one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5) (n:=n)]

public lemma center_in (U : ↑components) : (central U).val ∈ U.val := by
  have u := center_mem (central U)
  rwa [central_spec] at u

public lemma center_norm (U : ↑components) : ‖(central U).val‖ ≤ 2 :=
  critical_bound (component_sub U (center_in U)) 0

public theorem cost (U : ↑components) : 8*jac U ≤ 2^(5*period U) := by
  obtain ⟨h,k⟩ := estimates (component_sub U (center_in U)) (period U-1)
  rw [jac,centerDerivative,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  have t := mul_le_mul h k (norm_nonneg _) (by positivity)
  rw [← mul_pow] at t
  rw [pow_mul]
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4*5)
    (by norm_num : (4:ℝ)*5 ≤ 2^5) (period U-1)
  have s : ((2:ℝ)^5)^period U = 2^5*((2:ℝ)^5)^(period U-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel (period_pos U),pow_succ']
  rw [s]
  linarith [t.trans l, pow_nonneg (show (0:ℝ) ≤ 2^5 by norm_num) (period U-1)]

end Dirichlet

end
end MandelbrotArea.Periods
