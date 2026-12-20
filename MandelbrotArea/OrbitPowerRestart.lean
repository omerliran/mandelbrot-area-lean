module

public import MandelbrotArea.OrbitPowerLower
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A derivative bound from an arbitrary prefix
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Visits.OrbitPower
noncomputable section

variable {c : ℂ} {i j k n m h : ℕ} {a b t x y r R X Y A B : ℝ}

/-- Optimizing the radius for the closest visit alone gives
(1+1/2)^3/(1/2) = 27/4. -/
public lemma nearest_derivative (s : NoShort c n) (y : Visits.Near c n n k) :
    ‖dyn c k‖ ≤ (27/4)*‖dyn c n‖ := by
  rcases eq_or_ne (critical k c) (critical n c) with e|e
  · exact (equal_segment s y.1 e).trans
      (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
  have d := dist_pos.mpr e
  have f := segment_bound s y.1 d (fun j w ↦ y.2 _ (by omega))
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  apply le_of_mul_le_mul_left _ d
  linarith only [f]

public lemma prefix_step (s : NoShort c n) (y : Visits.Near c n n k)
    (p : 0 < A) (a : 1 ≤ A^exponent*‖dyn c k‖) :
    1 ≤ (A+((n-k:ℕ):ℝ))^exponent*‖dyn c n‖ := by
  obtain ⟨i,z⟩ := nearest c n (Nat.sub_pos_of_lt y.1)
  have w := z.1
  have o := w.trans_le (Nat.sub_le _ _)
  have f : 1 ≤ ((n-k:ℕ):ℝ)^exponent*‖dyn c i‖ :=
    (lower (s.weaken o.le)).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_of_lt w)
        exponent_pos.le) (norm_nonneg _))
  exact combine s y z p (by exact_mod_cast Nat.sub_pos_of_lt y.1) a f

/-- Restart at an arbitrary cutoff, charging twice the old maximum
on the exponent root scale and one for each additional step. -/
public theorem restart (s : NoShort c n) (l : m < n) (p : 0 < A)
    (a : ∀ i ≤ m, 1 ≤ A^exponent*‖dyn c i‖) :
    1 ≤ (2*A+((n-(m+1):ℕ):ℝ))^exponent*‖dyn c n‖ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨k,y⟩ := nearest c n (Nat.zero_lt_of_lt l)
    have t := y.1
    rcases le_or_gt k m with e|e
    · have u : 1 ≤ (2*A)^exponent*‖dyn c n‖ := by
        rw [Real.mul_rpow (by norm_num) p.le,exponent_id,mul_comm (27/4:ℝ),mul_assoc]
        exact (a _ e).trans (mul_le_mul_of_nonneg_left (nearest_derivative s y)
          (Real.rpow_pos_of_pos p _).le)
      exact u.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (by positivity))
          exponent_pos.le) (norm_nonneg _))
    have g := ih k t (s.weaken t.le) e
    have f := prefix_step s y (by positivity) g
    rw [add_assoc,← Nat.cast_add,show k-(m+1)+(n-k)=n-(m+1) by omega] at f
    exact f

end
end MandelbrotArea.Periods.Renorm.Visits.OrbitPower
