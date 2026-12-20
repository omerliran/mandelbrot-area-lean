module

public import MandelbrotArea.OrbitPowerConflict
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A subcubic reciprocal derivative bound from two visits
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Visits.OrbitPower
noncomputable section

variable {c : ℂ} {i j k n m h : ℕ} {a b t x y r R X Y A B : ℝ}

/-- One nearest visit is chosen before n, and a second one before
the length of the resulting gap. Bounds for the two inverse
derivatives combine by addition after taking the exponent root. -/
public theorem combine (s : NoShort c n) (y : Visits.Near c n n k)
    (z : Visits.Near c n (n-k) i) (u : 0 < A) (v : 0 < B)
    (a : 1 ≤ A^exponent*‖dyn c k‖) (m : 1 ≤ B^exponent*‖dyn c i‖) :
    1 ≤ (A+B)^exponent*‖dyn c n‖ := by
  by_contra! h
  have l := y.1
  let r := dist (critical k c) (critical n c)
  have d : 0 < r := by
    apply dist_pos.mpr
    intro e
    exact h.not_ge (a.trans (mul_le_mul
      (Real.rpow_le_rpow u.le (le_add_of_nonneg_right v.le) exponent_pos.le)
      (equal_segment s l e) (norm_nonneg _) (by positivity)))
  let R := dist (critical i c) (critical n c)
  have o : i < n := z.1.trans_le (Nat.sub_le _ _)
  have e : 0 < R := d.trans_le (y.2 _ o)
  let b := B/(A+B)
  have p : 0 < b := div_pos v (add_pos u v)
  have t : b < 1 := (div_lt_one (add_pos u v)).mpr (by linarith only [u])
  have j : A/(A+B) = 1-b := by unfold b;field_simp;ring
  apply conflict (r:=r) p t e
  · have f := earlier_power u (add_pos u v) (norm_nonneg _) a h (mul_pos p e)
      (segment_bound s l e z.2 p t.le)
    rwa [j] at f
  have g := sub_pos.mpr t
  exact earlier_power v (add_pos u v) (norm_nonneg _) m h (mul_pos g d)
    (segment_bound s o d (fun w f ↦ y.2 _ (by omega)) g (by linarith only [p]))

/-- Every parameter without an attracting cycle of period at most n
satisfies this bound. There is no recurrence or boundedness hypothesis. -/
public theorem lower (s : NoShort c n) :
    1 ≤ ((n:ℝ)+1)^exponent*‖dyn c n‖ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl|u
    · simp [dyn,orbit]
    obtain ⟨k,y⟩ := nearest c n u
    have l := y.1
    obtain ⟨i,z⟩ := nearest c n (Nat.sub_pos_of_lt l)
    have w := z.1
    have o := w.trans_le (Nat.sub_le _ _)
    have f : 1 ≤ ((n-k:ℕ):ℝ)^exponent*‖dyn c i‖ :=
      (ih i o (s.weaken o.le)).trans
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast Nat.succ_le_of_lt w) exponent_pos.le) (norm_nonneg _))
    have b : (n:ℝ)+1 = ((k:ℝ)+1)+((n-k:ℕ):ℝ) := by rw [Nat.cast_sub l.le];ring
    rw [b]
    exact combine s y z (by positivity) (by exact_mod_cast Nat.sub_pos_of_lt l)
      (ih k l (s.weaken l.le)) f

public theorem reciprocal (s : InfiniteReturns c) (n : ℕ) :
    ‖dyn c n‖⁻¹ ≤ ((n:ℝ)+1)^exponent := by
  rw [← one_div,div_le_iff₀ (norm_pos_iff.mpr (s.nonzero n))]
  exact lower (no_short s _)

end
end MandelbrotArea.Periods.Renorm.Visits.OrbitPower
