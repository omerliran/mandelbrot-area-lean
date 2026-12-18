module

public import MandelbrotArea.RealSpread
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
# Distance from the critical point during a one-sided return

At intermediate phases use the strict ordering of visits. At
multiples of the period the next visit lies across zero from the
first. Pulling back this separation through one block suffices.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Kneading
noncomputable section


open RealBounds
variable {a c x y z : ℝ} {q i j n k m : ℕ}

public lemma variation (h : (x:ℂ) ∈ M) (i j : ℕ) :
    |Q x (i+j)-Q x i| ≤ 4^i*|Q x j| := by
  induction i with
  | zero => simp [Q_zero]
  | succ i ih =>
    rw [Q_shift,abs_mul,pow_succ',mul_assoc]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith [Q_small h (i+j),Q_small h i]))
      ih (abs_nonneg _) (by norm_num)

@[expose] public def clearance (q : ℕ) : ℝ := (1/(4*6^(q-1))/2)/4^q

public lemma clearance_pos (q : ℕ) : 0 < clearance q := by unfold clearance; positivity

public lemma first_lower (r : Row x q) : clearance q * 4^q < |Q x q| := by
  rw [clearance,div_mul_cancel₀ _ (by positivity)]
  have v := return_lower r.infinite.infinite.exceptional_mem (q-1)
  rwa [crit_Q,Nat.sub_add_cancel r.pos,Complex.norm_real,Real.norm_eq_abs] at v

public lemma between_blocks (r : Row x q) (a : ¬ q ∣ i) : |Q x q| < |Q x i| := by
  rcases r.level with e | h
  · exact (a (e ▸ one_dvd _)).elim
  have l := Doubling.strict_visits r.infinite h (dvd_refl _) a
  rwa [Q_norm,Q_norm] at l

public lemma start_lower (r : Row x q) (s : Q x (q+i) * Q x q < 0) :
    clearance q < |Q x i| := by
  have c : |Q x q| ≤ |Q x (q+i)-Q x q| := by
    apply sq_le_sq.mp
    nlinarith [sq_nonneg (Q x (q+i))]
  have u := ((first_lower r).trans_le c).trans_le (variation r.infinite.infinite.exceptional_mem.1 q i)
  rw [mul_comm (clearance q)] at u
  exact lt_of_mul_lt_mul_left u (by positivity)

public theorem clearance_run (r : Row x q) (s : FullRun x q m) (p : 0 < i)
    (l : i < q*(m+2)) : clearance q < |Q x i| := by
  by_cases d : q ∣ i
  · obtain ⟨k,rfl⟩ := d
    have a := Nat.pos_of_mul_pos_left p
    have b := Nat.lt_of_mul_lt_mul_left l
    exact start_lower r (by rw [add_comm,← Nat.mul_succ]; exact s _ (by omega) (by omega))
  · exact ((le_mul_of_one_le_right (clearance_pos q).le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) : 1 ≤ (4:ℝ)^q)).trans_lt
        (first_lower r)).trans (between_blocks r d)

public lemma negative (s : FullRun x q m) (a : 2 ≤ k) (l : k ≤ m+2) :
    Y x q k < 0 := by
  rw [Y,X,div_neg_iff]
  exact mul_neg_iff.mp (s k a l)

public lemma decrease (r : Row x q) (s : FullRun x q m) (a : 1 ≤ k) (l : k < m+2) :
    |Y x q (k+1)| ≤ |Y x q k| := by
  induction k,a using Nat.le_induction with
  | base => rw [r.one,abs_one]; exact r.controlled _
  | succ k p ih =>
    have b := r.reverse _ _ (ih (by omega))
    rw [abs_of_neg (negative s (by omega) l),abs_of_neg (negative s (by omega) l.le)]
    exact neg_le_neg b

public lemma distance_step (r : Row x q) (s : FullRun x q m) (a : 2 ≤ k) (l : k < m+2) :
    |Q x (q+q*k)-Q x (q*k)| = |Q x (q*k)| - |Q x (q*(k+1))| := by
  have h := decrease r s (by omega : 1 ≤ k) l
  have z : 0 < |Q x q| := abs_pos.mpr (r.nonzero _ r.pos)
  have e : |Y x q (k+1) - Y x q k| = |Y x q k| - |Y x q (k+1)| := by
    have u := negative s (by omega : 2 ≤ k+1) l
    have v := negative s a l.le
    rw [abs_of_neg u,abs_of_neg v] at h ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ Y x q (k+1)-Y x q k)]
    ring
  simp only [Y,X,← sub_div,abs_div] at e
  rw [add_comm q,← Nat.mul_succ]
  exact (div_left_inj' z.ne').mp e

end
end MandelbrotArea.Periods.Renorm.Kneading
