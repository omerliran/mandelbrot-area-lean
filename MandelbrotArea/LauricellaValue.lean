module

public import MandelbrotArea.LauricellaRecurrence
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Identifying the branch by uniqueness of the recurrence
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

public lemma improve {f : ℕ → ℂ} {A : ℝ}
    (e : Small b c) (zero : f 0 = 0)
    (step : ∀ m, f (m+1) - f m = ∑ i, c i * f (m+1+b i))
    (p : ∀ m, ‖f m‖ ≤ A*2^m) :
    ∀ m, ‖f m‖ ≤ A/2*2^m := by
  have ha : 0 ≤ A := by simpa using (norm_nonneg _).trans (p 0)
  intro m
  induction m with
  | zero => simp [zero]; positivity
  | succ m ih =>
    calc
      ‖f (m+1)‖ ≤ ‖f (m+1)-f m‖ + ‖f m‖ := norm_le_norm_sub_add _ _
      _ ≤ (∑ i, ‖c i‖*(A*2^(m+1+b i))) + A/2*2^m := by
        rw [step]
        refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) ih
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (p _) (norm_nonneg _)
      _ = size b c * (A*2^m) + A/2*2^m := by
        unfold size
        rw [Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [add_assoc,pow_add]; ring
      _ ≤ (1/2)*(A*2^m) + A/2*2^m :=
        add_le_add_left (mul_le_mul_of_nonneg_right e (by positivity)) _
      _ = A/2*2^(m+1) := by ring

public lemma unique {f : ℕ → ℂ} {A : ℝ}
    (e : Small b c) (zero : f 0 = 0)
    (step : ∀ m, f (m+1) - f m = ∑ i, c i * f (m+1+b i))
    (p : ∀ m, ‖f m‖ ≤ A*2^m) (m : ℕ) : f m = 0 := by
  have hb (k : ℕ) : ∀ m, ‖f m‖ ≤ (A*(1/2)^k)*2^m := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
      exact improve e zero step ih
  have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul A).mul_const (2^m)
  exact norm_le_zero_iff.mp (by simpa using ge_of_tendsto t (Eventually.of_forall fun k ↦ hb k m))

public theorem Small.value (e : Small b c) (p : v = 1 + ∑ i, c i * v^(b i+1))
    (q : ‖v‖ ≤ 2) (m : ℕ) : series m b c = v^m := by
  have r (l : ℕ) : v^(l+1)-v^l = ∑ i, c i * v^(l+1+b i) := by
    rw [pow_succ,← mul_sub_one,show v-1 = _ from sub_eq_of_eq_add' p,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [add_assoc,add_comm 1,pow_add]; ring
  refine sub_eq_zero.mp (unique (f:=fun l ↦ series l b c - v^l) (A:=3) e
    (by simp [series_zero]) ?_ ?_ m)
  · intro l
    simp only [mul_sub,Finset.sum_sub_distrib,← e.recurrence,← r]
    ring
  · intro l
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow]
    linarith only [e.bound l, pow_le_pow_left₀ (norm_nonneg _) q l]

end
end MandelbrotArea.Lauricella
