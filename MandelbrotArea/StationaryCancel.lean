module

public import MandelbrotArea.DoublePoles
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds after clearing the local double poles

Each principal part loses its own squared denominator. The remaining
factors stay uniformly bounded on the disk, including at other marks.
-/

open Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {J : Finset ℕ} {e : ℕ → ℂ} {w : ℂ} {R L : ℝ} {N : ℕ}

public lemma product_analytic (J : Finset ℕ) (e : ℕ → ℂ) (w : ℂ) :
    AnalyticAt ℂ (fun z ↦ ∏ i ∈ J, (z-e i)^2) w :=
  Finset.analyticAt_fun_prod (f := fun i z ↦ (z-e i)^2) J
    (fun _ _ ↦ (analyticAt_id.sub analyticAt_const).pow _)

private lemma factor_upper {a : ℂ} (inside : ‖a‖ ≤ 2*R) (hw : w ∈ ball (0:ℂ) R) :
    ‖w-a‖ ≤ 3*R :=
  (norm_sub_le w a).trans (by linarith only [inside, mem_ball_zero_iff.mp hw])

public lemma product_upper (r : 1 ≤ R) (n : J.card ≤ N)
    (inside : ∀ i ∈ J, ‖e i‖ ≤ 2*R) (hw : w ∈ ball (0:ℂ) R) :
    ‖∏ i ∈ J, (w-e i)^2‖ ≤ ((3*R)^2)^N := by
  rw [norm_prod]
  refine le_trans ?_ (pow_le_pow_right₀ (one_le_pow₀ (by linarith only [r])) n)
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (factor_upper (inside i hi) hw) _

/-- This lower bound does not require a bound on the radius or on the marks. -/
public lemma product_lower (n : J.card ≤ N) (away : ∀ i ∈ J, 1/4 ≤ dist w (e i)) :
    (1/16:ℝ)^N ≤ ‖∏ i ∈ J, (w-e i)^2‖ := by
  rw [norm_prod]
  refine le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) n) ?_
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i hi ↦ ?_
  rw [norm_pow, ← dist_eq_norm, show (1/16:ℝ) = (1/4)^2 by norm_num]
  exact pow_le_pow_left₀ (by norm_num) (away i hi) _

/-- Clearing all local poles gives an analytic numerator with a bound
linear in the common scale. The same constant bounds the denominator. -/
public theorem cancel_poles (N : ℕ) (r : 1 ≤ R) (l : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M : ℝ} {J : Finset ℕ} {e b : ℕ → ℂ} {F Q : ℂ → ℂ},
      1 ≤ M → J.card ≤ N → (∀ i ∈ J, ‖e i‖ ≤ 2*R) → (∀ i ∈ J, ‖b i‖ ≤ 132*M) →
      AnalyticOnNhd ℂ F (ball 0 R) → (∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ L*M) →
      (∀ w ∈ ball (0:ℂ) R, Q w = F w + ∑ i ∈ J, pole (e i) (b i) w) →
      ∃ U : ℂ → ℂ, AnalyticOnNhd ℂ U (ball 0 R) ∧
        (∀ w ∈ ball (0:ℂ) R, ‖U w‖ ≤ C*M) ∧
        (∀ w ∈ ball (0:ℂ) R, (∀ i ∈ J, w ≠ e i) →
          U w = (∏ i ∈ J, (w-e i)^2) * Q w) ∧
        (∀ w ∈ ball (0:ℂ) R, ‖∏ i ∈ J, (w-e i)^2‖ ≤ C) := by
  let D := ((3*R)^2)^N
  let E := 1 + 132*(3*R)
  have dp : 1 ≤ D := one_le_pow₀ (one_le_pow₀ (by linarith only [r]))
  have ep : 0 ≤ E := by unfold E; linarith only [r]
  have dc : D ≤ D*(L+N*E) :=
    le_mul_of_one_le_right (zero_le_one.trans dp)
      (l.trans (le_add_of_nonneg_right (by positivity)))
  refine ⟨D*(L+N*E), dp.trans dc, ?_⟩
  intro M J e b F Q m n inside coef a bound form
  let P (I : Finset ℕ) (w : ℂ) := ∏ i ∈ I, (w-e i)^2
  let T (i : ℕ) (w : ℂ) := P (J.erase i) w * (1 + b i * (w-e i))
  let U (w : ℂ) := P J w * F w + ∑ i ∈ J, T i w
  have pb (w) (hw : w ∈ ball (0:ℂ) R) : ‖P J w‖ ≤ D := product_upper r n inside hw
  refine ⟨U, ?_, ?_, ?_, fun w hw ↦ (pb w hw).trans dc⟩
  · intro w hw
    refine ((product_analytic J e w).mul (a w hw)).add
      (Finset.analyticAt_fun_sum (f := T) J fun i _ ↦ ?_)
    exact (product_analytic (J.erase i) e w).mul
      (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)))
  · intro w hw
    have mp := zero_le_one.trans m
    have dn := zero_le_one.trans dp
    have tb (i) (hi : i ∈ J) : ‖T i w‖ ≤ D*(E*M) := by
      have rem : ‖P (J.erase i) w‖ ≤ D :=
        product_upper r (Finset.card_erase_le.trans n)
          (fun j hj ↦ inside j (Finset.mem_erase.mp hj).2) hw
      unfold T
      rw [norm_mul]
      refine mul_le_mul rem ?_ (norm_nonneg _) dn
      apply (norm_add_le _ _).trans
      rw [norm_one, norm_mul]
      refine (add_le_add m (mul_le_mul (coef i hi)
        (factor_upper (inside i hi) hw) (norm_nonneg _) (by positivity))).trans_eq ?_
      unfold E
      ring
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have sum := (norm_sum_le J (fun i ↦ T i w)).trans (Finset.sum_le_card_nsmul _ _ _ tb)
    rw [nsmul_eq_mul] at sum
    refine (add_le_add (mul_le_mul (pb w hw) (bound w hw) (norm_nonneg _) dn)
      (sum.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n) (by positivity)))).trans_eq ?_
    ring
  · intro w hw away
    rw [form w hw, mul_add, Finset.mul_sum]
    refine congrArg (P J w * F w + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    have ne := sub_ne_zero.mpr (away i hi)
    unfold T P pole
    rw [← Finset.prod_erase_mul J (fun j ↦ (w-e j)^2) hi]
    field_simp

end
end MandelbrotArea.Periods.Stationary
