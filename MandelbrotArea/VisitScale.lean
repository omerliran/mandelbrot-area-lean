module

public import MandelbrotArea.PowerVisits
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
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A uniform comparison at all times

The block parameter can decrease by a factor ten after passing to an earlier
return. This gives a factor growing with the exponential of the square root
of twice the logarithm in base ten. Both derivatives use the same record.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

@[expose] public def span : ℕ → ℕ
  | 0 => 1
  | m+1 => span m * 10^(m+1)

public lemma previous (h : InfiniteReturns c) (d : n+1 ≤ span m) :
    ∃ j ≤ n, (∀ i < j, ‖critical j c‖ < ‖critical i c‖) ∧
      ‖critical j c‖ < 2*10^m*‖critical n c‖ ∧
      1 ≤ 32*10^m*‖critical n c‖*‖dyn c j‖ ∧ 1 ≤ 16*10^m*‖dyn c (j+1)‖ := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    obtain ⟨i,v,t⟩ := (Finset.range (n+1)).exists_min_image (fun i ↦ ‖critical i c‖)
      ⟨n,Finset.mem_range.mpr n.lt_succ_self⟩
    have b := Nat.le_of_lt_succ (Finset.mem_range.mp v)
    have l (j) (a : j ≤ n) := t j (Finset.mem_range.mpr (Nat.lt_succ_of_le a))
    have p : 0 < (10:ℕ)^m := by positivity
    by_cases a : ∀ j, (j+1)*10^m ≤ i → 10*‖critical i c‖ ≤ ‖critical j c‖
    · obtain ⟨j,u,y,z⟩ := first_block h p a
      push_cast at z
      have q := l n le_rfl
      have e : (1:ℝ) ≤ 10^m := one_le_pow₀ (by norm_num)
      refine ⟨j,u.trans b,y.2,?_,?_,?_⟩
      · linarith [y.1,mul_le_mul_of_nonneg_right e (norm_nonneg (critical n c))]
      · linarith only [z,mul_le_mul_of_nonneg_right q
          (show 0 ≤ (10:ℝ)^m*‖dyn c j‖ by positivity)]
      rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
      linarith only [z,mul_le_mul_of_nonneg_right (l j (u.trans b))
        (show 0 ≤ (10:ℝ)^m*‖dyn c j‖ by positivity)]
    push Not at a
    obtain ⟨t,r,y⟩ := a
    cases m with
    | zero =>
      simp only [span,pow_zero,mul_one] at d r
      omega
    | succ m =>
      rw [span] at d
      have u : t+1 ≤ span m := Nat.le_of_mul_le_mul_right (r.trans (b.trans
        ((Nat.le_succ _).trans d))) p
      have e := Nat.le_mul_of_pos_right (t+1) p
      obtain ⟨j,w,g,v,s,o⟩ := ih m m.lt_succ_self u
      refine ⟨j,by omega,g,?_,?_,?_⟩ <;> rw [pow_succ]
      · linarith only [v,mul_lt_mul_of_pos_left (y.trans_le
          (mul_le_mul_of_nonneg_left (l n le_rfl) (by norm_num)))
          (show (0:ℝ) < 10^m by positivity)]
      · linarith only [s,mul_le_mul_of_nonneg_right (y.le.trans
          (mul_le_mul_of_nonneg_left (l n le_rfl) (by norm_num)))
          (show 0 ≤ (10:ℝ)^m*‖dyn c j‖ by positivity)]
      linarith only [o]

public lemma span_sq (m : ℕ) : (span m)^2 = 10^(m*(m+1)) := by
  induction m with
  | zero => simp [span]
  | succ m ih =>
    rw [span,mul_pow,ih,← pow_mul,← pow_add]
    congr 1
    ring

end
end MandelbrotArea.Periods.Renorm.Visits
