module

public import MandelbrotArea.ReciprocalCoverage
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Signed variation bounds for weighted moment sums
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits

variable {X Y H : ℕ → ℂ}

/-- Variation of the list with an initial zero. The last used index is n-1. -/
@[expose] public def variation (Y : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ‖Y i - (if i = 0 then 0 else Y (i-1))‖

public lemma split (X : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (X (i+1) - X i)) = X n - X 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

public lemma abel (H Y : ℕ → ℂ) (n : ℕ) (h : H n = 0) :
    (∑ i ∈ Finset.range n, (H i-H (i+1))*Y i) =
      ∑ i ∈ Finset.range n, H i * (Y i - (if i = 0 then 0 else Y (i-1))) := by
  let Z := fun i ↦ H i * (if i = 0 then 0 else Y (i-1))
  have g := split Z n
  have d : Z n = 0 := by simp [Z,h]
  rw [d,show Z 0 = 0 by simp [Z],sub_zero] at g
  rw [← sub_eq_zero,← Finset.sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg Neg.neg g).trans neg_zero)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Z,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
  ring

public lemma abel_bound (H Y : ℕ → ℂ) (h : H n = 0) (d : ∀ i < n, ‖H i‖ ≤ R) :
    ‖∑ i ∈ Finset.range n, (H i-H (i+1))*Y i‖ ≤ R * variation Y n := by
  rw [abel H Y n h,variation,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun i l ↦ (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right (d i (Finset.mem_range.mp l)) (norm_nonneg _))

public lemma moment_bound (h : ∀ i ≤ n, ‖moment a m i - moment a m n‖ ≤ R)
    (Y : ℕ → ℂ) :
    ‖∑ i ∈ Finset.range n, coeff a i^m * Y i‖ ≤ R * variation Y n := by
  let H i := moment a m n - moment a m i
  have e (i) : H i - H (i+1) = coeff a i^m := by
    unfold H moment
    rw [Finset.sum_range_succ]
    ring
  rw [show (∑ i ∈ Finset.range n, coeff a i^m * Y i) =
      ∑ i ∈ Finset.range n, (H i-H (i+1))*Y i by simp_rw [e]]
  exact abel_bound H Y (by simp [H]) fun i l ↦
    (norm_sub_rev _ _).trans_le (h i l.le)

public lemma variation_one (h : FirstHit a n) (Y : ℕ → ℂ) :
    ‖∑ i ∈ Finset.range n, coeff a i * Y i‖ ≤ 2*‖dyn a n‖^2 * variation Y n := by
  simpa only [pow_one] using moment_bound (a:=a) (m:=1) (n:=n) (fun _ ↦ center_tail h) Y

public lemma variation_two (h : FirstHit a n) (Y : ℕ → ℂ) :
    ‖∑ i ∈ Finset.range n, coeff a i^2 * Y i‖ ≤ 2*‖dyn a n‖^4 * variation Y n :=
  moment_bound (m:=2) (n:=n) (fun _ l ↦ (center_intervals h l le_rfl).2) Y

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
