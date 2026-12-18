module

public import MandelbrotArea.RecoverPower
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Each row enters the reciprocal derivative with a Vandermonde matrix
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

variable {A B : Data} {x y : ℕ → ℂ}

variable {a : ↑centers}

public lemma Agree.jet_before (h : Agree A B n) (t : a ∈ roots n) :
    ∀ i < (n+1)/duration a, jet A a i = jet B a i := by
  intro i p
  cases i with
  | zero => rfl
  | succ i =>
    have b := Nat.mul_lt_mul_of_pos_left p (show 0 < duration a from by rw [cycle]; omega)
    rw [root_eq t] at b
    rw [jet,jet,h _ _ (Nat.succ_pos _) (Nat.le_of_lt_succ b)]

public lemma jet_last (A : Data) (t : a ∈ roots n) :
    jet A a ((n+1)/duration a) = A (n+1) a.val/(n+1:ℂ) := by
  obtain ⟨k,p⟩ := Nat.exists_eq_succ_of_ne_zero (root_positive t).ne'
  have b := root_eq t
  rw [p] at b
  rw [p,jet,b,Nat.cast_succ]

public theorem Agree.moment_difference (h : Agree A B n) (m : ℕ) :
    moment A (n+1) (m+1) - moment B (n+1) (m+1) =
      ∑ a ∈ roots n, (A (n+1) a.val - B (n+1) a.val) * a.val^m := by
  rw [moment,moment,← mul_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a t
  rw [power_difference _ (root_positive t) (h.jet_before t),jet_last A t,jet_last B t,jet]
  have b : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have c : (m+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp

public theorem Agree.inverse_difference (h : Agree A B n) (m : ℕ) :
    (n+1:ℂ) * (inverseTable A (n+1) (m+1) - inverseTable B (n+1) (m+1)) =
      ∑ a ∈ roots n, (A (n+1) a.val - B (n+1) a.val) * a.val^m := by
  have b : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [inverse_step,inverse_step,← mul_sub,mul_inv_cancel_left₀ b,
    Finset.sum_range_succ',Finset.sum_range_succ',Nat.sub_zero,show inverseTable A 0 = unit by rw [inverseTable],
    show inverseTable B 0 = unit by rw [inverseTable],
    unit_conv,unit_conv,← h.moment_difference]
  apply sub_eq_sub_iff_add_eq_add.mpr
  rw [add_assoc,add_left_comm _ (moment A _ _)]
  congr 2
  apply Finset.sum_congr rfl
  intro i p
  have u := Finset.mem_range.mp p
  rw [h.inverse (n:=i+1) (by omega),h.moments (n:=n+1-(i+1)) (by omega)]

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
