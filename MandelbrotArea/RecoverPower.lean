module

public import MandelbrotArea.RecoverRange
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
Highest-order dependence of a power of a jet
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

variable {A B : Data} {x y : ℕ → ℂ}

public lemma unit_conv (x : ℕ → ℂ) (m : ℕ) : conv unit x m = x m := by
  rw [conv,Finset.sum_range_succ']
  simp [unit]

public lemma power_zero (x : ℕ → ℂ) (k : ℕ) : power x k 0 = (x 0)^k := by
  induction k with
  | zero => simp [power,unit]
  | succ k ih => simp [power,conv,ih,pow_succ]

public lemma power_step (k m : ℕ) (h : ∀ i < m+1, x i = y i) :
    power x (k+1) (m+1) - power y (k+1) (m+1) =
    (power x k (m+1) - power y k (m+1)) * x 0 + x 0 ^ k * (x (m+1) - y (m+1)) := by
  have e : (∑ i ∈ Finset.range m, power x k (i+1) * x (m+1-(i+1))) =
      ∑ i ∈ Finset.range m, power y k (i+1) * y (m+1-(i+1)) := by
    apply Finset.sum_congr rfl
    intro i t
    have := Finset.mem_range.mp t
    rw [power_same k (fun j l ↦ h _ (show j < m+1 by omega)),h _ (show m+1-(i+1) < m+1 by omega)]
  simp only [power,conv,Finset.sum_range_succ _ (m+1),Finset.sum_range_succ' _ m,
    Nat.sub_zero,Nat.sub_self,power_zero,e,h 0 (Nat.succ_pos m)]
  ring

public lemma power_difference (k : ℕ) (p : 0 < m) (h : ∀ i < m, x i = y i) :
    power x (k+1) m - power y (k+1) m =
      (k+1:ℂ) * x 0 ^ k * (x m - y m) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  induction k with
  | zero => simp [power,unit_conv]
  | succ k ih =>
    rw [power_step _ _ h,ih]
    push_cast
    ring

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
