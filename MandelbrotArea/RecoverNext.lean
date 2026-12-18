module

public import MandelbrotArea.RecoverZeros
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
The first change in the logarithmic derivative when a row is added
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

variable {A B : Data} {x y : ℕ → ℂ}

variable {N : ℕ}

public lemma evaluation_step (t : ℂ) (l : m ≤ degreeOffset (N+1)) :
    evaluate residue (N+1) t m =
        evaluate residue N t m +
          t^(N+1) * (if m = degreeOffset (N+1) then (2:ℂ)⁻¹^(N+1) else 0) := by
  rw [evaluate,Finset.sum_range_succ,zeros _ _ l,evaluate]

public lemma evaluation_before (t : ℂ) (l : m < degreeOffset (N+1)) :
    evaluate residue (N+1) t m = evaluate residue N t m := by
  rw [evaluation_step _ l.le,ite_eq_right l.ne,mul_zero,add_zero]

public lemma log_nil (n : ℕ) : logarithm residue n 0 = 0 := by
  rw [logarithm_eq,Reversion.zero,slope_zero]

public lemma log_change (l : m ≤ degreeOffset (N+1)) :
    logarithm residue (N+1) m = logarithm residue N m +
      if m = degreeOffset (N+1) then 1 - (2:ℂ)⁻¹^(N+1) else 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have b : ∀ i < m, logarithm residue (N+1) i = logarithm residue N i := by
      intro i t
      rw [ih _ t (t.le.trans l),ite_eq_right (t.trans_le l).ne,add_zero]
    have e :
        (∑ i ∈ Finset.range m, logarithm residue (N+1) i * evaluate residue (N+1) 2 (m-i)) =
        ∑ i ∈ Finset.range m, logarithm residue N i * evaluate residue N 2 (m-i) := by
      apply Finset.sum_congr rfl
      intro i t
      have x := Finset.mem_range.mp t
      rw [b _ x]
      rcases i.eq_zero_or_pos with rfl|u
      · rw [log_nil,zero_mul,zero_mul]
      rw [evaluation_before _ (show m-i < degreeOffset (N+1) by omega)]
    unfold logarithm at e ⊢
    rw [divide_step,divide_step,e]
    rw [evaluation_step 2 l,evaluation_step 1 l]
    split
    · rw [one_pow,one_mul,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (show (2:ℂ) ≠ 0 from two_ne_zero))]
      ring
    simp

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
