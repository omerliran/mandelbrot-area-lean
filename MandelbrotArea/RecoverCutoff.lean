module

public import MandelbrotArea.RecoverNext
public import MandelbrotArea.RecoverSums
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
Double the usable cutoff and compute the first correction exactly.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

variable {A B : Data} {x y : ℕ → ℂ}

variable {N : ℕ}

public lemma exp_change (n : ℕ) (l : m ≤ degreeOffset (N+1)) :
    integrateExp (logarithm residue (N+1)) n m =
      integrateExp (logarithm residue N) n m +
        if m = degreeOffset (N+1) then (n:ℂ)/m * (1 - (2:ℂ)⁻¹^(N+1)) else 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [integrateExp]
    | succ m =>
      have b : ∀ i < m+1, integrateExp (logarithm residue (N+1)) n i =
          integrateExp (logarithm residue N) n i := by
        intro i t
        rw [ih _ t (t.le.trans l),ite_eq_right (t.trans_le l).ne,add_zero]
      have e :
          (∑ i ∈ Finset.range m, integrateExp (logarithm residue (N+1)) n (i+1) *
            logarithm residue (N+1) (m+1-(i+1))) =
          ∑ i ∈ Finset.range m, integrateExp (logarithm residue N) n (i+1) *
            logarithm residue N (m+1-(i+1)) := by
        apply Finset.sum_congr rfl
        intro i t
        have x := Finset.mem_range.mp t
        have q : m+1-(i+1) < degreeOffset (N+1) := by omega
        rw [b _ (by omega),log_change q.le,ite_eq_right q.ne,add_zero]
      rw [integrateExp_step,integrateExp_step,Finset.sum_range_succ',Finset.sum_range_succ',
        e,integrateExp,integrateExp,Nat.sub_zero,log_change l,Nat.cast_succ]
      split <;> ring

public theorem sharp (h : Agree A residue N) (l : n+1 ≤ degreeOffset (N+1)) :
    read A N n +
        (if n+1 = degreeOffset (N+1) then (n:ℂ)/(n+1) * (1 - (2:ℂ)⁻¹^(N+1)) else 0) =
      -(n:ℂ) * b n := by
  have t : n+1 < 2^(N+1) := by rw [← offset]; omega
  have e := exp_change n l
  rw [Nat.cast_succ] at e
  rw [h.exterior,← exterior t,read,read,e]

public theorem extended (h : Agree A residue N) (l : n+2 < 2^(N+1)) :
    read A N n = -(n:ℂ) * b n := by
  rw [← offset] at l
  simpa only [ite_eq_right (show n+1 ≠ degreeOffset (N+1) by omega),add_zero] using
    sharp (n:=n) h (by omega)

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
