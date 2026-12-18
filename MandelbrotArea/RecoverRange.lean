module

public import MandelbrotArea.RecoverExterior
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
Only finitely many ordinary residues enter each exterior coefficient.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

variable {A B : Data} {x y : ℕ → ℂ}

variable {N : ℕ}

/-- Agreement in rows through N, at centers whose periods divide the row number. -/
@[expose] public def Agree (A B : Data) (N : ℕ) : Prop :=
  ∀ a : ↑centers, ∀ k : ℕ, 0 < k → duration a * k ≤ N →
    A (duration a * k) a.val = B (duration a * k) a.val

public lemma power_same (k : ℕ) (h : ∀ i ≤ m, x i = y i) : power x k m = power y k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [power,power,conv,conv]
    apply Finset.sum_congr rfl
    intro i t
    have l := Nat.le_of_lt_succ (Finset.mem_range.mp t)
    rw [ih (fun j p ↦ h _ (p.trans l)),h _ (Nat.sub_le _ _)]

public lemma Agree.moments (h : Agree A B N) (l : n ≤ N) : moment A n = moment B n := by
  funext m
  cases n with
  | zero => rfl
  | succ n =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [moment,moment]
      congr 1
      apply Finset.sum_congr rfl
      intro a t
      apply power_same
      intro k b
      cases k with
      | zero => rfl
      | succ k =>
        have e := (Nat.mul_le_mul_left (duration a) b).trans ((root_eq t).le.trans l)
        rw [jet,jet,h a _ (Nat.succ_pos _) e]

public lemma Agree.inverse (h : Agree A B N) (l : n ≤ N) :
    inverseTable A n = inverseTable B n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [inverseTable,inverseTable]
    | succ n =>
      funext m
      rw [inverse_step,inverse_step]
      congr 1
      apply Finset.sum_congr rfl
      intro i t
      have p := Finset.mem_range.mp t
      rw [ih i p (p.le.trans l),h.moments ((Nat.sub_le _ _).trans l)]

public lemma Agree.evaluation (h : Agree A B N) (z : ℂ) :
    evaluate A N z = evaluate B N z := by
  funext m
  unfold evaluate
  exact Finset.sum_congr rfl fun i t ↦ by rw [h.inverse (Nat.le_of_lt_succ (Finset.mem_range.mp t))]

public lemma Agree.exterior (h : Agree A B N) (n : ℕ) : read A N n = read B N n := by
  unfold read logarithm
  rw [h.evaluation,h.evaluation]

public theorem read_through (h : Agree A residue N) (l : n+1 < 2^N) :
    read A N n = -(n:ℂ) * b n := by
  rw [h.exterior,exterior l]

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
