module

public import MandelbrotArea.RecoverLagrange
public import MandelbrotArea.RecoverUnique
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
Reconstructing the table from centers, without computing any residues
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

variable {A B : Data} {x y : ℕ → ℂ}

/-- Right-hand side after taking the next row initially zero. -/
@[expose] public def rightSide (A : Data) (n m : ℕ) : ℂ :=
  (n+1:ℂ) * ((if n = 0 then (2:ℂ)⁻¹ else 0) - inverseTable A (n+1) (m+1))

@[expose] public def build : ℕ → Data
  | 0 => fun _ _ ↦ 0
  | n+1 => fun k ↦ if k = n+1 then solve n (rightSide (build n) n) else build n k

public lemma beyond (p : n < k) : build n k = fun _ ↦ 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [build,ite_eq_right p.ne',ih (show n < k by omega)]

public lemma new_row (h : Agree residue (build n) n) {a : ↑centers} (p : a ∈ roots n) :
    solve n (rightSide (build n) n) a.val = residue (n+1) a.val := by
  apply solve_at p (fun b ↦ residue (n+1) b.val)
  intro m l
  have d := h.inverse_difference m
  rw [normalized (n+1) n (by omega) _ l] at d
  simp only [beyond (Nat.lt_succ_self n),sub_zero] at d
  exact d

public theorem constructed (n : ℕ) : Agree residue (build n) n := by
  induction n with
  | zero =>
    intro a k p l
    exact (not_lt_of_ge l (Nat.mul_pos (by rw [cycle]; omega) p)).elim
  | succ n ih =>
    intro a k p l
    rcases l.eq_or_lt with t|t
    · simp only [t,build,ite_true,new_row ih (show a ∈ roots n from root_iff.mpr ⟨k,t.symm⟩)]
    simp only [build,ite_eq_right t.ne,ih a k p (Nat.le_of_lt_succ t)]

public theorem build_agree (n : ℕ) : Agree (build n) residue n :=
  fun a k p l ↦ (constructed n a k p l).symm

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
