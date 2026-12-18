module

public import MandelbrotArea.TraceSubstitution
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
# Residues from the critical orbit give the Taylor coefficients of the inverse multiplier
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


public theorem residue_multiple (b : Branch a n 1) (s : ∀ j < n, critical j a ≠ 0)
    (k : ℕ) : residue ((n+1)*k) a = (((n+1)*k : ℕ) : ℂ) * coeff b.g k := by
  cases k with
  | zero => simp [residue]
  | succ k =>
    have y := b.analytic 0 (mem_ball_self b.pos)
    have d : deriv b.g 0 ≠ 0 := right_ne_zero_of_mul_eq_one b.derivative
    have t := principal b s k
    rw [Nat.succ_mul] at t ⊢
    change Removable (fun z ↦ trace (n*(k+1)+k+1) (b.g z) - _ / _) at t
    rw [← Nat.add_assoc,singular_residue y d b.center _ (Nat.le_add_left k _) t]
    push_cast
    ring

public theorem residue_skips (b : Branch a n 1) (s : ∀ j < n, critical j a ≠ 0)
    (l : ¬n+1 ∣ i) : residue i a = 0 :=
  regular_residue (b.analytic _ (mem_ball_self b.pos))
    (right_ne_zero_of_mul_eq_one b.derivative) b.center (nonmultiple b s l)

public lemma center_residue (a : ↑centers) (k : ℕ) :
    residue ((index a+1)*k) a = (((index a+1)*k : ℕ) : ℂ) * coefficient a k :=
  residue_multiple (inverseBranch a) (index_spec a).2 k

public lemma first_residue (a : ↑centers) :
    residue (index a+1) a = (index a+1:ℂ) * (centerDerivative a.val (index a))⁻¹ := by
  simpa [coefficient_one] using center_residue a 1

public lemma support (a : ↑centers) (l : ¬index a+1 ∣ i) : residue i a = 0 :=
  residue_skips (inverseBranch a) (index_spec a).2 l

end
end MandelbrotArea.Periods.Susceptibility
