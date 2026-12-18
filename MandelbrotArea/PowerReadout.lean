module

public import MandelbrotArea.SlopeError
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
Recovering exterior coefficients from the normalized logarithmic derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


/-- Exponentiation after dividing the nonconstant coefficients by their indices. -/
@[expose] public def integrateExp (s : ℕ → ℂ) (n : ℕ) : ℕ → ℂ
  | 0 => 1
  | k+1 => n / (k+1:ℂ) * ∑ i ∈ Finset.range (k+1),
      if _ : i < k+1 then integrateExp s n i * s (k+1-i) else 0
termination_by k => k

public lemma integrateExp_step (s : ℕ → ℂ) (n k : ℕ) :
    integrateExp s n (k+1) = n / (k+1:ℂ) * ∑ i ∈ Finset.range (k+1),
      integrateExp s n i * s (k+1-i) := by
  rw [integrateExp]
  congr 1
  exact Finset.sum_congr rfl fun i l ↦ by rw [dite_eq_left (Finset.mem_range.mp l)]

variable {F : ℂ → ℂ} {N : ℕ}

public lemma Coordinate.step (u : Coordinate F) (n : ℕ) (l : k+1 < 2^N) :
    coeff (fun z ↦ F z ^ n) (k+1) = n / (k+1:ℂ) * ∑ i ∈ Finset.range (k+1),
      coeff (fun z ↦ F z ^ n) i * coeff (slope N) (k+1-i) := by
  let G := fun z ↦ F z ^ n
  have p : AnalyticAt ℂ G 0 := u.analytic.fun_pow n
  have a := slope_analytic N
  have e := compare_coeff (u.slope_power N n) (analyticAt_id.fun_mul p.deriv)
    ((analyticAt_const.fun_mul a).fun_mul p) l
  have m : (fun z ↦ (n:ℂ)*slope N z*F z ^ n) = fun z ↦ (n:ℂ)*(G z*slope N z) :=
    funext fun z ↦ by dsimp [G]; ring
  rw [Reversion.shift p.deriv,Reversion.diff,m,Reversion.scale (p.fun_mul a),
    coeff_mul p a,Finset.sum_range_succ,Nat.sub_self,Reversion.zero,slope_zero,
    mul_zero,add_zero] at e
  rw [div_mul_eq_mul_div,eq_div_iff (show (k+1:ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k),
    mul_comm]
  exact e

public theorem Coordinate.read (u : Coordinate F) (n : ℕ) (l : k < 2^N) :
    integrateExp (coeff (slope N)) n k = coeff (fun z ↦ F z ^ n) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [integrateExp,Reversion.zero,u.start,one_pow]
    | succ k =>
      rw [integrateExp_step,u.step _ l]
      congr 1
      exact Finset.sum_congr rfl fun i t ↦ by
        rw [ih i (Finset.mem_range.mp t) ((Finset.mem_range.mp t).trans l)]

public theorem read_exterior (l : n+1 < 2^N) :
    integrateExp (coeff (slope N)) n (n+1) = -(n:ℂ) * b n := by
  obtain ⟨F,u⟩ := exists_coordinate
  rw [u.read _ l,u.coefficient]

end
end MandelbrotArea.Periods.Susceptibility
