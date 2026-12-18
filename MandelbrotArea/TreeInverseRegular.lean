module

public import MandelbrotArea.TreeInverseValue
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
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A finite polynomial and a geometric tail describe every regularized coefficient
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

/-- At a center the series as defined using totalized inversion is a
polynomial. The series extending the *regularized* nearby germs differs
from that polynomial by a geometric factor. -/
@[expose] public def centerFactor (a : ℂ) (p : ℕ) :=
  series a * remove p 2 * (remove p 1)⁻¹

public lemma dies (v : critical n a = 0) (i : ℕ) :
    dyn a (i+(n+1)) = 0 := by
  change mulAt a a (i+(n+1)) = 0
  rw [NeutralCycle.weight_add]
  have e := dyn_succ a n
  rw [v,mul_zero,zero_mul] at e
  change _ * dyn a (n+1) = _
  rw [e,mul_zero]

public lemma zero_tail (v : critical n a = 0) (i : ℕ) :
    cf (i+(n+1)) (series a) = 0 := by
  rw [series,PowerSeries.coeff_mk,reciprocal,dies v,inv_zero]

public lemma clears (a : ℂ) (p : 0 < q) :
    centerFactor a q * remove q 1 = series a * remove q 2 := by
  rw [centerFactor,mul_assoc,PowerSeries.inv_mul_cancel _
    (by rw [remove_constant p]; exact one_ne_zero),mul_one]

public lemma factor_low (a : ℂ) (l : i < q) :
    cf i (centerFactor a q) = reciprocal a i := by
  rw [← remove_low _ 1 l,clears _ (by omega),remove_low _ _ l,series,PowerSeries.coeff_mk]

public lemma factor_step (v : critical n a = 0) (i : ℕ) :
    cf (i+(n+1)) (centerFactor a (n+1)) =
      cf i (centerFactor a (n+1)) - cf i (series a) / 2 := by
  have h := congrArg (cf (i+(n+1))) (clears a (Nat.succ_pos n))
  rw [remove_step,remove_step,zero_tail v,div_one] at h
  linear_combination h

public lemma factor_high (v : critical n a = 0) (i : ℕ) :
    cf (i+(n+1)) (centerFactor a (n+1)) = reciprocal a (i%(n+1)) / 2 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [factor_step v]
    rcases lt_or_ge i (n+1) with l|l
    · rw [factor_low a l,Nat.mod_eq_of_lt l,series,PowerSeries.coeff_mk]
      ring
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_comm] at e
    subst i
    rw [ih j (by omega),zero_tail v,Nat.add_mod_right,zero_div,sub_zero]

public lemma factor_start (a : ℂ) (p : 0 < q) :
    constantCoeff (centerFactor a q) = 1 := by
  rw [← coeff_zero_eq_constantCoeff,factor_low a p,reciprocal]
  exact inv_one

public theorem regularized (b : Branch a n 1) (s : ∀ j < n, critical j a ≠ 0) (i : ℕ) :
    Fills (fun w ↦ cf i (series (b.g w) * remove (n+1) w))
      (cf i (centerFactor a (n+1))) := by
  rcases lt_or_ge i (n+1) with l|l
  · simp only [factor_low _ l,remove_low _ _ l,series,PowerSeries.coeff_mk,reciprocal]
    have u := b.analytic 0 (mem_ball_self b.pos)
    have d : dyn (b.g 0) i ≠ 0 := by rw [b.center]; exact center_nonzero s i (by omega)
    refine ⟨fun w ↦ (dyn (b.g w) i)⁻¹,((along u u i).2).fun_inv d,?_,EventuallyEq.rfl⟩
    simp only [b.center]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm (n+1)]
  simp only [remove_step,factor_high (returns_first b),series,PowerSeries.coeff_mk]
  exact finite_value b s j

end
end MandelbrotArea.Periods.Susceptibility
