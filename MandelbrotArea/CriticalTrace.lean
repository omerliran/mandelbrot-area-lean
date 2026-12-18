module

public import MandelbrotArea.CircuitPole
public import MandelbrotArea.FormalCycle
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
# The singular part of each rational trace from the critical orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

/-- The series is formal in X. Its coefficients are functions of the parameter. -/
@[expose] public def series (c : ℂ) := PowerSeries.mk (reciprocal c)

/-- The n-th coefficient of X H'(X) / H(X), where H is the inverse derivative series. -/
@[expose] public def trace (n : ℕ) (c : ℂ) : ℂ := cf n (logEuler (series c))

public lemma series_start (c : ℂ) : constantCoeff (series c) = 1 := by
  rw [series,constantCoeff_mk,reciprocal]
  exact inv_one

public lemma trace_rec (n : ℕ) (c : ℂ) :
    trace n c = n * (dyn c n)⁻¹ - ∑ i ∈ Finset.range n, trace i c * (dyn c (n-i))⁻¹ := by
  unfold trace
  rw [logEuler_rec (series_start c)]
  simp only [series,PowerSeries.coeff_mk,reciprocal]

variable (b : Branch a n 1) (s : ∀ j < n, critical j a ≠ 0)
include s

public lemma removes (i : ℕ) : Removable fun w ↦ cf i (series (b.g w) * remove (n+1) w) := by
  rcases lt_or_ge i (n+1) with l|l
  · simp only [remove_low _ _ l,series,PowerSeries.coeff_mk]
    exact (initial_unit b s (Nat.le_of_lt_succ l)).invert
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm (n+1)]
  simp only [remove_step,series,PowerSeries.coeff_mk]
  exact regular_difference b s j

public lemma decomposition (i : ℕ) :
    Removable fun w ↦ trace i (b.g w) + cf i (logEuler (remove (n+1) w)) := by
  let U := fun w ↦ series (b.g w) * remove (n+1) w
  have e : ∀ w, constantCoeff (U w) = 1 := fun w ↦ by
    unfold U
    rw [map_mul,series_start,remove_constant (Nat.succ_pos _),one_mul]
  apply (logEuler_removable e (removes b s) i).congr
  apply Eventually.of_forall
  intro w
  dsimp only [U,trace]
  rw [logEuler_product (by rw [series_start]; exact one_ne_zero)
    (by rw [remove_constant (Nat.succ_pos _)]; exact one_ne_zero),map_add]

public theorem principal (k : ℕ) :
    Removable fun w ↦ trace ((n+1)*(k+1)) (b.g w) - ((n:ℂ)+1) / w^(k+1) := by
  apply (decomposition b s _).congr
  apply Eventually.of_forall
  intro w
  dsimp only
  rw [contribution (Nat.succ_pos _),Nat.cast_succ,neg_div,sub_eq_add_neg]

public theorem nonmultiple (l : ¬n+1 ∣ i) : Removable fun w ↦ trace i (b.g w) := by
  apply (decomposition b s _).congr
  exact Eventually.of_forall fun w ↦ by dsimp only; rw [skips (Nat.succ_pos _) w l,add_zero]

end
end MandelbrotArea.Periods.Susceptibility
