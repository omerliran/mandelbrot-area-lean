module

public import MandelbrotArea.TreeInverseParts
public import MandelbrotArea.PushClosedDisk
public import MandelbrotArea.DiskDeterminant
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
# Nonvanishing of the finite inverse derivative polynomial on the closed disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

open Pushforward

variable (x : ↑centers)

public lemma finite_orbit :
    Orbit x.val (index x) (fun i ↦ critical i x.val) (reciprocal x.val) := by
  refine ⟨inv_one,fun _ _ ↦ rfl,?_⟩
  intro i m
  have w : 2 * critical i x.val ≠ 0 :=
    mul_ne_zero (by norm_num) ((index_spec x).2 _ m)
  rw [reciprocal,reciprocal,dyn_succ,mul_inv,← mul_assoc,mul_inv_cancel₀ w,one_mul]

public lemma center_bound : ‖x.val‖ ≤ 2 :=
  critical_bound (component_sub (componentOf x) (center_mem x)) 0

public lemma finite_terms (t : ℂ) :
    HasSum (weightedTerm x.val t) (signed (index x) (tune t (reciprocal x.val))) := by
  apply hasSum_sum_of_ne_finset_zero
  intro i e
  have u : index x+1 ≤ i := le_of_not_gt (fun v ↦ e (Finset.mem_range.mpr v))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [Nat.add_comm,weightedTerm,dies (index_spec x).1,inv_zero,mul_zero]

public lemma finite_det (t : ℂ) :
    determinant x.val t = signed (index x) (tune t (reciprocal x.val)) :=
  (finite_terms x t).tsum_eq

public lemma finite_coeff (n : ℕ) :
    MandelbrotArea.coeff (determinant x.val) n = reciprocal x.val n :=
  sum_coeff (b:=reciprocal x.val) (fun t _ ↦ (finite_terms x t).summable) n

public lemma finite_analytic (t : ℂ) : AnalyticAt ℂ (determinant x.val) t := by
  simp only [funext (finite_det x),signed,tune]
  exact Finset.analyticAt_fun_sum _ (fun _ _ ↦ (analyticAt_id.fun_pow _).fun_mul analyticAt_const)

/-- The last orbit weight controls how close the polynomial can come to
zero, including at the boundary of the disk. -/
public theorem center_spectral (d : ‖z‖ ≤ 1) :
    ‖z^(index x)*reciprocal x.val (index x)‖^2 ≤
      96 * total (index x) (reciprocal x.val) * ‖determinant x.val z‖ := by
  rw [finite_det]
  exact (finite_orbit x).spectral (center_bound x) rfl (index_spec x).1 d

public theorem center_nonvanishing (d : ‖z‖ ≤ 1) : determinant x.val z ≠ 0 := by
  rw [finite_det]
  exact (finite_orbit x).no_zero (center_bound x) rfl (index_spec x).1 d

end
end MandelbrotArea.Periods.Susceptibility
