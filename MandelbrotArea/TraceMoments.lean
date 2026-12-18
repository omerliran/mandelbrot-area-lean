module

public import MandelbrotArea.AllMoments
public import MandelbrotArea.PowerReadout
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
Parameter moments in all degrees
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}



/-- Tₙ(1/z), with its removable singularity filled in at zero. -/
@[expose] public def reflected (n : ℕ) (z : ℂ) :=
  z^n * extract n (reversed z)

public lemma reflected_at (n : ℕ) : AnalyticAt ℂ (reflected n) 0 :=
  (analyticAt_id.fun_pow _).fun_mul
    (extract_analytic (B:=reversed) (fun _ ↦ rfl) reversed_at _)

public lemma reflected_base (z : ℂ) : reflected 0 z = 0 := by
  rw [reflected,extract_rec _ (show reversed z 0 = 1 by rfl)]
  simp

public lemma reflected_zero (n : ℕ) : reflected n 0 = 0 := by
  cases n with
  | zero => exact reflected_base _
  | succ n => simp [reflected]

public lemma reflected_eq (e : z ≠ 0) (n : ℕ) : reflected n z⁻¹ = trace n z := by
  rw [reflected,extract_off (d:=reversed z⁻¹) rfl (reversed_eq (inv_ne_zero e)),
    inv_inv,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ e)]

public theorem all_tests (n m : ℕ) :
    coeff (reflected (n+1)) (m+1) =
      ∑ a ∈ candidates (n+1), tested n a (· ^ m) :=
  (plain_parts _).all_moments (reflected_at _) (reflected_zero _)
    (fun _ y ↦ reflected_eq y _) m

public theorem trace_moments (n m : ℕ) :
    coeff (reflected (n+1)) (m+1) =
      (n+1:ℂ)/(m+1:ℂ) * ∑ a ∈ roots n,
        coeff (fun z ↦ (inverseBranch a).g z^(m+1)) ((n+1)/duration a) := by
  rw [all_tests,assemble (f:=fun z ↦ z^m) (fun _ _ ↦ analyticAt_id.pow m)]
  rw [div_mul_eq_mul_div,eq_div_iff (show (m+1:ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m),
    mul_comm,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ t ↦ power_kernel t m

end
end MandelbrotArea.Periods.Susceptibility
