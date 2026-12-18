module

public import MandelbrotArea.DiskDeterminant
public import MandelbrotArea.TraceMeans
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.OfScalars
import Ray.Analytic.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A convergent trace logarithm

The finite recurrence identifies all coefficients of the analytic
logarithm whose value at zero is zero.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm
variable {t u : ℂ} {r R B : ℝ}

public lemma log_derivative (h : InfiniteReturns c) (v : AnalyticOnNhd ℂ g (ball 0 1))
    (e : ∀ z ∈ ball (0:ℂ) 1, determinant c z = Complex.exp (g z)) :
    deriv (determinant c) =ᶠ[𝓝 0] fun z ↦ deriv g z * determinant c z := by
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z a
  have w := ((determinant_analytic h z a).differentiableAt.hasDerivAt).unique
    ((v z a).differentiableAt.hasDerivAt.cexp.congr_of_eventuallyEq
      (show determinant c =ᶠ[𝓝 z] fun u ↦ Complex.exp (g u) from
        (isOpen_ball.eventually_mem a).mono e))
  rw [w,e z a,mul_comm]

public lemma log_derivative_coeff (h : InfiniteReturns c) (v : AnalyticOnNhd ℂ g (ball 0 1))
    (e : ∀ z ∈ ball (0:ℂ) 1, determinant c z = Complex.exp (g z)) (n : ℕ) :
    coeff (deriv g) n = trace (n+1) c := by
  have m := mem_ball_self (x:=(0:ℂ)) one_pos
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have y := coeff_congr (log_derivative h v e) n
    rw [Reversion.diff,determinant_coeff h,coeff_mul (v 0 m).deriv (determinant_analytic h 0 m)] at y
    simp_rw [determinant_coeff h] at y
    have l := convolve (n+1) c
    rw [Nat.cast_succ,Nat.add_sub_cancel] at l
    have a := y.symm.trans l
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.sub_self,show dyn c 0 = 1 from rfl,
      inv_one,mul_one,mul_one] at a
    have b := Finset.sum_congr (s₁:=Finset.range n) rfl
      (fun i m ↦ congrArg (· * (dyn c (n-i))⁻¹) (ih i (Finset.mem_range.mp m)))
    rw [b] at a
    exact add_left_cancel a

@[expose] public def logarithm (c t : ℂ) := ∑' n : ℕ, t^n * (trace n c / n)

public theorem log_series (h : InfiniteReturns c) :
    AnalyticOnNhd ℂ (logarithm c) (ball 0 1) ∧
    (∀ z ∈ ball (0:ℂ) 1, determinant c z = Complex.exp (logarithm c z)) ∧
    ∀ z ∈ ball (0:ℂ) 1, HasSum (fun n : ℕ ↦ z^n * (trace n c / n)) (logarithm c z) := by
  obtain ⟨g,v,a,e⟩ := determinant_log h
  have u (n : ℕ) : coeff g n = trace n c / n := by
    cases n with
    | zero => simp [Reversion.zero,a]
    | succ n =>
      have k := log_derivative_coeff h v e n
      rw [Reversion.diff] at k
      rw [eq_div_iff (by exact_mod_cast Nat.succ_ne_zero n),Nat.cast_succ,mul_comm]
      exact k
  have w (z) (p : z ∈ ball (0:ℂ) 1) : HasSum (fun n : ℕ ↦ z^n * (trace n c / n)) (g z) := by
    refine (Complex.hasSum_taylorSeries_on_ball v.differentiableOn p).congr_fun (fun i ↦ ?_)
    rw [← u]
    simp [coeff,div_eq_mul_inv,mul_comm,mul_left_comm]
  have j : EqOn (logarithm c) g (ball 0 1) := fun z p ↦ (w z p).tsum_eq
  refine ⟨fun z p ↦ (v z p).congr ?_,fun z p ↦ by rw [j p,e z p],
    fun z p ↦ by rw [j p]; exact w z p⟩
  exact (isOpen_ball.eventually_mem p).mono fun _ q ↦ (j q).symm

end
end MandelbrotArea.Periods.Susceptibility
