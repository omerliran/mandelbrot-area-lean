module

public import MandelbrotArea.TreeInverseParameter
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
# A Newton identity and high order decay at infinity
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

open Bornology

public lemma tree_constant (c : ℂ) : constantCoeff (series c)⁻¹ = 1 := by
  have h := congrArg constantCoeff
    (PowerSeries.inv_mul_cancel (series c) (by rw [series_start]; exact one_ne_zero))
  rwa [map_mul,series_start,mul_one,map_one] at h

public lemma mass_zero (c : ℂ) : treeMass 0 c = 1 := by
  rw [treeMass,coeff_zero_eq_constantCoeff,tree_constant]

public lemma newton_series (c : ℂ) : logEuler (series c) + logEuler (series c)⁻¹ = 0 := by
  rw [← logEuler_product (by rw [series_start]; exact one_ne_zero)
    (by rw [tree_constant]; exact one_ne_zero),mul_comm,
    PowerSeries.inv_mul_cancel _ (by rw [series_start]; exact one_ne_zero)]
  simp [logEuler,euler]

public theorem tree_newton (c : ℂ) (n : ℕ) :
    (n+1:ℂ) * treeMass (n+1) c =
      - ∑ j ∈ Finset.range (n+1), treeMass j c * trace (n+1-j) c := by
  have e := euler_eq (F:=(series c)⁻¹) (by rw [tree_constant]; exact one_ne_zero)
  rw [eq_neg_of_add_eq_zero_right (newton_series c),neg_mul,mul_comm] at e
  have q := congrArg (cf (n+1)) e.symm
  rw [euler_coeff,Nat.cast_succ,map_neg,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    Nat.sub_self] at q
  have t : trace 0 c = 0 := by rw [trace_rec]; simp
  change _ = -( (∑ j ∈ Finset.range (n+1), treeMass j c * trace (n+1-j) c) +
      treeMass (n+1) c * trace 0 c) at q
  rwa [t,mul_zero,add_zero] at q

public theorem tree_limit (n : ℕ) :
    Tendsto (fun c ↦ c^n * treeMass n c) (cobounded ℂ) (𝓝 (1/(-2:ℂ)^n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n
    · simp [mass_zero]
    have t : ∀ j ∈ Finset.range (n+1),
        Tendsto (fun c ↦ c^(n+1)*(treeMass j c*trace (n+1-j) c))
          (cobounded ℂ) (𝓝 (-1 / (-2:ℂ)^(n+1))) := by
      intro j k
      have l := Finset.mem_range.mp k
      obtain ⟨i,y⟩ : ∃ i, n+1-j=i+1 := ⟨n-j,by omega⟩
      have d := (ih j l).mul (trace_limit i)
      rw [div_mul_div_comm,← pow_add,show j+(i+1) = n+1 by omega,one_mul] at d
      exact d.congr' (Eventually.of_forall fun w ↦ by rw [mul_mul_mul_comm,← pow_add,y,
        show j+(i+1) = n+1 by omega])
    have q := ((tendsto_finsetSum _ t).neg).div_const (n+1:ℂ)
    have a : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ,← Finset.mul_sum,
      ← mul_neg,← tree_newton] at q
    simpa only [neg_div,mul_neg,neg_neg,mul_div_cancel_left₀ _ a,
      mul_left_comm _ (n+1:ℂ)] using q

end
end MandelbrotArea.Periods.Susceptibility
