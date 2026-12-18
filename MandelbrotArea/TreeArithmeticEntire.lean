module

public import MandelbrotArea.TreeArithmeticConjugate
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.TaylorSeries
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
# Entire continuation of the inverse derivative series along an escaping orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open Renorm

namespace Arithmetic

public lemma escape_nonzero (s : c ∉ M) (i : ℕ) : critical i c ≠ 0 :=
  fun h ↦ s (all_subset (centers_subset ⟨i,h⟩))

public lemma escape_dyn (s : c ∉ M) (i : ℕ) : dyn c i ≠ 0 :=
  center_nonzero (n:=i) (fun j _ ↦ escape_nonzero s j) _ le_rfl

public lemma adjacent (s : c ∉ M) (z : ℂ) (i : ℕ) :
    (2*‖critical i c‖)*‖weightedTerm c z (i+1)‖ = ‖z‖*‖weightedTerm c z i‖ := by
  have u : 2 * critical i c ≠ 0 := mul_ne_zero (by norm_num) (escape_nonzero s _)
  rw [show (2:ℝ)*‖critical i c‖ = ‖2*critical i c‖ by rw [norm_mul,Complex.norm_two],
    ← norm_mul,← norm_mul,weightedTerm,weightedTerm,dyn_succ,mul_inv,pow_succ',
    mul_left_comm (_ * critical i c),← mul_assoc _ _ (dyn c i)⁻¹,mul_inv_cancel₀ u,one_mul,mul_assoc]

public lemma escape_terms (s : c ∉ M) (z : ℂ) : Summable (weightedTerm c z) := by
  apply summable_of_ratio_norm_eventually_le (r:=1/2) (by norm_num)
  filter_upwards [(escape_large s).eventually (eventually_ge_atTop ‖z‖)] with i k
  apply le_of_mul_le_mul_left _ (show 0 < 2*‖critical i c‖ from
    mul_pos two_pos (norm_pos_iff.mpr (escape_nonzero s _)))
  rw [adjacent s]
  linarith only [mul_le_mul_of_nonneg_right k (norm_nonneg (weightedTerm c z i))]

public lemma escape_entire (s : c ∉ M) (z : ℂ) : AnalyticAt ℂ (determinant c) z := by
  have h : HasFPowerSeriesOnBall (determinant c) (.ofScalars ℂ (reciprocal c)) 0 ⊤ := by
    refine ⟨le_of_eq (FormalMultilinearSeries.radius_eq_top_of_summable_norm _ ?_).symm,
      by simp,?_⟩
    · intro r
      have u := (escape_terms s r).norm
      simpa only [FormalMultilinearSeries.ofScalars_norm,weightedTerm,norm_mul,
        norm_pow,Complex.norm_real,Real.norm_of_nonneg r.coe_nonneg,mul_comm,reciprocal] using u
    intro w _
    rw [zero_add]
    refine (escape_terms s w).hasSum.congr_fun ?_
    intro n
    rw [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm]
    rfl
  exact h.analyticOnNhd z (by simp)

public theorem escape_taylor (s : c ∉ M) :
    atOrigin (fun z ↦ (determinant c z)⁻¹) = (series c)⁻¹ := by
  rw [origin_inv (escape_entire s 0) (by rw [determinant_zero]; exact one_ne_zero)]
  exact congrArg Inv.inv (congrArg PowerSeries.mk
    (funext (sum_coeff (b:=reciprocal c) (fun t _ ↦ escape_terms s t))))

end Arithmetic

end
end MandelbrotArea.Periods.Susceptibility
