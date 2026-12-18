module

public import MandelbrotArea.TreeArithmeticScale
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
# A monomial approximates the whole determinant on the selected circle
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open Renorm

namespace Arithmetic

variable {R : ℝ}

namespace Circle
variable (e : Circle c n R) (s : c ∉ M) (hz : ‖z‖ = R)
include e s hz

public lemma early (d : i ≤ n) :
    7*(∑ j ∈ Finset.range i, ‖weightedTerm c z j‖) ≤ ‖weightedTerm c z i‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih (by omega),e.up s hz d]

public lemma late (i : ℕ) :
    7*(∑ j ∈ Finset.range i, ‖weightedTerm c z (j+(n+1))‖) + ‖weightedTerm c z (i+n)‖ ≤
      ‖weightedTerm c z n‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ,show i+1+n = i+n+1 by omega,← Nat.add_assoc i n 1]
    linarith only [ih,e.down s hz (i:=i+n) (by omega)]

public lemma upper_tail :
    7*‖∑' j, weightedTerm c z (j+(n+1))‖ ≤ ‖weightedTerm c z n‖ := by
  have v := ((summable_nat_add_iff (n+1)).mpr (escape_terms s z)).norm
  apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm v) (by norm_num : (0:ℝ) ≤ 7)).trans
  apply le_of_tendsto (v.hasSum.tendsto_sum_nat.const_mul 7)
  exact Eventually.of_forall fun i ↦ le_of_add_le_of_nonneg_left (e.late s hz i) (norm_nonneg _)

public theorem peak :
    7*‖determinant c z - weightedTerm c z n‖ ≤ 2*‖weightedTerm c z n‖ := by
  rw [determinant,← (escape_terms s z).sum_add_tsum_nat_add (n+1),Finset.sum_range_succ,
    add_right_comm,add_sub_cancel_right]
  have b := (norm_add_le (∑ j ∈ Finset.range n, weightedTerm c z j)
    (∑' j, weightedTerm c z (j+(n+1)))).trans
      (add_le_add (norm_sum_le _ _) le_rfl)
  linarith only [b,e.early s hz le_rfl,e.upper_tail s hz]

public lemma value_ne : determinant c z ≠ 0 := by
  have j : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ e.pos)
  have k : weightedTerm c z n ≠ 0 := mul_ne_zero (pow_ne_zero n j)
    (inv_ne_zero (escape_dyn s n))
  intro b
  have t := e.peak s hz
  rw [b,zero_sub,norm_neg] at t
  linarith [norm_pos_iff.mpr k]

public lemma reciprocal_bound :
    ‖weightedTerm c z n * (determinant c z)⁻¹ - 1‖ ≤ 2/5 := by
  have d := norm_pos_iff.mpr (e.value_ne s hz)
  rw [← div_eq_mul_inv,div_sub_one (e.value_ne s hz),norm_div,div_le_iff₀ d,norm_sub_rev]
  have v := norm_sub_norm_le (weightedTerm c z n) (determinant c z)
  rw [norm_sub_rev] at v
  linarith only [v,e.peak s hz]

end Circle

end Arithmetic

end
end MandelbrotArea.Periods.Susceptibility
