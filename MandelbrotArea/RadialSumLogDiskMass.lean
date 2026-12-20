module

public import MandelbrotArea.RadialSumLogDiskResponse
public import MandelbrotArea.RadialSumPairRadius
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A summable majorant for the whole logarithmic response
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}

/-- Every summand uses the parameter polynomial at a multiplier
and the center polynomial. -/
@[expose] public def total (s : ℝ) :=
  ∑' p : ℕ, change (moving p) s

@[expose] public def mass (i : ℕ × ℕ) := ((i.2:ℝ)+1)*row i.1 i.2

public theorem sum_mass :
    HasSum mass (volume.real attracting/π) := by
  have t := TracePair.contribution_total.prod_fiberwise TracePair.per_period
  have h : Summable mass := by
    refine (summable_prod_of_nonneg (fun i ↦ mul_nonneg (by positivity) (row_nonneg i.1 i.2))).mpr ?_
    exact ⟨fun p ↦ (first_moment p).summable,t.summable.congr fun p ↦ (first_moment p).tsum_eq.symm⟩
  exact h.hasSum_iff.mpr ((h.hasSum.prod_fiberwise first_moment).unique t)

public theorem response_total (a : 0 ≤ s) (b : s ≤ 1) :
    HasSum (fun i : ℕ × ℕ ↦ row i.1 i.2*s^(i.2+1)) (total s) ∧
      Summable (fun p ↦ change (moving p) s) := by
  have h : Summable (fun i : ℕ × ℕ ↦ row i.1 i.2*s^(i.2+1)) := by
    apply Summable.of_nonneg_of_le _ _ sum_mass.summable
    · exact fun i ↦ mul_nonneg (row_nonneg _ _) (pow_nonneg a _)
    intro i
    have w := row_nonneg i.1 i.2
    exact (mul_le_of_le_one_right w (pow_le_one₀ a b)).trans
      (le_mul_of_one_le_left w (le_add_of_nonneg_left (Nat.cast_nonneg i.2)))
  have q := h.hasSum.prod_fiberwise (fun p ↦ response p a b)
  exact ⟨h.hasSum_iff.mpr q.tsum_eq.symm,q.summable⟩

@[expose] public def secant (s : ℝ) (i : ℕ × ℕ) :=
  (∑ j ∈ Finset.range (i.2+1), s^j)*row i.1 i.2

public lemma secant_norm (a : 0 ≤ s) (b : s ≤ 1) (i : ℕ × ℕ) :
    ‖secant s i‖ ≤ mass i := by
  have w := row_nonneg i.1 i.2
  rw [secant,Real.norm_of_nonneg (by positivity),mass]
  apply mul_le_mul_of_nonneg_right _ w
  simpa using Finset.sum_le_sum (s:=Finset.range (i.2+1))
    (fun j _ ↦ pow_le_one₀ a b (n:=j))

public lemma secant_sum (a : 0 ≤ s) (b : s < 1) :
    HasSum (secant s) (slope total 1 s) := by
  have h := ((response_total a b.le).1.sub (response_total zero_le_one le_rfl).1).div_const (s-1)
  rw [slope_def_field]
  refine h.congr_fun fun i ↦ ?_
  rw [one_pow,mul_one,eq_div_iff (sub_ne_zero.mpr b.ne),secant,mul_right_comm,
    geom_sum_mul]
  ring

end
end MandelbrotArea.Periods.RadialSum.LogDisk
