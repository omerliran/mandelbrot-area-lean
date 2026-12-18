module

public import MandelbrotArea.RadialSumPrime
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Why a common summable majorant for root quadratures fails
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

@[expose] public def shell (p q : ℕ) := ∑ U ∈ Collar.block p, sample U q

public lemma shell_limit (p : ℕ) : Tendsto (shell p) atTop (𝓝 (area p:ℂ)) := by
  rw [Collar.area_block,Complex.ofReal_sum]
  exact tendsto_finsetSum _ fun _ _ ↦ sample_limit _

public theorem prime_block (h : q.Prime) :
    shell q 1 = -(3*(π:ℂ)/8) / q := by
  simp_rw [shell,sample_one]
  exact prime h

public theorem shells_diverge : ¬ Summable (fun p ↦ shell p 1) := by
  intro a
  have d : -(3*(π:ℂ)/8) ≠ 0 := neg_ne_zero.mpr
    (div_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) (by norm_num))
  have s := (a.subtype Nat.Prime).mul_left (-(3*(π:ℂ)/8))⁻¹
  apply Nat.Primes.not_summable_one_div
  apply Complex.summable_ofReal.mp
  refine s.congr fun q ↦ ?_
  simp only [comp_apply,prime_block q.property]
  rw [← mul_div_assoc,inv_mul_cancel₀ d]
  push_cast
  rfl

public theorem roots_diverge : ¬ Summable rootFlux := by
  intro a
  apply shells_diverge
  refine (a.hasSum.tsum_fiberwise period).summable.congr fun p ↦ ?_
  rw [tsum_subtype,tsum_eq_sum (s:=Collar.block p)]
  · refine Finset.sum_congr rfl fun U h ↦ ?_
    rw [indicator_of_mem (show U ∈ period ⁻¹' {p} from Collar.mem_block.mp h),sample_one]
  · exact fun U h ↦ indicator_of_notMem
      (show U ∉ period ⁻¹' {p} from mt Collar.mem_block.mpr h) _

public theorem no_majorant (f : ℕ → ℝ) (s : Summable f) :
    ¬ ∀ p q, 0 < q → ‖shell p q‖ ≤ f p :=
  fun h ↦ shells_diverge (Summable.of_norm_bounded s fun p ↦ h p 1 one_pos)

end
end MandelbrotArea.Periods.RadialSum
