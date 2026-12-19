module

public import MandelbrotArea.RadialSumCandidateOddSlopes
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A closed identity for the nonlinear correction restricted to odd periods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Parity

open MandelbrotArea.Periods.RadialSum.Affine

open scoped Classical

@[expose] public def keep (f : ↑components → ℝ) (U : ↑components) :=
  if 2 ∣ period U then 0 else f U

/-- The area at odd periods greater than one. -/
@[expose] public def oddPart := ∑' U, keep rest U

public theorem odd_rest : HasSum (keep rest) oddPart := by
  have r := rest_total.summable.indicator {U | ¬ 2 ∣ period U}
  refine (r.congr ?_).hasSum
  intro U
  by_cases a : 2 ∣ period U
  · rw [keep,ite_eq_left a,indicator_of_notMem (show U ∉ {U | ¬2 ∣ period U} from not_not.mpr a)]
  · rw [keep,ite_eq_right a,indicator_of_mem (show U ∈ {U | ¬2 ∣ period U} from a)]

public lemma part_nonneg (U : ↑components) : 0 ≤ keep rest U := by
  unfold keep rest
  split
  · exact le_rfl
  · split
    · exact le_rfl
    · exact measureReal_nonneg

private lemma cross {f : ↑components → ℝ} {g : Turn → ℝ}
    (a : HasSum f x) (b : HasSum g y) : HasSum (fun e : Edge ↦ f e.1 * g e.2) (x*y) :=
  a.mul b (summable_mul_of_summable_norm a.summable.norm b.summable.norm)

private lemma main_fee :
    HasSum (fun w : Turn ↦ if 2 ∣ orderOf w.val then 0 else
      linearArea (Affine.target (first,w)) 1) (π*oddBase) := by
  refine (odd_slopes.mul_left π).congr_fun fun w ↦ ?_
  rw [transport,first_linear,turn]
  split <;> ring

public theorem odd_inherited : HasSum (keep inherited) (oddPart*oddWeight+π*oddBase) := by
  have a : HasSum (turn 2) oddWeight := by
    rw [← excluded_two]
    exact excluded_total (by decide)
  have b := cross odd_rest a
  have c := cross (hasSum_ite_eq first (1:ℝ)) main_fee
  rw [one_mul] at c
  apply (Affine.distinct.hasSum_iff ?_).mp
  · refine (b.add c).congr_fun ?_
    rintro ⟨U,w⟩
    obtain ⟨_,k⟩ := Affine.contact U w
    rw [Function.comp_apply,keep,k.periods,inherited_edge]
    simp only [Nat.prime_two.dvd_mul]
    by_cases u : U = first
    · subst U
      by_cases d : 2 ∣ orderOf w.val <;> simp [keep,rest,along,first_period,d]
    · by_cases p : 2 ∣ period U <;> by_cases d : 2 ∣ orderOf w.val <;>
        simp [keep,rest,along,turn,u,p,d]
  · intro U e
    simp [keep,inherited_zero e]

@[expose] public def oddSum := (1-oddWeight)*oddPart-π*oddBase

public theorem odd_corrections : HasSum (keep Affine.correction) oddSum := by
  have e : oddSum = oddPart-(oddPart*oddWeight+π*oddBase) := by unfold oddSum; ring
  rw [e]
  refine (odd_rest.sub odd_inherited).congr_fun ?_
  intro U
  by_cases a : 2 ∣ period U <;> simp [keep,correction_eq,a]

public theorem odd_balances :
    HasSum (fun n ↦ if 2 ∣ n then 0 else Affine.balance n) oddSum := by
  refine (odd_corrections.tsum_fiberwise period).congr_fun fun p ↦ ?_
  rw [tsum_subtype,tsum_eq_sum (s:=Collar.block p)]
  · by_cases h : 2 ∣ p
    · rw [ite_eq_left h]
      symm
      apply Finset.sum_eq_zero
      intro U e
      rw [indicator_of_mem (show U ∈ period ⁻¹' {p} from Collar.mem_block.mp e),
        keep,Collar.mem_block.mp e,ite_eq_left h]
    · rw [ite_eq_right h,Affine.balance]
      apply Finset.sum_congr rfl
      intro U e
      rw [indicator_of_mem (show U ∈ period ⁻¹' {p} from Collar.mem_block.mp e),
        keep,Collar.mem_block.mp e,ite_eq_right h]
  · exact fun U h ↦ indicator_of_notMem
      (show U ∉ period ⁻¹' {p} from mt Collar.mem_block.mpr h) _

public theorem even_balances :
    HasSum (fun n ↦ if 2 ∣ n then Affine.balance n else 0)
      ((∑' U,Affine.correction U)-oddSum) := by
  refine (Affine.balance_total.sub odd_balances).congr_fun fun p ↦ ?_
  split <;> simp

end Candidate.Parity

end
end MandelbrotArea.Periods.RadialSum
