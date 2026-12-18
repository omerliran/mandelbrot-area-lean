module

public import MandelbrotArea.RadialSumProjectRecover
public import MandelbrotArea.RecoverZeros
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
# Degree bounds for the minimal recurrence
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Project

open Susceptibility
open Lauricella (K)

open Polynomial
open scoped Classical

@[expose] public def budget (n : ℕ) := 4^n * (2*n+1)

public lemma pairs_card (n : ℕ) : (pairs n).card = 4^n := by
  rw [pairs,Finset.card_product,Recovery.roots_card,← mul_pow]
  rfl

public lemma length_le (n : ℕ) (i : Label) : length n i ≤ 2*n+1 := by
  have d := Nat.div_le_self (n+1) (duration i.1.val)
  have e := Nat.div_le_self (n+1) (duration i.2.val)
  unfold length rank
  omega

public theorem degree (n : ℕ) : (minimal n).natDegree = ∑ i ∈ pairs n, length n i := by
  rw [minimal,natDegree_prod_of_monic _ _ (fun i _ ↦ factor_monic n i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [factor,natDegree_pow,natDegree_X_sub_C,mul_one]

public theorem bounds (n : ℕ) : 4^n ≤ (minimal n).natDegree ∧
    (minimal n).natDegree ≤ budget n := by
  rw [degree,budget,← pairs_card]
  constructor
  · have t : ∑ _ ∈ pairs n, 1 ≤ ∑ i ∈ pairs n, length n i :=
      Finset.sum_le_sum fun i _ ↦ Nat.succ_pos _
    simpa using t
  have t : ∑ i ∈ pairs n, length n i ≤ ∑ _ ∈ pairs n, (2*n+1) :=
    Finset.sum_le_sum fun _ _ ↦ length_le _ _
  simpa using t

public lemma nontrivial (n : ℕ) : minimal n ≠ 1 := by
  intro h
  have e := (bounds n).1
  rw [h,natDegree_one] at e
  exact (not_lt.mpr e) (by positivity)

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
