module

public import MandelbrotArea.RadialSumProjectJets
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
# Symmetric rational correlations for the Hankel equations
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

@[expose] public def input (n j : ℕ) : ℚ :=
  (if n ≤ j then traceJet (n+1) (j-n) else 0) / (n+1:ℚ)

public theorem input_eq (n j : ℕ) : (input n j:ℂ) = channel n j := by
  rw [input,channel_eq,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
  split
  · rw [traceJet_eq]
    rfl
  rw [Rat.cast_zero]

@[expose] public def data (n j : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (j+1),
    (j.choose i:ℚ)*Split.factor i (j-i)*input n i*input n (j-i))/2

public lemma reverse_mix (s : ListSpace) (j : ℕ) :
    mix s s j = ∑ i ∈ Finset.range (j+1),
      (j.choose i:ℂ)*(1-Split.weight)^i*Split.weight^(j-i)*s i*s (j-i) := by
  rw [mix,← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i h ↦ ?_
  have e := Nat.le_of_lt_succ (Finset.mem_range.mp h)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self e,Nat.choose_symm e]
  ring

public theorem data_eq (n j : ℕ) : (data n j:ℂ) = allPairs n j := by
  rw [data,Rat.cast_div,Rat.cast_sum,allPairs,div_eq_iff (by norm_num),Rat.cast_ofNat,
    mul_two,reverse_mix (channel n) j]
  conv_rhs => arg 1; rw [← reverse_mix,mix]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Rat.cast_mul,Rat.cast_natCast,Split.factor_eq,input_eq]
  ring

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
