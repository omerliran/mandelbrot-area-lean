module

public import MandelbrotArea.RadialSumOffsetAll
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
# The leading two normalized Laurent diagonals
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Offset

open Susceptibility
open LogMean.Post.Laurent (First Double)
open LogMean.Post
open Project (channel allPairs)

open Polynomial

private lemma tr0 (j : ℕ) : Project.traceJet 0 j = 0 := by
  rw [Project.traceJet_step]
  simp

private lemma tr1 (j : ℕ) : Project.traceJet 1 j = Project.inverseJet 1 j := by
  rw [Project.traceJet_step]
  simp [tr0]

private lemma div0 (D A : ℕ → ℚ) : Project.divide D A 0 = A 0 := by
  rw [Project.divide_step]
  simp

private lemma div1 (D A : ℕ → ℚ) : Project.divide D A 1 = A 1 - D 1 * A 0 := by
  rw [Project.divide_step]
  simp [div0]

public lemma zero_one : normalized 1 0 = 0 := by
  norm_num [normalized,Project.input,tr1,Project.inverseJet,div1,div0,Project.orbitJet,degreeOffset]

public lemma one_one : normalized 1 1 = -1/2 := by
  rw [normalized,Project.input,ite_eq_left (by omega),Project.traceJet_step]
  norm_num [tr1,tr0,Project.inverseJet,div1,div0,Project.orbitJet,degreeOffset,Finset.sum_range_succ]

public lemma one (h : 0 < n) : normalized 1 n = -1/2 := by
  have e : ∀ z : ℚ, (model 0).eval z = (model 0).eval 1 := by
    intro z
    simp only [model,eval_mul,eval_C,eval_finsetSum,binomial,Finset.range_zero,
      Finset.prod_empty,eval_one]
  have t := e (n:ℚ)
  rw [eventual (m:=0) (n:=n) (by omega),
    ← Nat.cast_one (R:=ℚ),eventual (m:=0) (n:=1) (by decide),one_one] at t
  exact t

public lemma diagonal_zero (n : ℕ) :
    diagonal 0 n = ((2*n).choose n:ℚ) / (4*(n+1:ℚ)^2) := by
  rw [diagonal_eq,Finset.sum_range_one]
  simp only [pair,choose,origin,Nat.add_zero,Nat.sub_zero,Split.factor,min_self,
    max_self,pow_zero,Split.scalar]
  field_simp
  ring

public lemma diagonal_one (n : ℕ) :
    diagonal 1 n = (if n=0 then 1/4 else 0) - ((2*n+1).choose n:ℚ)/(4*(n+1:ℚ)) := by
  rw [diagonal_eq,Finset.sum_range_succ,Finset.sum_range_one]
  simp only [Nat.sub_zero,Nat.sub_self,swapped 1 0]
  by_cases e : n = 0
  · subst n
    norm_num [pair,zero_one]
  norm_num [Split.factor,Split.scalar,pair,one (Nat.pos_of_ne_zero e),origin,e,choose]
  field_simp
  ring

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
