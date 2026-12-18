module

public import MandelbrotArea.RadialSumOffsetAbel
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
# The exact endpoint values of the first two diagonals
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

@[expose] public def firstValue (x : ℝ) :=
  (2*x + Real.log (1-x))/(4*scale x)

@[expose] public def nextValue (x : ℝ) :=
  1/4 + Real.log (1-x)/(4*scale x)

public lemma first_real (u : 0 < x) (v : x < 1/2) :
    HasSum (fun n ↦ (diagonal 0 n:ℝ) * scale x ^ n) (firstValue x) := by
  apply Complex.hasSum_ofReal.mp
  rw [firstValue,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_log (by linarith)]
  push_cast
  change HasSum _ ((2*(x:ℂ)+Complex.log (1-x))/(4*(scale x:ℂ)))
  rw [show (scale x:ℂ)=arg x by simp [arg,scale]]
  refine (initial (inside _ u v)).congr_fun fun i ↦ ?_
  exact series_eq_pair 0 i x

public lemma next_real (u : 0 < x) (v : x < 1/2) :
    HasSum (fun n ↦ (diagonal 1 n:ℝ) * scale x ^ n) (nextValue x) := by
  apply Complex.hasSum_ofReal.mp
  rw [nextValue,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_log
    (by linarith)]
  push_cast
  rw [show (scale x:ℂ)=arg x by simp [arg,scale]]
  refine (next (inside _ u v)).congr_fun fun i ↦ ?_
  exact series_eq_pair 1 i x

public lemma first_boundary :
    HasSum (fun n ↦ (diagonal 0 n:ℝ) * scale (1/2) ^ n) (firstValue (1/2)) := by
  refine abel ?_ ?_ fun _ ↦ first_real
  · intro i
    simp only [Pi.zero_apply,diagonal_zero]
    positivity
  unfold firstValue scale
  fun_prop (disch:=norm_num)

public lemma next_boundary :
    HasSum (fun n ↦ (diagonal 1 n:ℝ) * scale (1/2) ^ n) (nextValue (1/2)) := by
  have t : 0 ≤ fun n ↦ -(diagonal 1 n:ℝ) := by
    intro n
    simp only [Pi.zero_apply,diagonal_one]
    split_ifs with h
    · subst n; norm_num
    rw [zero_sub,Rat.cast_neg,neg_neg]
    positivity
  have h : ContinuousAt (fun x ↦ -nextValue x) (1/2) := by
    unfold nextValue scale
    fun_prop (disch:=norm_num)
  have d := (abel t h (fun x u v ↦ by simpa only [neg_mul] using (next_real u v).neg)).neg
  simpa only [neg_mul,neg_neg] using d

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
