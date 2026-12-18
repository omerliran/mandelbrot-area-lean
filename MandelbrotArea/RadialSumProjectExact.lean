module

public import MandelbrotArea.RadialSumProjectTest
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
# Exact squared Taylor coefficients from the single reflected critical trace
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

open scoped Classical

public lemma order (u : Node p) : duration (central u.val).val = p := by
  rw [cycle,mark_time]
  have h := period_pos u.val
  rw [Collar.mem_block.mp u.property] at h
  omega

public lemma root (h : p ∣ n+1) (u : Node p) : central u.val ∈ Susceptibility.roots n := by
  rw [root_iff,order u]
  exact h

public theorem singular {u v : ↑centers} (h : u ∈ Susceptibility.roots n)
    (t : v ∈ Susceptibility.roots n) :
    Polynomial.aeval shift (isolate n (Split.project u.val v.val)) (allPairs n) =
      mix (localTrace n u.val) (localTrace n v.val) := by
  rw [split_pairs,map_sum,Finset.sum_eq_single_of_mem u h]
  · rw [map_sum,Finset.sum_eq_single_of_mem v t]
    · exact isolate_self h t
    intro b d e
    refine isolate_away h d fun a ↦ e (Subtype.ext ?_)
    exact (Split.distinguish u.property v.property u.property b.property a).2.symm
  intro a d e
  rw [map_sum]
  refine Finset.sum_eq_zero fun b l ↦ isolate_away d l fun q ↦ e (Subtype.ext ?_)
  exact (Split.distinguish u.property v.property a.property b.property q).1.symm

public theorem selected_trace (h : p ∣ n+1) (u : Node p) :
    evaluate (isolate n (Split.realPoint u:ℂ)) (allPairs n) =
      (‖column ((n+1)/p) u‖^2:ℝ) := by
  rw [evaluate_eq,Split.cast_realPoint,Split.point]
  have t := root h u
  have d := root h (Split.flip p u)
  rw [singular t d,at_zero,local_value t,local_value d,order,order]
  change column ((n+1)/p) u * column ((n+1)/p) (Split.flip p u) = _
  rw [Split.flip_column,Complex.mul_conj,Complex.normSq_eq_norm_sq]

@[expose] public def amount (n p : ℕ) :=
  (((n+1)/p:ℕ):ℝ) * ∑ x ∈ Split.select p,
    (evaluate (isolate n (x:ℂ)) (allPairs n)).re

public theorem amount_eq (h : p ∣ n+1) :
    amount n p = contribution p ((n+1)/p) := by
  rw [amount,Split.points,Finset.sum_image (Split.real_inj p).injOn,contribution,size]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [selected_trace h,Complex.ofReal_re]

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
