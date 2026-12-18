module

public import MandelbrotArea.RadialSumSplitSelector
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
# Computing one conjugate contribution by real polynomial arithmetic
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Split

open Susceptibility
open Lauricella (K)

open scoped Classical
open Polynomial

public lemma interpolate (A : ℚ[X]) (u : Pair p) :
    ∑ i ∈ Finset.range (degree p), (other u).coeff i * (powers p A i:ℂ) =
      mass A u * (other u).eval (point u) := by
  simp only [powers_eq,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single u]
  · rw [eval_eq_sum_range' (smaller u),Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · intro v _ a
    have b : (other u).eval (point v) = 0 :=
      Lagrange.eval_nodal_at_node (Finset.mem_erase.mpr ⟨a,Finset.mem_univ _⟩)
    rw [← mul_zero (mass A v),← b,eval_eq_sum_range' (smaller u),Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  exact fun h ↦ (h (Finset.mem_univ _)).elim

public lemma no_collision (u : Pair p) : (other u).eval (point u) ≠ 0 := by
  rw [other,Lagrange.eval_nodal]
  exact Finset.prod_ne_zero_iff.mpr fun v h ↦ sub_ne_zero.mpr fun e ↦
    (Finset.mem_erase.mp h).1 (injective p e.symm)

@[expose] public def divide (p : ℕ) (x : ℝ) : ℝ[X] :=
  (selector p).map (algebraMap ℚ ℝ) / (X - C x)

public lemma map_divide (u : Node p) :
    (divide p (realPoint u)).map Complex.ofRealHom = other (u,flip p u) := by
  rw [divide,Polynomial.map_div,Polynomial.map_map,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,show Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ from
      Subsingleton.elim _ _,← Arithmetic.complexPoly,selector_eq]
  change polynomial p / (X-C (realPoint u:ℂ)) = _
  rw [cast_realPoint,other,Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ _)]
  rfl

public lemma map_divide_eval (u : Node p) :
    (↑((divide p (realPoint u)).eval (realPoint u)):ℂ) =
      (other (u,flip p u)).eval (point (u,flip p u)) := by
  conv_rhs =>
    rw [← map_divide,← cast_realPoint]
  exact (eval_map_apply Complex.ofRealHom _).symm

public theorem denominator (b : x ∈ select p) : (divide p x).eval x ≠ 0 := by
  obtain ⟨u,rfl⟩ := (select_iff _ _).mp b
  exact fun e ↦ no_collision (u,flip p u) (by rw [← map_divide_eval,e,Complex.ofReal_zero])

@[expose] public def score (p : ℕ) (A : ℚ[X]) (x : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (degree p), (divide p x).coeff i * (powers p A i:ℝ)) /
    (divide p x).eval x

public theorem score_eq (A : ℚ[X]) (u : Node p) :
    (score p A (realPoint u):ℂ) = mass A (u,flip p u) := by
  rw [score,Complex.ofReal_div,Complex.ofReal_sum,map_divide_eval,
    div_eq_iff (no_collision _),← interpolate]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_mul,Complex.ofReal_ratCast,← map_divide,coeff_map]
  rfl

end TracePair.Split

end
end MandelbrotArea.Periods.RadialSum
