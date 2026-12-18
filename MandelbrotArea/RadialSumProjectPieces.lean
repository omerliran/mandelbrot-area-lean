module

public import MandelbrotArea.RadialSumProjectNumerator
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
# Deflation and invariant summands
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

variable {t : Label}
@[expose] public def piece (n : ℕ) (t : Label) :=
  mix (localTrace n t.1.val) (localTrace n t.2.val)

@[expose] public def others (n : ℕ) (t : Label) :=
  ∑ i ∈ (pairs n).erase t, piece n i

public lemma pieces (h : t ∈ pairs n) :
    allPairs n = piece n t + others n t := by
  rw [others,Finset.add_sum_erase _ _ h,pairs,Finset.sum_product,split_pairs]
  rfl

public theorem deflate_eq (h : t ∈ pairs n) :
    deflate (minimal n) (site t) = ∏ i ∈ (pairs n).erase t, factor n i := by
  apply mul_left_cancel₀ (factor_monic n t).ne_zero
  rw [Finset.mul_prod_erase _ _ h]
  have u := inflate (minimal n) (site t)
  rw [count_site h] at u
  exact u

public lemma local_recurs (h : t ∈ pairs n) : recurs (piece n t) (factor n t) := by
  rw [recurs,factor,_root_.map_pow]
  exact next_zero (Finset.mem_product.mp h).1 (Finset.mem_product.mp h).2

public theorem complement_recurs (h : t ∈ pairs n) :
    recurs (others n t) (deflate (minimal n) (site t)) := by
  rw [recurs,others,deflate_eq h,_root_.map_sum]
  refine Finset.sum_eq_zero fun i l ↦ ?_
  exact (local_recurs (Finset.mem_erase.mp l).2).multiple
    (Finset.dvd_prod_of_mem (factor n) l)

public lemma germ_add (P : ℂ[X]) (s u : ListSpace) (a : ℂ) :
    germ P (s+u) a = fun z ↦ germ P s a z + germ P u a z := by
  funext z
  simp only [germ,numerator,evaluate_eq,_root_.map_add,Pi.add_apply,add_div]

public lemma germ_vanishes {P : ℂ[X]} (e : P ≠ 0) {s : ListSpace}
    (h : recurs s (deflate P a)) (j : ℕ) (l : j < rootMultiplicity a P) :
    coeff (germ P s a) j = 0 := by
  have d : germ P s a = fun z ↦ z^rootMultiplicity a P *
      (numerator (deflate P a) s (a+z) / (deflate P a).eval (a+z)) := by
    funext z
    rw [germ]
    conv_lhs => arg 1; arg 1; rw [← inflate P a]
    rw [numerator_mul h,eval_pow,eval_sub,eval_X,eval_C,add_sub_cancel_left,mul_div_assoc]
  rw [d,coeff_shift ((analytic_numerator _ _ _).fun_div (analytic_eval _ _)
    (by rw [add_zero]; exact nonsingular e a)),ite_eq_right (not_le.mpr l)]

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
