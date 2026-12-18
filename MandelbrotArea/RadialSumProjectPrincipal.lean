module

public import MandelbrotArea.RadialSumProjectPieces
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
# Evaluation of every principal part of the rational function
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
open LogMean.Post
open scoped Classical
variable {t : Label}

public lemma singular_germ (h : t ∈ pairs n) :
    germ (minimal n) (piece n t) (site t) =ᶠ[𝓝 0]
      fun z ↦ numerator (factor n t) (piece n t) (site t+z) := by
  let D := deflate (minimal n) (site t)
  have e : D.eval (site t+0) ≠ 0 := by
    rw [add_zero]
    exact nonsingular (monic n).ne_zero _
  have d : minimal n = D * factor n t := by
    rw [mul_comm]
    have v := inflate (minimal n) (site t)
    rw [count_site h] at v
    exact v.symm
  filter_upwards [(analytic_eval D (site t)).continuousAt.eventually_ne e] with z u
  rw [germ]
  conv_lhs => arg 1; arg 1; rw [d]
  rw [numerator_mul (local_recurs h)]
  exact mul_div_cancel_left₀ _ u

public lemma single_coeff (s : ListSpace) (a : ℂ) (l : j < m) :
    coeff (fun z ↦ numerator ((X-C a)^m) s (a+z)) j = translated a s (m-1-j) := by
  let F (i : ℕ) (z : ℂ) := translated a s i * z^(m-1-i)
  have e : (fun z ↦ numerator ((X-C a)^m) s (a+z)) =
      fun z ↦ ∑ i ∈ Finset.range m, F i z := by
    funext z
    rw [numerator_power]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have t (i : ℕ) : AnalyticAt ℂ (fun z : ℂ ↦ z^(m-1-i)) 0 := analyticAt_id.fun_pow _
  rw [e,Laurent.sum_coeff _ F (fun i _ ↦ analyticAt_const.fun_mul (t i)),
    Finset.sum_eq_single_of_mem (m-1-j) (Finset.mem_range.mpr (by omega))]
  · rw [Reversion.scale (t _),Potential.monomial,ite_eq_left (by omega),mul_one]
  intro i y d
  rw [Finset.mem_range] at y
  rw [Reversion.scale (t _),Potential.monomial,ite_eq_right (by omega),mul_zero]

public theorem principal (h : t ∈ pairs n) (l : j < length n t) :
    coeff (germ (minimal n) (allPairs n) (site t)) j =
      translated (site t) (piece n t) (length n t-1-j) := by
  have e := (monic n).ne_zero
  have d := germ_vanishes e (complement_recurs h) j (by rw [count_site h]; exact l)
  rw [pieces h,germ_add,coeff_add (analytic_germ e _ _) (analytic_germ e _ _),d,
    add_zero,coeff_congr (singular_germ h)]
  exact single_coeff _ _ l

public theorem no_cancellation (h : t ∈ pairs n) :
    (form (minimal n) (allPairs n)).eval (site t) ≠ 0 := by
  have e := principal h (show 0 < length n t from Nat.succ_pos _)
  rw [Reversion.zero,germ,add_zero,← form_eval,length,Nat.add_sub_cancel,Nat.sub_zero] at e
  intro l
  rw [l,zero_div] at e
  exact last (Finset.mem_product.mp h).1 (Finset.mem_product.mp h).2 e.symm

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
