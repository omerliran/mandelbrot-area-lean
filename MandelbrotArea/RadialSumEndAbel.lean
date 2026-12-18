module

public import MandelbrotArea.RadialSumEndAverage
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
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# Abelian continuation of the positive series to radius one
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Endpoint

open Susceptibility Rotation
open Real (circleAverage)
open Complex (I)
variable {u v : ℂ} {r s : ℕ}

public lemma term_pos (q r : ℕ) (x : ℝ) : 0 ≤ term q x r := by
  have := Band.A_pos q r
  have := Band.D_pos q r
  rw [term]
  positivity

public lemma term_cont (q r : ℕ) :
    Tendsto (fun x ↦ term q x r) (𝓝[<] (1:ℝ)) (𝓝 (term q 1 r)) := by
  have a : ContinuousAt (fun x ↦ term q x r) 1 := by unfold term;fun_prop
  exact a.tendsto.mono_left nhdsWithin_le_nhds

public lemma section_bound (t : 0 < q) (S : Finset ℕ) :
    ∑ r ∈ S, term q 1 r ≤ (average q 1).re := by
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum S (fun r _ ↦ term_cont q r))
    (Complex.continuous_re.continuousAt.tendsto.comp (average_limit q)) ?_
  filter_upwards [near_one] with x e
  have y : HasSum (term q x) (average q x).re := by
    simpa only [Complex.ofReal_re] using
      Complex.hasSum_re (series t (by linarith [e.1]) e.2)
  exact (y.summable.sum_le_tsum S (fun i _ ↦ term_pos _ i _)).trans_eq y.tsum_eq

public lemma summable (t : 0 < q) : Summable (term q 1) :=
  summable_of_sum_le (fun i ↦ term_pos q i 1) (section_bound t)

public theorem series_one (t : 0 < q) :
    HasSum (fun r ↦ (term q 1 r:ℂ)) (average q 1) := by
  have y : Tendsto (fun x ↦ ∑' r, (term q x r:ℂ)) (𝓝[<] (1:ℝ))
      (𝓝 (∑' r, (term q 1 r:ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (f:=fun x r ↦ (term q x r:ℂ)) (summable t)
      (fun r ↦ Complex.continuous_ofReal.continuousAt.tendsto.comp (term_cont q r)) ?_
    filter_upwards [near_one] with x e
    intro r
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (term_pos _ _ _),term,term]
    have := Band.A_pos q r
    have := Band.D_pos q r
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by nlinarith [e.1,e.2] : x^2/16 ≤ (1:ℝ)^2/16) _) (by positivity)
  have u : Tendsto (fun x ↦ ∑' r, (term q x r:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 (average q 1)) := by
    refine (average_limit q).congr' ?_
    filter_upwards [near_one] with x e
    exact (series t (by linarith [e.1]) e.2).tsum_eq.symm
  rw [← tendsto_nhds_unique y u]
  exact (Complex.summable_ofReal.mpr (summable t)).hasSum

public theorem model_average (t : 0 < q) :
    (Forward.choose q:ℂ)/16^q * Hyper.model q (1/16) = average q 1 := by
  have h : (Forward.choose q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Forward.choose_pos q).ne'
  rw [Hyper.representation t,←tsum_mul_left,←(series_one t).tsum_eq]
  refine tsum_congr fun r ↦ ?_
  rw [Hyper.coefficient,term]
  push_cast
  rw [pow_add,one_pow,div_pow,div_pow,one_pow,one_pow]
  field_simp

end TracePair.Endpoint

end
end MandelbrotArea.Periods.RadialSum
