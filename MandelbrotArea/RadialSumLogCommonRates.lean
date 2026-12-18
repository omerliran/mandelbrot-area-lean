module

public import MandelbrotArea.RadialSumLogCommonWeighted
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
# Rational Taylor data for the endpoint responses
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Common

open Gap

open Post.Laurent

public lemma difference (a : RationalJet f) (b : RationalJet g) :
    RationalJet (fun c ↦ f c - g c) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using a.add
    ((RationalJet.const (Q.neg_mem Q.one_mem)).mul b)

public lemma half_input : RationalJet (fun c ↦ (1+c)/2) :=
  ((RationalJet.const Q.one_mem).add RationalJet.input).div (RationalJet.const q_two)
    (by norm_num)

public lemma section_jet (h : 0 < q) (j r : ℕ) :
    RationalJet (fun c ↦ sectionValue q ((1+c)/2) j r) := by
  have b : (fun c : ℂ ↦ 1-((1+c)/2)^q) 0 ≠ 0 := by
    simp only [add_zero]
    apply sub_ne_zero.mpr
    intro v
    have t : ‖(1/2:ℂ)^q‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (by norm_num) h.ne'
    rw [← v,norm_one] at t
    exact lt_irrefl _ t
  have a := difference (RationalJet.const Q.one_mem) (half_input.pow q)
  induction j generalizing r with
  | zero => exact (RationalJet.const Q.one_mem).div a b
  | succ j ih =>
    exact ((RationalJet.const (q_nat _)).add ((half_input.pow q).mul
      (rational_sum _ (fun i _ ↦ ih (r+i))))).div a b

public theorem formula_jet (j : ℕ) (h : 0 < q) :
    RationalJet (fun c ↦ rotationFormula j q (1+c)) := by
  have a := (RationalJet.const Q.one_mem).add RationalJet.input
  exact difference (rational_sum _ (fun m _ ↦ (RationalJet.const
    (filtered_rational j m (q*m))).mul (a.pow (q*m))))
    ((half_input.pow (q*(j+2))).mul (section_jet h j (q*(j+2)+2*j+1)))

public lemma endpoint_diff (a : RationalJet (fun c ↦ f (1+c))) :
    DifferentiableAt ℂ f 1 := by
  have e : AnalyticAt ℂ (fun c : ℂ ↦ c-1) 1 :=
    analyticAt_id.fun_sub analyticAt_const
  have b := a.analytic.comp_of_eq e (sub_self _)
  simpa only [Function.comp_def,add_sub_cancel] using b.differentiableAt

public lemma endpoint_rate (a : RationalJet (fun c ↦ f (1+c))) :
    deriv f 1 ∈ Q := by
  have e := a.inside 1
  have v := (endpoint_diff a).hasDerivAt
  have d : HasDerivAt (fun c ↦ f (1+c)) (deriv f 1) 0 := by
    have u : HasDerivAt f (deriv f 1) (1+0) := by simpa using v
    simpa only [Function.comp_def,mul_one] using u.comp 0 ((hasDerivAt_id' (0:ℂ)).const_add 1)
  simpa only [coeff,iteratedDeriv_one,d.deriv,Nat.factorial_one,Nat.cast_one,div_one] using e

@[expose] public def speed (j q : ℕ) := deriv (rotationFormula j q) 1

public theorem rational_speed (j : ℕ) (h : 0 < q) : speed j q ∈ Q :=
  endpoint_rate (formula_jet j h)

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
