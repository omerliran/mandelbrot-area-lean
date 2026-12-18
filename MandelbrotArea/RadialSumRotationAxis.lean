module

public import MandelbrotArea.RadialSumRotationBase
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
# Selecting a rotated chart by the positive ray
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Rotation

open Susceptibility
open Lauricella (K)

open Product

@[expose] public def divided (U V : ↑components) (a z : ℂ) := base U 1 z / base V a z

public lemma divided_analytic (U V : ↑components) (h : ‖a‖ = 1) :
    AnalyticOnNhd ℂ (divided U V a) (closedBall 0 1) := by
  intro z t
  have y := mem_closedBall_zero_iff.mp t
  exact (base_analytic U norm_one y).fun_div (base_analytic V h y) (base_ne V h y)

public lemma divided_positive (s : period U = period V) (h : ‖a‖ = 1) (t : ‖z‖ = 1)
    (v : Positive (extended U z * conj (extended V (a*z)))) : Positive (divided U V a z) := by
  have u : ‖a*z‖ = 1 := by rw [norm_mul,h,t,one_mul]
  have e := ratio (point_ne _ u) v
  have d : (if period V = 1 then z else 1) ≠ 0 := by
    split
    · exact nonzero t
    exact one_ne_zero
  have b := base_value U (norm_one (α:=ℂ)) t.le
  rw [one_mul,s] at b
  rw [b,base_value V h t.le,mul_div_mul_left _ _ d] at e
  exact e

public theorem distinct (s : period U = period V) (h : ‖a‖ = 1)
    (d : ¬(U = V ∧ a = 1)) :
    ∀ᶠ z in codiscreteWithin (Metric.sphere (0:ℂ) 1),
      ¬Positive (extended U z * conj (extended V (a*z))) := by
  have t := divided_analytic U V h
  have u := divided_analytic (mirror U) (mirror V) (show ‖conj a‖ = 1 by simpa using h)
  rcases alternative t u with b|b
  · filter_upwards [self_mem_codiscreteWithin _] with z e
    have y := mem_sphere_zero_iff_norm.mp e
    intro v
    obtain ⟨r,l,k⟩ := divided_positive s h y v
    apply d
    refine rigid s h l fun w i ↦ ?_
    have f := (div_eq_iff (base_ne V h i.le)).mp ((b w i.le).trans ((b _ y.le).symm.trans k))
    have g := base_value U (norm_one (α:=ℂ)) i.le
    rw [one_mul] at g
    rw [g,s,base_value V h i.le,f,mul_left_comm]
  filter_upwards [self_mem_codiscreteWithin _,b] with z e l
  have y := mem_sphere_zero_iff_norm.mp e
  intro v
  obtain ⟨r,_,k⟩ := divided_positive s h y v
  apply l
  have f := base_conj U (norm_one (α:=ℂ)) y.le
  rw [map_one] at f
  rw [Complex.inv_eq_conj y,divided,divided,f,base_conj V h y.le,← map_div₀]
  change divided U V a z = conj (divided U V a z)
  rw [k,Complex.conj_ofReal]

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
