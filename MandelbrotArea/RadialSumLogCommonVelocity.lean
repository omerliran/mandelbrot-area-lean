module

public import MandelbrotArea.RadialSumLogCommonRates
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
# Weighted angular derivatives at the boundary of the original multiplier disk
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

@[expose] public def velocity (j p : ℕ) (w : ℂ) :=
  if 1 < p then ∑ U ∈ Collar.block p, (-(j+1:ℂ) * p * w * deriv (extended U) w *
    (extended U w)⁻¹^(j+2)) else 0

public theorem value_rate (j : ℕ) (t : 1 < period U) (p : ℕ) (h : ‖w‖ ≤ 1) :
    HasDerivAt (fun z ↦ value j U (z^p*w))
      (-(j+1:ℂ) * p * w * deriv (extended U) w * (extended U w)⁻¹^(j+2)) 1 := by
  have a := (at_circle U h).differentiableAt.hasDerivAt
  have b := boundary_ne t h
  have y : HasDerivAt (value j U)
      (-(j+1:ℂ) * deriv (extended U) w * (extended U w)⁻¹^(j+2)) w := by
    unfold value
    refine ((a.fun_inv b).fun_pow (j+1)).congr_deriv ?_
    rw [Nat.cast_succ,Nat.add_sub_cancel,pow_add]
    field_simp
  have d : HasDerivAt (value j U)
      (-(j+1:ℂ) * deriv (extended U) w * (extended U w)⁻¹^(j+2)) ((1:ℂ)^p * w) := by
    simpa only [one_pow,one_mul] using y
  refine (d.comp 1 ((hasDerivAt_pow p 1).mul_const w)).congr_deriv ?_
  simp only [one_pow,mul_one]
  ring

public theorem velocity_formula (j p : ℕ) (h : ‖w‖ ≤ 1) :
    HasDerivAt (fun z ↦ change j p (z^p*w)) (velocity j p w) 1 := by
  by_cases e : 1 < p
  · simp only [change,velocity,ite_eq_left e]
    exact HasDerivAt.fun_sum fun U t ↦
      (value_rate j (show 1 < period U by rw [Collar.mem_block.mp t]; exact e)
        p h).sub_const (value j U 0)
  simp only [change,velocity,ite_eq_right e]
  exact hasDerivAt_const _ _

@[expose] public def rate (j p q : ℕ) :=
  (∑ i ∈ Finset.range q, velocity j p (rotor q ^ i)) / (q:ℂ)

public theorem rate_formula (j p : ℕ) (h : 0 < q) :
    HasDerivAt (fun z ↦ average j p q (z^p)) (rate j p q) 1 :=
  (HasDerivAt.fun_sum (u:=Finset.range q)
    (fun i _ ↦ velocity_formula j p (unit h i).le)).div_const q

public theorem rates (j : ℕ) (h : 0 < q) :
    HasSum (fun p ↦ rate j p q) (speed j q) := by
  have b (p : ℕ) := rate_formula j p h
  exact (by_derivatives j h (endpoint_diff (formula_jet j h))
    (fun p ↦ (b p).differentiableAt)).congr_fun fun p ↦ (b p).deriv.symm

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
