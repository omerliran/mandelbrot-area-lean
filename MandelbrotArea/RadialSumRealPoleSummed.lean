module

public import MandelbrotArea.RadialSumRealPoleTop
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
# Summing the leading terms over every return to a real pole
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.RealPole

open Susceptibility
open Lauricella (K)

@[expose] public def energy (u : Node p) : ℂ := (‖column 1 u‖^2:ℝ)

public lemma energy_ne (u : Node p) : energy u ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (nonzero u)))

public lemma normalized (u : Node p) (k : ℕ) :
    entry u k 0 / (8*energy u)^k =
      4*energy u * (Project.allPairs k (2*k)*(1/2:ℂ)^k) := by
  rw [scale_free]
  change (4*energy u)^(k+1) * _ / _ = _
  rw [pow_succ,show 8*energy u=(4*energy u)*2 by ring,mul_pow _ 2,div_pow,one_pow]
  have d := energy_ne u
  field_simp

public theorem summed (u : Node p) :
    HasSum (fun k ↦ entry u k 0 / (8*energy u)^k)
      (4*energy u * (1-(Real.log 2:ℂ))) :=
  (Offset.endpoint.mul_left _).congr_fun (normalized u)

public theorem weighted (u : Node p) :
    HasSum (fun k : ℕ ↦ (k+1:ℂ) * entry u k 0 / (8*energy u)^k) (2*energy u) := by
  rw [show 2*energy u = 4*energy u * (1/2) by ring]
  refine (Offset.weighted_endpoint.mul_left _).congr_fun fun k ↦ ?_
  rw [mul_div_assoc,normalized]
  ring

end TracePair.RealPole

end
end MandelbrotArea.Periods.RadialSum
