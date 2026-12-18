module

public import MandelbrotArea.RadialSumProjectReality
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
# All-period energy from one sequence and its minimal recurrence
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

@[expose] public def filterAt (n : ℕ) (P : ℂ[X]) (a : ℂ) :=
  hermite (2*n+1) (Lagrange.basis P.roots.toFinset id a)

@[expose] public def weightAt (P : ℂ[X]) (a : ℂ) := (rootMultiplicity a P + 1) / 2

@[expose] public def recover (n : ℕ) (P : ℂ[X]) (s : ListSpace) :=
  ∑ z ∈ realZeros P, (weightAt P z:ℝ) * (evaluate (filterAt n P z) s).re

public theorem recover_row (n : ℕ) : recover n (minimal n) (allPairs n) = row n := by
  rw [recover,zeros,Finset.sum_biUnion (separate _),row]
  refine Finset.sum_congr rfl fun p h ↦ ?_
  have t := (Nat.mem_divisors.mp h).1
  rw [realRow,Finset.sum_image Complex.ofReal_injective.injOn,amount,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x e ↦ ?_
  obtain ⟨u,rfl⟩ := (Split.select_iff p x).mp e
  rw [weightAt,read_order t,Nat.mul_div_cancel_left _ (by decide : 0<2),filterAt,sites]
  rfl

public theorem unweighted_minimal :
    HasSum (fun n : ℕ ↦ -2*(π:ℂ)*(recover n (minimal n) (allPairs n):ℂ))
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) := by
  simp only [recover_row]
  exact unweighted

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
