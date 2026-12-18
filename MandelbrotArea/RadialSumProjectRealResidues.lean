module

public import MandelbrotArea.RadialSumProjectFraction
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
# Recovering the unweighted radial sum by ordinary real residues alone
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

public theorem selected_residue (h : p ∣ n+1) (u : Node p) :
    residueAt n (Split.realPoint u:ℂ) = (‖column ((n+1)/p) u‖^2:ℝ) := by
  have t : tag u ∈ pairs n := Finset.mem_product.mpr ⟨root h u, root h (Split.flip p u)⟩
  rw [← selected_trace h u,evaluate_eq,tag_eq,residue_site t]
  exact (congrFun (singular (root h u) (root h (Split.flip p u))) 0).symm

@[expose] public def residues (n : ℕ) :=
  let P := (exactPolynomial n).map (Rat.castHom ℂ)
  ∑ z ∈ realZeros P, ((rootMultiplicity z P + 1:ℕ):ℂ) * residueAt n z

public theorem residues_eq (n : ℕ) : residues n = 2*(row n:ℂ) := by
  unfold residues
  rw [exactPolynomial_eq]
  dsimp only
  rw [zeros,Finset.sum_biUnion (separate _),row,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p v ↦ ?_
  have t := (Nat.mem_divisors.mp v).1
  rw [realRow,Finset.sum_image Complex.ofReal_injective.injOn,amount,
    Complex.ofReal_mul,Complex.ofReal_sum,← mul_assoc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x l ↦ ?_
  obtain ⟨u,rfl⟩ := (Split.select_iff p x).mp l
  rw [read_order t,selected_residue t,selected_trace t,Complex.ofReal_re]
  push_cast
  rfl

public theorem unweighted_residues :
    HasSum (fun n : ℕ ↦ -(π:ℂ) * residues n)
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) := by
  refine unweighted.congr_fun fun n ↦ ?_
  rw [residues_eq]
  ring

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
