module

public import MandelbrotArea.RadialSumProductMeasure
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
# Every polynomial moment stabilizes at a finite period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Product

open Susceptibility
open Lauricella (K)

open scoped Classical

@[expose] public def displacement (p j : ℕ) (w : ℂ) :=
  Moving.power p (j+1) w - Moving.power p (j+1) 0

public theorem displacement_eq (p j : ℕ) (l : ‖w‖ ≤ 1) :
    displacement p j w =
      ∑ U ∈ Collar.block p, (extended U w ^ (j+1) - extended U 0 ^ (j+1)) := by
  rcases p with _|p
  · simp [displacement,Moving.power,Exterior.empty]
  rw [displacement,Moving.power_eq (Nat.succ_pos p) _ l,
    Moving.power_eq (Nat.succ_pos p) _ (by simp : ‖(0:ℂ)‖ ≤ 1),
    ← Finset.sum_sub_distrib,← Finset.sum_attach (Collar.block _)]
  rfl

public lemma no_high (h : Exterior.level j ≤ p) (w : ℂ) : displacement p j w = 0 := by
  have e : 2*(j+1)/p = 0 := Nat.div_eq_of_lt h
  simp [displacement,Moving.power,e]

@[expose] public def increment (j : ℕ) (w : ℂ) :=
  ∑ p ∈ Finset.range (Exterior.level j), displacement p j w

@[expose] public def moment (j : ℕ) (w : ℂ) :=
  (π:ℂ)*w*Exterior.velocity j w * conj (increment j w)

public theorem increment_eq (h : Exterior.level j ≤ n) (l : ‖w‖ ≤ 1) :
    increment j w =
      ∑ U ∈ layers n, (extended U w ^ (j+1) - extended U 0 ^ (j+1)) := by
  rw [layers_sum]
  simp_rw [← displacement_eq _ _ l]
  exact Finset.sum_subset (Finset.range_mono h) fun _ _ t ↦
    no_high (le_of_not_gt (mt Finset.mem_range.mpr t)) _

public theorem velocity_eq (h : Exterior.level j ≤ n) (l : ‖w‖ ≤ 1) :
    Exterior.velocity j w = ∑ U ∈ layers n, extended U w ^ j * deriv (extended U) w := by
  rw [layers_sum]
  exact (Exterior.stabilizes l h).symm

public theorem stabilizes (h : Exterior.level j ≤ n) (l : ‖w‖ ≤ 1) :
    mass n w (·^j) = moment j w := by
  rw [mass,moment,velocity_eq h l,increment_eq h l,map_sum,
    Finset.mul_sum (a:=((π:ℂ)*w)),Finset.sum_mul]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  simp only [particle,pow_succ,map_sub,map_mul,map_pow,mul_pow]
  ring

public theorem moment_formula (j : ℕ) (l : ‖w‖ ≤ 1) :
    moment j w = (π:ℂ)*w *
      (∑ p ∈ Finset.range (Exterior.level j), Exterior.derivative p (j+1) w / (j+1:ℂ)) *
        conj (∑ p ∈ Finset.range (Exterior.level j), displacement p j w) := by
  rw [moment,Exterior.velocity_eq _ l,increment]

end TracePair.Product

end
end MandelbrotArea.Periods.RadialSum
