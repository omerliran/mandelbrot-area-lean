module

public import MandelbrotArea.RadialSumProductPositive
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
# The positive real part of a projected finite measure gives the full Green integral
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
open Real (circleAverage)

@[expose] public def layers (n : ℕ) :=
  (Finset.range n).biUnion Collar.block

public lemma layers_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ↑components → M) :
    ∑ U ∈ layers n, F U = ∑ p ∈ Finset.range n, ∑ U ∈ Collar.block p, F U := by
  apply Finset.sum_biUnion
  intro i _ j _ l
  refine Finset.disjoint_left.mpr ?_
  intro U a b
  exact l ((Collar.mem_block.mp a).symm.trans (Collar.mem_block.mp b))

@[expose] public def particle (F : ℂ → ℂ) (w : ℂ) (U : ↑components) (y : ℂ) :=
  (π:ℂ)*w*deriv (extended U) w * conj y * F (extended U w * conj y)

@[expose] public def mass (n : ℕ) (w : ℂ) (F : ℂ → ℂ) :=
  ∑ U ∈ layers n, ∑ V ∈ layers n,
    (particle F w U (extended V w) - particle F w U (extended V 0))

@[expose] public def axis (z : ℂ) := if Positive z then (1:ℂ) else 0

public lemma select_one (s : Finset ↑components) (U : ↑components) (d : U ∈ s) :
    ∀ᶠ w in codiscreteWithin (Metric.sphere (0:ℂ) 1),
      (∑ V ∈ s, (particle axis w U (extended V w)-particle axis w U (extended V 0))) =
        flux (extended U) w := by
  have h (V : ↑components) (_ : V ∈ s) :
      ∀ᶠ w in codiscreteWithin (Metric.sphere (0:ℂ) 1),
        particle axis w U (extended V w)-particle axis w U (extended V 0) =
          if V = U then flux (extended U) w else 0 := by
    by_cases e : V = U
    · subst V
      filter_upwards [self_mem_codiscreteWithin _,static U (extended U 0)] with w b l
      simp [particle,axis,positive_diagonal (mem_sphere_zero_iff_norm.mp b),l,flux]
    filter_upwards [distinct (Ne.symm e),static U (extended V 0)] with w b l
    simp [particle,axis,b,l,e]
  filter_upwards [(Finset.eventually_all _).mpr h] with w b
  rw [Finset.sum_congr rfl b,Finset.sum_ite_eq' _ _ _,ite_eq_left d]

public theorem select (n : ℕ) :
    (fun w ↦ mass n w axis) =ᶠ[codiscreteWithin (Metric.sphere (0:ℂ) 1)]
      (fun w ↦ ∑ U ∈ layers n, flux (extended U) w) := by
  filter_upwards [(Finset.eventually_all (layers n)).mpr
    (fun U h ↦ select_one _ U h)] with w e
  exact Finset.sum_congr rfl e

public theorem measure (n : ℕ) :
    circleAverage (fun w ↦ mass n w axis) 0 1 =
      ∑ p ∈ Finset.range n, (area p : ℂ) := by
  have c (U : ↑components) (_ : U ∈ layers n) :=
    (Moving.flux_cont U).circleIntegrable zero_le_one
  have h : (fun w ↦ mass n w axis) =ᶠ[codiscreteWithin (Metric.sphere (0:ℂ) |(1:ℝ)|)]
      (fun w ↦ ∑ U ∈ layers n, flux (extended U) w) := by
    rw [abs_one]
    exact select n
  rw [Real.circleAverage_congr_codiscreteWithin h one_ne_zero,
    Real.circleAverage_fun_sum c,layers_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Collar.area_block,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun U _ ↦ Moving.flux_mean U

public theorem unweighted :
    Tendsto (fun n ↦ -2 * circleAverage (fun w ↦ mass n w axis) 0 1) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) := by
  refine Moving.unweighted.tendsto_sum_nat.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum,measure]
  exact congrArg _ (Finset.sum_congr rfl fun p _ ↦ Moving.integral_eq p)

end TracePair.Product

end
end MandelbrotArea.Periods.RadialSum
