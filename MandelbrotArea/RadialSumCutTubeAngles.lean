module

public import MandelbrotArea.RadialSumCutTubeFamily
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
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Single and double angular distributions of component pairs
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

namespace Tube

variable {t h : ℝ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {X D : α → ℂ}

@[expose] public def angles := (volume : Measure ℝ).restrict (Ioc 0 (2*π))

public instance : IsFiniteMeasure angles := by unfold angles; infer_instance

@[expose] public def averageWeight : ℂ := ↑((2*π)⁻¹:ℝ)

public lemma average_eq (f : ℂ → ℂ) :
    circleAverage f 0 1 = averageWeight * ∫ θ, f (Endpoint.unit θ) ∂angles := by
  rw [Real.circleAverage_def,intervalIntegral.integral_of_le (by positivity),Complex.real_smul]
  rfl

public abbrev Pair := ↑components × ↑components
@[expose] public def pairs (p : ℕ) := Collar.block p ×ˢ Collar.block p
@[expose] public def positions (a : ℂ) (W V : α → ℂ) (i : Pair) (x : α) :=
  Deform.factorAt a (V x) i.1 i.2 (W x)
@[expose] public def speeds (a : ℂ) (W V : α → ℂ) (i : Pair) (x : α) :=
  Deform.velocity a (V x) i.1 i.2 (W x)

omit [MeasurableSpace α] in
public lemma row_eq (p : ℕ) (a : ℂ) (W V : α → ℂ) (f : ℂ → ℂ) (x : α) :
    row (pairs p) (speeds a W V) (positions a W V) f x =
      slice p (V x) f (a*W x) := by
  rw [row,pairs,Finset.sum_product];rfl

variable [TopologicalSpace α] [OpensMeasurableSpace α] [IsFiniteMeasure μ]

public lemma data (t : Inside a) {W V : α → ℂ} (w : Continuous W) (v : Continuous V)
    (b : ∀ x, ‖W x‖ = 1) (d : ∀ x, ‖V x‖ = 1) (i : Pair) :
    Data μ (speeds a W V i) (positions a W V i) 4 := by
  have h : Continuous (fun x ↦ a*W x) := continuous_const.mul w
  have l (x) := t.bound (b x).le
  have y (x) : ‖V x*(a*W x)‖ ≤ 1 := by rw [norm_mul,d,one_mul];exact l x
  have g : Continuous (fun x ↦ conj (extended i.2 (V x*(a*W x)))) :=
    Complex.continuous_conj.comp (continuous_iff_continuousAt.mpr fun x ↦
      (at_circle i.2 (y x)).continuousAt.comp (f:=fun x ↦ V x*(a*W x)) (x:=x) (v.mul h).continuousAt)
  have k : Continuous (fun x ↦ extended i.1 (a*W x)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (at_circle i.1 (l x)).continuousAt.comp (f:=fun x ↦ a*W x) (x:=x) h.continuousAt
  have m : Continuous (fun x ↦ deriv (extended i.1) (a*W x)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (at_circle i.1 (l x)).deriv.continuousAt.comp (f:=fun x ↦ a*W x) (x:=x) h.continuousAt
  have c : Continuous (speeds a W V i) := ((continuous_const.mul h).mul m).mul g
  refine ⟨c.measurable,(k.mul g).measurable,
    Eventually.of_forall fun x ↦ pair_bound t (d x) _ _ (b x),?_⟩
  have u : ContinuousOn (deriv (extended i.1)) (closedBall 0 1) :=
    fun _ e ↦ (at_circle _ (mem_closedBall_zero_iff.mp e)).deriv.continuousAt.continuousWithinAt
  obtain ⟨K,o⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn u
  refine Integrable.of_bound c.aestronglyMeasurable (π*1*K*2)
    (Eventually.of_forall fun x ↦ ?_)
  rw [speeds,Deform.velocity,norm_mul,norm_mul,norm_mul,Complex.norm_conj]
  have p := o _ (mem_closedBall_zero_iff.mpr (l x))
  have e : 0 ≤ K := (norm_nonneg _).trans p
  gcongr
  · exact Complex.norm_real _ |>.trans_le (by simp [Real.norm_of_nonneg Real.pi_pos.le])
  · exact l x
  · exact Exterior.chart_bound _ (y x)

end Tube

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
