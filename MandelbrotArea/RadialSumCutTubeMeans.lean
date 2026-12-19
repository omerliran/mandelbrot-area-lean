module

public import MandelbrotArea.RadialSumCutTubeAngles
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
# Recovery commutes with the discrete rotations and continuous angular centering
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

public lemma mean_eq (p : ℕ) (a v : ℂ) (f : ℂ → ℂ) :
    Deform.mean p f a v = averageWeight * family angles (pairs p)
      (speeds a Endpoint.unit (fun _ ↦ v)) (positions a Endpoint.unit (fun _ ↦ v)) f := by
  simp only [Deform.mean,average_eq,family,row_eq]

public lemma mean (p : ℕ) (t : Inside a) (d : ‖v‖ = 1) :
    Recovers (fun b ↦ Deform.mean p (resolvent b) a v) 4 (Deform.mean p axis a v) := by
  simp only [mean_eq]
  exact (family_full fun i _ ↦ data t (continuous_circleMap _ _) continuous_const
    Endpoint.unit_norm (fun _ ↦ d) i).scale _

public lemma kernel (p : ℕ) (u : 0 < n) (t : Inside a) :
    Recovers (fun b ↦ Deform.kernel p n (resolvent b) a 1) 4 (Deform.kernel p n axis a 1) := by
  simp only [Deform.kernel,RadialSum.average,mul_one,div_eq_inv_mul]
  exact (Recovers.sum _ (F:=fun i b ↦ Deform.mean p (resolvent b) a (rotor n^i))
    (fun i _ ↦ mean p t (unit u i))).scale _

@[expose] public def left (x : ℝ × ℝ) := Endpoint.unit x.2
@[expose] public def right (x : ℝ × ℝ) := Endpoint.unit x.1
@[expose] public def joint := angles.prod angles

public instance : IsFiniteMeasure joint := by unfold joint; infer_instance

public lemma both (t : Inside a) (i : Pair) :
    Data joint (speeds a left right i) (positions a left right i) 4 :=
  data t ((continuous_circleMap _ _).comp continuous_snd)
    ((continuous_circleMap _ _).comp continuous_fst)
    (fun _ ↦ Endpoint.unit_norm _) (fun _ ↦ Endpoint.unit_norm _) i

public lemma baseline_eq (p : ℕ) (a : ℂ) (f : ℂ → ℂ)
    (i : Integrable (row (pairs p) (speeds a left right) (positions a left right) f) joint) :
    Deform.baseline p f a = averageWeight^2 * family joint (pairs p)
      (speeds a left right) (positions a left right) f := by
  rw [family,joint,integral_prod _ i]
  simp only [Deform.baseline,Deform.mean,average_eq,row_eq,left,right,integral_const_mul]
  ring

public theorem baseline (p : ℕ) (t : Inside a) :
    Recovers (fun b ↦ Deform.baseline p (resolvent b) a) 4 (Deform.baseline p axis a) := by
  have u := fun i (_ : i ∈ pairs p) ↦ both t i
  rw [baseline_eq p a axis (integrable_finsetSum _ fun i _ ↦ on_axis (both t i))]
  refine ((family_full u).scale _).congr ?_
  filter_upwards [ae_row u] with z d
  exact (baseline_eq p a _ (integrable_finsetSum _ d)).symm

end Tube

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
