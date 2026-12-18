module

public import MandelbrotArea.RadialSumCuspFinitePart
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
# Local integrability of the planar Cauchy kernel with a uniform translated bound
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

public lemma integrable_center (r : ℝ) :
    IntegrableOn (fun c : ℂ ↦ ‖c‖⁻¹) (ball 0 r) := by
  rw [integrableOn_fun_norm_addHaar volume (f:=fun x ↦ x⁻¹)]
  refine (integrableOn_const (μ:=volume) (C:=(1:ℝ)) (s:=Ioo 0 r)
    (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)).congr_fun ?_ measurableSet_Ioo
  intro x h
  simp [Complex.finrank_real_complex,smul_eq_mul,h.1.ne']

@[expose] public def ceiling (r : ℝ) := ∫ z : ℂ in ball 0 r, ‖z‖⁻¹

public lemma integrable_ball (r : ℝ) (z : ℂ) :
    IntegrableOn (fun c : ℂ ↦ ‖z-c‖⁻¹) (ball z r) ∧
      (∫ c : ℂ in ball z r, ‖z-c‖⁻¹) = ceiling r := by
  let f := fun c : ℂ ↦ c-z
  have p : MeasurePreserving f := measurePreserving_sub_right volume z
  have e : MeasurableEmbedding f := (Homeomorph.subRight z).measurableEmbedding
  have i : f ⁻¹' ball 0 r = ball z r := by
    ext w
    rw [mem_preimage,mem_ball_zero_iff,Metric.mem_ball,dist_eq_norm]
  have a := (p.integrableOn_comp_preimage e).mpr (integrable_center r)
  have b := (p.restrict_preimage (s:=ball 0 r) measurableSet_ball).integral_comp e
    (fun c ↦ ‖c‖⁻¹)
  rw [i] at a b
  have s : (fun c : ℂ ↦ ‖z-c‖⁻¹) = fun c ↦ ‖f c‖⁻¹ :=
    funext fun c ↦ congrArg Inv.inv (norm_sub_rev z c)
  rw [s]
  exact ⟨a,b⟩

public lemma kernel_bound (r : ℝ) (h : ‖z‖ ≤ M) :
    IntegrableOn (fun c : ℂ ↦ (z-c)⁻¹) (ball 0 r) ∧
      (∫ c : ℂ in ball 0 r, ‖(z-c)⁻¹‖) ≤ ceiling (r+M) := by
  have s : ball (0:ℂ) r ⊆ ball z (r+M) := fun c i ↦ by
    rw [Metric.mem_ball,dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt (add_lt_add_of_lt_of_le (mem_ball_zero_iff.mp i) h)
  have y := integrable_ball (r+M) z
  constructor
  · exact (y.1.mono_set s).mono' (by fun_prop) (Eventually.of_forall fun c ↦ by simp)
  simp only [norm_inv]
  rw [← y.2]
  exact setIntegral_mono_set y.1 (Eventually.of_forall (fun _ ↦ by positivity))
    (Eventually.of_forall s)

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
