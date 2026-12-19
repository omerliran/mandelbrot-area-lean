module

public import MandelbrotArea.RadialSumCutTubePotential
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
# An integrable Cauchy kernel on the parameter space times the disk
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

@[expose] public def transform (μ : Measure α) (D X : α → ℂ) (b : ℂ) :=
  ∫ w, D w * pole (X w) b ∂μ

@[expose] public def field (D X : α → ℂ) (c : ℂ) (w : α) (z : ℂ) :=
  D w * pole (X w) (z+c)

public structure Data (μ : Measure α) (D X : α → ℂ) (M : ℝ) : Prop where
  velocity : Measurable D
  factor : Measurable X
  bound : ∀ᵐ w ∂μ, ‖X w‖ ≤ M
  mass : Integrable D μ

public lemma reverse (w z c : ℂ) : pole w (z+c) = -((w-c-z)⁻¹) := by
  rw [pole,←inv_neg,show -(w-c-z) = z+c-w by ring]

public lemma base (u : Data μ D X M) (c : ℂ) (r : ℝ) :
    Integrable (uncurry (field D X c)) (μ.prod (volume.restrict (ball 0 r))) := by
  have m : Measurable (uncurry (field D X c)) := (u.velocity.comp measurable_fst).mul
    (((measurable_snd.add_const c).sub (u.factor.comp measurable_fst)).inv)
  have b (w : α) (t : ‖X w‖ ≤ M) : ‖X w - c‖ ≤ M + ‖c‖ :=
    (norm_sub_le _ _).trans (add_le_add_left t _)
  rw [integrable_prod_iff m.aestronglyMeasurable]
  constructor
  · filter_upwards [u.bound] with w d
    simp only [uncurry,field,reverse]
    exact (kernel_bound r (b w d)).1.integrable.neg.const_mul _
  refine (u.mass.norm.mul_const (ceiling (r+(M+‖c‖)))).mono'
    m.aestronglyMeasurable.norm.integral_prod_right' ?_
  filter_upwards [u.bound] with w d
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
  simp only [uncurry,field,reverse,norm_mul,norm_neg,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (kernel_bound r (b w d)).2 (norm_nonneg _)

public lemma weighted (u : Data μ D X M) (c : ℂ) (r : ℝ) :
    Integrable (uncurry (fun w z ↦ z * field D X c w z))
      (μ.prod (volume.restrict (ball 0 r))) := by
  refine (base u c r).bdd_mul (f:=Prod.snd) (c:=r) measurable_snd.aestronglyMeasurable ?_
  exact Measure.quasiMeasurePreserving_snd.ae
    ((ae_restrict_mem measurableSet_ball).mono fun _ d ↦ (mem_ball_zero_iff.mp d).le)

variable [SFinite μ]

public lemma disk_integrable (u : Data μ D X M) (c : ℂ) (r : ℝ) :
    IntegrableOn (fun z ↦ z * transform μ D X (z+c)) (ball 0 r) := by
  have e := (weighted u c r).integral_prod_right
  simp only [uncurry,field,integral_const_mul] at e
  exact e

omit [SFinite μ] in
public lemma disk_integrable' (u : Data μ D X M) (c : ℂ) (r : ℝ) :
    Integrable (fun w ↦ D w * disk (pole (X w)) c r) μ := by
  have e := (weighted u c r).integral_prod_left
  simp only [uncurry,field,mul_left_comm _ (D _),integral_const_mul] at e
  exact e

public theorem exchange (u : Data μ D X M) (c : ℂ) (r : ℝ) :
    disk (transform μ D X) c r = ∫ w, D w * disk (pole (X w)) c r ∂μ := by
  have e := (integral_integral_swap (weighted u c r)).symm
  conv_rhs at e => simp only [field,mul_left_comm _ (D _),integral_const_mul]
  conv_lhs at e => simp only [field,integral_const_mul]
  exact e

end Tube

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
