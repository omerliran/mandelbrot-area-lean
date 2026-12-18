module

public import MandelbrotArea.RadialSumJumpMirror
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
# Integrability of discontinuous logarithmic probes on the paired charts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Jump

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ}

@[expose] public def Probe (f : ℂ → ℂ) := Measurable f ∧
  ∃ G : ℂ → ℝ, ∀ z, z ≠ 0 → ContinuousAt G z ∧ ‖f z‖ ≤ G z

public lemma Probe.reflect (l : Probe f) : Probe (Jump.reflect f) := by
  obtain ⟨h,G,y⟩ := l
  have b := Complex.continuous_conj.measurable
  refine ⟨b.comp (h.comp b),fun z ↦ G (conj z),fun z e ↦ ?_⟩
  have w := y _ ((map_ne_zero (starRingEnd ℂ)).mpr e)
  exact ⟨w.1.comp Complex.continuous_conj.continuousAt,(Complex.norm_conj _).trans_le w.2⟩

public lemma Probe.mul (l : Probe f) (h : Probe g) : Probe (fun z ↦ f z * g z) := by
  obtain ⟨b,F,u⟩ := l
  obtain ⟨e,G,y⟩ := h
  refine ⟨b.mul e,fun z ↦ F z * G z,fun z d ↦ ⟨(u z d).1.mul (y z d).1,?_⟩⟩
  rw [norm_mul]
  exact mul_le_mul (u z d).2 (y z d).2 (norm_nonneg _) ((norm_nonneg _).trans (u z d).2)

public lemma reciprocal_probe : Probe (fun z ↦ z⁻¹) := by
  refine ⟨measurable_id.inv,fun z ↦ ‖z⁻¹‖,fun _ h ↦ ?_⟩
  exact ⟨(continuousAt_id.inv₀ h).norm,le_rfl⟩

@[expose] public def logarithm (z : ℂ) := Complex.log (-z)

public lemma log_probe : Probe logarithm := by
  refine ⟨Complex.measurable_log.comp measurable_id.neg,fun z ↦ |Real.log ‖z‖| + π,
    fun z h ↦ ⟨?_,?_⟩⟩
  · exact ((Real.continuousAt_log (norm_ne_zero_iff.mpr h)).comp
      continuous_norm.continuousAt).abs.add continuousAt_const
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [logarithm,Complex.log_re,Complex.log_im,norm_neg]
  exact add_le_add le_rfl (Complex.abs_arg_le_pi _)

public lemma factor_ne (t : Inside a) (h : ‖v‖ = 1) (U V : ↑components) (e : ‖z‖ = 1) :
    factorAt a v U V z ≠ 0 := by
  have b := t.mul (Deform.inside e)
  exact mul_ne_zero (Deform.point_ne U b)
    ((map_ne_zero _).mpr (Deform.point_ne V (b.turn h)))

public theorem on_pair (t : Inside a) (h : ‖v‖ = 1) (U V : ↑components) (l : Probe f) :
    CircleIntegrable (Deform.pairAt a v U V f) 0 1 := by
  obtain ⟨b,G,y⟩ := l
  let Z := circleMap (0:ℂ) 1
  let X := factorAt a v U V
  let D := Deform.velocity a v U V
  have w (s : ℝ) : ‖Z s‖ = 1 := by simp [Z]
  have z : Continuous Z := continuous_circleMap _ _
  have u : Continuous (fun s ↦ X (Z s)) :=
    continuous_iff_continuousAt.mpr fun s ↦ (pair_cont t h U V (w s)).1.comp z.continuousAt
  have d : Continuous (fun s ↦ D (Z s)) :=
    continuous_iff_continuousAt.mpr fun s ↦ (pair_cont t h U V (w s)).2.comp z.continuousAt
  have g : Continuous (fun s ↦ G (X (Z s))) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (y _ (factor_ne t h U V (w s))).1.comp (f:=fun s ↦ X (Z s)) (x:=s) u.continuousAt
  apply ((d.norm.mul g).intervalIntegrable _ _).mono_fun'
  · exact (d.measurable.mul (b.comp u.measurable)).aestronglyMeasurable
  refine Eventually.of_forall fun s ↦ ?_
  change ‖D (Z s)*f (X (Z s))‖ ≤ ‖D (Z s)‖ * G (X (Z s))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (y _ (factor_ne t h U V (w s))).2 (norm_nonneg _)

public theorem on_slice (p : ℕ) (t : Inside a) (h : ‖v‖ = 1) (l : Probe f) :
    CircleIntegrable (fun z ↦ slice p v f (a*z)) 0 1 :=
  CircleIntegrable.fun_sum (Collar.block p) (f:=fun U z ↦
    ∑ V ∈ Collar.block p, Deform.pairAt a v U V f z) fun U _ ↦
    CircleIntegrable.fun_sum _ (f:=fun V ↦ Deform.pairAt a v U V f) fun V _ ↦ on_pair t h U V l

end TracePair.Jump

end
end MandelbrotArea.Periods.RadialSum
