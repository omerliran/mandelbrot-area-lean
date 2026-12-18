module

public import MandelbrotArea.RadialSumCutArea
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
# A continuous weight on the positive ray from clipping by a disk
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

@[expose] public def clip (r : ℝ) (z : ℂ) :=
  (↑(min r (Real.sqrt ‖z‖)):ℂ)^2 * z⁻¹

@[expose] public def mark (r : ℝ) (z : ℂ) := axis z * clip r z

@[expose] public def kernelLog (r : ℝ) (z : ℂ) := Jump.logarithm z * clip r z

public lemma clip_probe (r : ℝ) : Jump.Probe (clip r) := by
  refine ⟨by unfold clip; fun_prop,fun z ↦ ‖clip r z‖,fun z h ↦ ⟨?_,le_rfl⟩⟩
  unfold clip
  fun_prop

public lemma clip_symm (r : ℝ) (z : ℂ) : conj (clip r (conj z)) = clip r z := by
  simp only [clip,map_mul,map_pow,map_inv₀,Complex.conj_ofReal,Complex.conj_conj,Complex.norm_conj]

public lemma ordinary (h : 0 < x) (e : x ≤ r^2) (l : 0 ≤ r) :
    mark r x = 1 := by
  have a : Positive (x:ℂ) := ⟨x,h,rfl⟩
  rw [mark,axis,ite_eq_left a,one_mul,clip,Complex.norm_real,Real.norm_of_nonneg h.le,
    min_eq_right ((Real.sqrt_le_left l).mpr e),←Complex.ofReal_pow,Real.sq_sqrt h.le,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne')]

public lemma tail (h : 0 < x) (e : r^2 ≤ x) (l : 0 ≤ r) :
    mark r x = (r:ℂ)^2 * (x:ℂ)⁻¹ := by
  have a : Positive (x:ℂ) := ⟨x,h,rfl⟩
  have b := Real.sqrt_le_sqrt e
  rw [Real.sqrt_sq l] at b
  rw [mark,axis,ite_eq_left a,one_mul,clip,Complex.norm_real,Real.norm_of_nonneg h.le,
    min_eq_left b]

public lemma potential_eq (r : ℝ) (z : ℂ) :
    (π:ℂ) * conj z * clip r (z*conj z) = potential r z := by
  by_cases h : z = 0
  · simp [h,potential]
  have b : Real.sqrt ‖z*conj z‖ = ‖z‖ := by
    rw [norm_mul,Complex.norm_conj,Real.sqrt_mul_self (norm_nonneg _)]
  have c := (map_ne_zero (starRingEnd ℂ)).mpr h
  rw [clip,b,potential]
  field_simp

public lemma tangent_eq (U : ↑components) (t : Inside a) (e : ‖z‖=1) :
    tangent (chart U a) z = a*z*deriv (extended U) (a*z) := by
  have h := (at_circle U (t.bound e.le)).differentiableAt.hasDerivAt
  have b := h.comp z (h:=fun z : ℂ ↦ a*z) ((hasDerivAt_id' z).const_mul a)
  rw [tangent,show deriv (chart U a) z = _ from b.deriv]
  ring

public lemma particle_eq (U : ↑components) (t : Inside a) (e : ‖z‖=1) (r : ℝ) :
    particle (mark r) (a*z) U (extended U (a*z)) = density (chart U a) r z := by
  rw [particle,mark,axis,ite_eq_left (Deform.diagonal U (t.mul (Deform.inside e))),one_mul,
    density,tangent_eq U t e,←potential_eq,chart]
  ring

public lemma density_cont (U : ↑components) (t : Inside a) (r : ℝ) :
    ContinuousOn (density (chart U a) r) (Metric.sphere 0 1) := by
  intro z e
  have b := Metric.sphere_subset_closedBall e
  have d := (analytic U t z b).continuousAt
  have j := (tangent_analytic (analytic U t) z b).continuousAt
  have y : chart U a z ≠ 0 :=
    point_ne U (t.mul (Deform.inside (mem_sphere_zero_iff_norm.mp e)))
  apply ContinuousAt.continuousWithinAt
  unfold density potential
  fun_prop

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
