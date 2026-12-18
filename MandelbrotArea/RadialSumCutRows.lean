module

public import MandelbrotArea.RadialSumCutTest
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
# The entire interval jump for an arbitrary disk clipping radius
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

public lemma row (p : ℕ) (h : ‖v‖ = 1) (t : Inside a) (r : ℝ)
    (U : ↑components) (e : U ∈ Collar.block p) :
    ∀ᶠ z in codiscreteWithin (Metric.sphere (0:ℂ) 1),
      (∑ V ∈ Collar.block p, particle (mark r) (a*z) U (extended V (v*(a*z)))) =
        if v = 1 then density (chart U a) r z else 0 := by
  have b (V : ↑components) (l : V ∈ Collar.block p) :
      ∀ᶠ z in codiscreteWithin (Metric.sphere (0:ℂ) 1),
        particle (mark r) (a*z) U (extended V (v*(a*z))) =
          if V = U then (if v = 1 then density (chart U a) r z else 0) else 0 := by
    by_cases d : U = V ∧ v = 1
    · obtain ⟨rfl,rfl⟩ := d
      filter_upwards [self_mem_codiscreteWithin _] with z u
      rw [one_mul,particle_eq _ t (mem_sphere_zero_iff_norm.mp u),ite_eq_left rfl,
        ite_eq_left rfl]
    filter_upwards [Deform.distinct ((Collar.mem_block.mp e).trans (Collar.mem_block.mp l).symm)
      h t d] with z u
    rw [particle,mark,axis,ite_eq_right u,zero_mul,mul_zero]
    split_ifs <;> tauto
  filter_upwards [(Finset.eventually_all _).mpr b] with z u
  rw [Finset.sum_congr rfl u,Finset.sum_ite_eq',ite_eq_left e]

@[expose] public def clipped (p : ℕ) (a : ℂ) (r : ℝ) :=
  ∑ U ∈ Collar.block p, sectionArea U a r

public lemma mean_eq (p : ℕ) (t : Inside a) (h : ‖v‖=1) (d : 0 ≤ r) :
    Deform.mean p (mark r) a v = if v = 1 then (clipped p a r:ℂ) else 0 := by
  have l : (fun z ↦ slice p v (mark r) (a*z)) =ᶠ[codiscreteWithin
      (Metric.sphere (0:ℂ) |(1:ℝ)|)]
      (fun z ↦ ∑ U ∈ Collar.block p, if v = 1 then density (chart U a) r z else 0) := by
    rw [abs_one]
    filter_upwards [(Finset.eventually_all _).mpr (row p h t r)] with z u
    exact Finset.sum_congr rfl u
  rw [Deform.mean,Real.circleAverage_congr_codiscreteWithin l one_ne_zero]
  by_cases b : v = 1
  · simp only [b,ite_true]
    rw [Real.circleAverage_fun_sum (fun U _ ↦ (density_cont U t r).circleIntegrable zero_le_one),
      clipped,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun U _ ↦ section_mean U t d
  simp only [b,ite_false,Finset.sum_const_zero,Real.circleAverage_const]

public theorem jump (d : 0 ≤ r) : Jump.IsJump (kernelLog r) (mark r) Jump.jump := by
  refine ⟨Jump.log_probe.mul (clip_probe r),?_,?_⟩
  · intro z _
    rw [Jump.reflect,kernelLog,kernelLog,map_mul,clip_symm,←Jump.reflect,←sub_mul,
      Jump.jump_eq,mark,mul_assoc]
  intro p a v t e h
  rw [mean_eq p t e d,ite_eq_right h]

public theorem baseline_zero (p : ℕ) (t : Inside a) (d : 0 ≤ r) :
    Deform.baseline p (mark r) a = 0 :=
  ((jump d).base p t).2

public theorem kernel (p : ℕ) (u : 0 < n) (t : Inside a) (d : 0 ≤ r) :
    Deform.kernel p n (mark r) a 1 = (clipped p a r:ℂ)/n := by
  rw [Deform.kernel,RadialSum.average]
  simp only [mul_one,mean_eq p t (unit u _) d]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr u),pow_zero,ite_eq_left rfl]
  intro i h b
  exact ite_eq_right (fun e ↦ b ((primitive u).pow_inj (Finset.mem_range.mp h) u
    (e.trans (pow_zero _).symm)))

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
