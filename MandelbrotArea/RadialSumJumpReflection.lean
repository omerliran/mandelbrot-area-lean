module

public import MandelbrotArea.RadialSumJumpAxis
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
# Reflection of complex chart values, velocities and circle averages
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

open Product

@[expose] public def reflect (f : ℂ → ℂ) (z : ℂ) := conj (f (conj z))

public lemma pull_derivative (h : HasDerivAt f b (conj z)) :
    HasDerivAt (reflect f) (conj b) z := by
  have l : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [map_zero] using (Complex.continuous_conj.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with w e
    exact (map_ne_zero _).mpr (show w ≠ 0 from e)
  rw [hasDerivAt_iff_tendsto_slope_zero] at *
  have y := (Complex.continuous_conj.tendsto b).comp (h.comp l)
  simpa only [comp_def,reflect,smul_eq_mul,map_mul,map_add,map_sub,map_inv₀,
    Complex.conj_conj] using y

public theorem reflected_deriv (U : ↑components) (u : ‖z‖ ≤ 1) :
    deriv (extended (mirror U)) (conj z) = conj (deriv (extended U) z) := by
  have b (w : ℂ) (e : ‖w‖ < 1) :
      deriv (extended (mirror U)) (conj w) = conj (deriv (extended U) w) := by
    have v : ‖conj w‖ < 1 := by simpa using e
    have a : extended (mirror U) =ᶠ[𝓝 (conj w)] reflect (extended U) := by
      filter_upwards [isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr v)] with b h
      simpa only [reflect,Complex.conj_conj] using reflection U
        (show ‖conj b‖ ≤ 1 by simpa using (mem_ball_zero_iff.mp h).le)
    rw [a.deriv_eq,(pull_derivative (z:=conj w)
      (at_circle U (by simp [e.le])).differentiableAt.hasDerivAt).deriv,Complex.conj_conj]
  have e : z ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr u
  have y := (at_circle (mirror U) (show ‖conj z‖ ≤ 1 by simpa using u)).deriv.continuousAt.comp
    (Complex.continuous_conj.continuousAt (x:=z))
  have h := Complex.continuous_conj.continuousAt.comp (at_circle U u).deriv.continuousAt
  by_contra w
  obtain ⟨v,l,d⟩ := ((mem_closure_iff_frequently.mp e).and_eventually
    ((y.sub h).eventually_ne (sub_ne_zero.mpr w))).exists
  exact d (sub_eq_zero.mpr (b _ (mem_ball_zero_iff.mp l)))

public lemma mirror_mirror (U : ↑components) : mirror (mirror U) = U := by
  have d := reflection (mirror U) (show ‖conj (0:ℂ)‖ ≤ 1 by simp)
  rw [Complex.conj_conj,reflection U (by simp),Complex.conj_conj] at d
  exact (Spectrum.univocal (by simp) (by simp) d).1

public lemma conjugate_average (f : ℂ → ℂ) :
    conj (circleAverage f 0 1) = circleAverage (reflect f) 0 1 := by
  have h : circleAverage (reflect f) 0 1 = circleAverage (fun z ↦ conj (f z)) 0 1 := by
    rw [← Real.circleAverage_zero_one_congr_inv (f:=fun z ↦ conj (f z))]
    refine Real.circleAverage_congr_sphere fun z t ↦ ?_
    rw [reflect,Complex.inv_eq_conj (by simpa using t : ‖z‖ = 1)]
  rw [h,Real.circleAverage,Real.circleAverage,intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity),integral_conj]
  simp only [Complex.real_smul,map_mul,Complex.conj_ofReal]

public lemma reflection_sum {f g : ↑components → ℂ}
    (h : ∀ U, conj (f U) = g (mirror U)) (p : ℕ) :
    conj (∑ U ∈ Collar.block p, f U) = ∑ V ∈ Collar.block p, g V := by
  rw [map_sum]
  exact Finset.sum_bijective mirror (show Involutive mirror from mirror_mirror).bijective
    (fun _ ↦ by rw [Collar.mem_block,Collar.mem_block,same_period]) fun U _ ↦ h U

public lemma reflected_slice (p : ℕ) (h : ‖v‖ = 1) (t : Inside w) (f : ℂ → ℂ) :
    conj (slice p v f w) = slice p (conj v) (reflect f) (conj w) := by
  rw [slice,slice]
  apply reflection_sum
  intro U
  apply reflection_sum
  intro V
  rw [←map_mul,reflection V (t.turn h).2,particle,particle,reflected_deriv U t.2,
    reflection U t.2,reflect]
  simp only [Complex.conj_conj,map_mul,Complex.conj_ofReal]

public theorem reflected_mean (p : ℕ) (t : Inside a) (e : ‖v‖ = 1) (f : ℂ → ℂ) :
    conj (Deform.mean p f a v) = Deform.mean p (reflect f) (conj a) (conj v) := by
  rw [Deform.mean,Deform.mean,conjugate_average]
  refine Real.circleAverage_congr_sphere fun z h ↦ ?_
  rw [reflect,reflected_slice p e (t.mul
    (Deform.inside (by simpa using h : ‖conj z‖ = 1))),map_mul,Complex.conj_conj]

end TracePair.Jump

end
end MandelbrotArea.Periods.RadialSum
