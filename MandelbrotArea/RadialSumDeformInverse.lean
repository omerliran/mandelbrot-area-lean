module

public import MandelbrotArea.RadialSumDeformCross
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
# The inverse powers at an arbitrary scale and phase
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Deform

open Susceptibility
open Lauricella (K)
open Rotation

open Real (circleAverage)
variable {u v : ℂ}

public lemma derivative (j p : ℕ) (t : Inside z) :
    HasDerivAt (invTrace j p)
      (-(j+1:ℂ)*∑ U ∈ Collar.block p, deriv (extended U) z * inverseMoment j (extended U z)) z := by
  have y (U : ↑components) (_ : U ∈ Collar.block p) :
      HasDerivAt (LogMean.Common.value j U)
        (-(j+1:ℂ) * (deriv (extended U) z * inverseMoment j (extended U z))) z := by
    have d := point_ne U t
    refine (((at_circle U t.2).differentiableAt.hasDerivAt.fun_inv d).fun_pow (j+1)).congr_deriv ?_
    rw [Nat.cast_succ,Nat.add_sub_cancel,inverseMoment,pow_add]
    field_simp
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum y

public lemma regular_local (j p : ℕ) (t : Inside z) :
    regular j p =ᶠ[𝓝 z] fun w ↦ w ^ Rotation.shift j p * invTrace j p w := by
  rcases t.2.eq_or_lt with h|h
  · exact regular_near j p h
  by_cases u : p = 1
  · subst p
    filter_upwards [isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr h),
      continuousAt_id.eventually_ne t.1] with w e i
    have b : w ≠ 0 := i
    rw [Rotation.regular,Rotation.shift,invTrace,main_block,Finset.sum_singleton,LogMean.Common.value,
      main_value Affine.first_period (mem_ball_zero_iff.mp e).le,ite_eq_left rfl,ite_eq_left rfl,
      ← mul_pow]
    congr 1
    rw [show w*(2-w)/4=w*(1-w/2)/2 by ring,inv_div]
    field_simp
  filter_upwards with w
  simp [Rotation.regular,Rotation.shift,u]

public lemma derivative_shift (j p : ℕ) (t : Inside z) :
    z * deriv (regular j p) z - Rotation.shift j p * regular j p z =
      z ^ Rotation.shift j p * (z * deriv (invTrace j p) z) := by
  have i := derivative j p t
  have v := regular_local j p t
  rw [v.deriv_eq,v.self_of_nhds]
  rw [(((hasDerivAt_id' z).fun_pow (Rotation.shift j p)).fun_mul
    i.differentiableAt.hasDerivAt).deriv]
  cases Rotation.shift j p with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

public lemma inverse_slice (j p : ℕ) (h : ‖v‖ = 1) (t : Inside w) :
    slice p v (inverseMoment j) w =
      Rotation.scale j * ((((argument w v)^Rotation.shift j p)⁻¹ *
        (w*deriv (regular j p) w - Rotation.shift j p * regular j p w)) *
          conj (regular j p (v*w))) := by
  have y := pow_ne_zero (Rotation.shift j p) (argument_inside t h).1
  rw [derivative_shift j p t,(regular_local j p (t.turn h)).self_of_nhds,map_mul,
    mul_assoc ((argument w v ^ _)⁻¹),mul_mul_mul_comm (w ^ Rotation.shift j p),map_pow,
    ← mul_pow,show w * conj (v*w) = argument w v from rfl,
    inv_mul_cancel_left₀ y,(derivative j p t).deriv]
  have r (U V : ↑components) := inverse_particle j U (w:=w) (point_ne V (t.turn h))
  simp only [slice,r,← Finset.mul_sum,← Finset.sum_mul]
  rw [invTrace,map_sum,Rotation.scale]
  have d : (j+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  unfold LogMean.Common.value
  field_simp

public lemma inverse_mean (j p : ℕ) (t : Inside a) (h : ‖v‖ = 1) :
    mean p (inverseMoment j) a v =
      Rotation.scale j * form (Rotation.shift j p) (regular j p) a v := by
  rw [mean,form,← smul_eq_mul,← Real.circleAverage_fun_smul]
  apply Real.circleAverage_congr_sphere
  intro z e
  have u : ‖z‖ = 1 := by simpa using e
  dsimp only
  rw [inverse_slice j p h (t.mul (inside u)),argument_circle a v u,smul_eq_mul]

public lemma inverse_base (j p : ℕ) (t : Inside a) : baseline p (inverseMoment j) a = 0 := by
  have y : EqOn (mean p (inverseMoment j) a)
      (fun v ↦ Rotation.scale j • form (Rotation.shift j p) (regular j p) a v)
      (Metric.sphere (0:ℂ) |(1:ℝ)|) := fun v h ↦ inverse_mean j p t (v:=v) (by simpa using h)
  rw [baseline,Real.circleAverage_congr_sphere y,Real.circleAverage_fun_smul,
    full_angle _ (regular_holomorphic _ _) t,smul_zero]

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
