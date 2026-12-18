module

public import MandelbrotArea.RadialSumInnerRadius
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
# Uniform bounds on deformed pair kernels for inverse monomials
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Inner

open Susceptibility Rotation Deform Forward
open Real (circleAverage)
open Product (particle)
variable {u v : ℂ}

@[expose] public def power (m : ℕ) (z : ℂ) := z⁻¹^(m+1)
@[expose] public def cauchy (b z : ℂ) := (z-b)⁻¹
@[expose] public def block (q p : ℕ) (f : ℂ → ℂ) (v w : ℂ) :=
  slice p v f (Deform.radius q ^ p * w)

public lemma expansion (e : z ≠ 0) (h : ‖z‖⁻¹ ≤ 256) (t : ‖b‖*256 < 1) :
    HasSum (fun m ↦ b^m * power m z) (cauchy b z) := by
  have l := (mul_le_mul_of_nonneg_left h (norm_nonneg b)).trans_lt t
  rw [←div_eq_mul_inv,div_lt_one (norm_pos_iff.mpr e)] at l
  exact (Exterior.geometric l).congr_fun fun _ ↦ mul_comm _ _

public lemma point_series (t : q.Prime) (e : ‖b‖*256 < 1) (p : ℕ)
    (h : ‖v‖ = 1) (l : ‖w‖ = 1) :
    HasSum (fun m ↦ b^m * block q p (power m) v w) (block q p (cauchy b) v w) := by
  have y (U : ↑components) (a : U ∈ Collar.block p) (V : ↑components) (d : V ∈ Collar.block p) :=
    (expansion (annulus t a d h l).1 (annulus t a d h l).2 e).mul_left
      (Deform.velocity (Deform.radius q ^ p) v U V w)
  refine (hasSum_sum (fun U a ↦ hasSum_sum (y U a))).congr_fun fun m ↦ ?_
  simp only [block,slice,particle,Finset.mul_sum,Deform.velocity,factorAt]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

public lemma point_cont (t : q.Prime) (m p : ℕ) (h : ‖v‖ = 1) :
    ContinuousOn (block q p (power m) v) (Metric.sphere 0 1) := by
  refine continuousOn_finsetSum _ fun U a ↦ continuousOn_finsetSum _ fun V d ↦ ?_
  intro w l
  have y := mem_sphere_zero_iff_norm.mp l
  obtain ⟨g,i⟩ := pair_cont ((radius_inside t.pos).pow p) h U V y
  exact (i.mul ((g.inv₀ (annulus t a d h y).1).pow (m+1))).continuousWithinAt

public lemma velocity_bound (t : q.Prime) (p : ℕ) :
    ∃ D : ℝ, ∀ v w : ℂ, ‖v‖ = 1 → ‖w‖ = 1 →
      (∑ U ∈ Collar.block p, ∑ V ∈ Collar.block p,
        ‖Deform.velocity (Deform.radius q ^ p) v U V w‖) ≤ D := by
  let a := Deform.radius q ^ p
  have c := (radius_inside t.pos).pow p
  let g := fun (U : ↑components) (w : ℂ) ↦ (π:ℂ)*(a*w)*deriv (extended U) (a*w)
  have y (U : ↑components) : ContinuousOn (g U) (Metric.sphere 0 1) := by
    intro w e
    have b : ContinuousAt (fun x ↦ a*x) w := continuousAt_const.mul continuousAt_id
    have z := (c.mul (Deform.inside (mem_sphere_zero_iff_norm.mp e))).2
    exact ((continuousAt_const.mul b).mul ((at_circle U z).deriv.continuousAt.comp b)).continuousWithinAt
  have i : ContinuousOn (fun w ↦ ∑ U ∈ Collar.block p, ∑ _V ∈ Collar.block p, ‖g U w‖*2)
      (Metric.sphere 0 1) := continuousOn_finsetSum _ fun U _ ↦
    continuousOn_finsetSum _ fun _ _ ↦ (y U).norm.mul continuousOn_const
  obtain ⟨D,d⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn i
  refine ⟨D,fun v w h l ↦ ?_⟩
  refine le_trans ?_ ((le_abs_self _).trans (d w (mem_sphere_zero_iff_norm.mpr l)))
  refine Finset.sum_le_sum fun U _ ↦ Finset.sum_le_sum fun V _ ↦ ?_
  rw [Deform.velocity,norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left
    (Exterior.chart_bound V ((c.mul (Deform.inside l)).turn h).2) (norm_nonneg _)

public theorem uniform (t : q.Prime) (p : ℕ) :
    ∃ D : ℝ, ∀ (m : ℕ) (v w : ℂ), ‖v‖ = 1 → ‖w‖ = 1 →
      ‖block q p (power m) v w‖ ≤ D * 256^(m+1) := by
  obtain ⟨D,d⟩ := velocity_bound t p
  refine ⟨D,fun m v w h l ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (d v w h l) (by positivity : 0 ≤ (256:ℝ)^(m+1)))
  rw [block,slice,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun U a ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun V y ↦ ?_)
  rw [particle,norm_mul,power,norm_pow,norm_inv]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (annulus t a y h l).2 _) (norm_nonneg _)

end TracePair.Inner

end
end MandelbrotArea.Periods.RadialSum
