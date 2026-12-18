module

public import MandelbrotArea.RadialSumRotationLaurent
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
# Rotated and radially scaled chart factors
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

variable {u v : ℂ}

@[expose] public def Inside (a : ℂ) := a ≠ 0 ∧ ‖a‖ ≤ 1

public lemma one : Inside 1 := ⟨one_ne_zero,norm_one.le⟩

public lemma Inside.pow (h : Inside a) (p : ℕ) : Inside (a^p) := by
  refine ⟨pow_ne_zero _ h.1,?_⟩
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h.2

public lemma Inside.bound (h : Inside a) (t : ‖z‖ ≤ 1) : ‖a*z‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) t).trans h.2

public lemma Inside.mul (h : Inside a) (u : Inside b) : Inside (a*b) :=
  ⟨mul_ne_zero h.1 u.1,h.bound u.2⟩

public lemma Inside.turn (h : Inside a) (t : ‖z‖ = 1) : Inside (z*a) :=
  Inside.mul ⟨nonzero t,t.le⟩ h

public lemma inside (h : ‖a‖ = 1) : Inside a := ⟨nonzero h,h.le⟩

public theorem constant_extension (t : Inside a) (e : AnalyticOnNhd ℂ f (closedBall 0 1))
    (h : ∀ w : ℂ, ‖w‖ ≤ 1 → f (a*w) = b) {z : ℂ} (u : ‖z‖ < 1) : f z = b := by
  refine (e.mono ball_subset_closedBall).eqOn_of_preconnected_of_eventuallyEq
    (g:=fun _ ↦ b) (fun _ _ ↦ analyticAt_const) (convex_ball _ _).isPreconnected
    (mem_ball_self zero_lt_one) ?_ (mem_ball_zero_iff.mpr u)
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖(0:ℂ)‖ < ‖a‖ by rw [norm_zero]; exact norm_pos_iff.mpr t.1))] with w l
  have v : ‖w/a‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ (le_of_lt l) (norm_nonneg _)
  rw [← h (w/a) v,mul_div_cancel₀ _ t.1]

public lemma point_ne (U : ↑components) (h : Inside a) : extended U a ≠ 0 := by
  have b := base_value U (norm_one (α:=ℂ)) h.2
  rw [one_mul] at b
  rw [b]
  refine mul_ne_zero ?_ (base_ne U norm_one h.2)
  split
  · exact h.1
  exact one_ne_zero

public lemma divided_holomorphic (U V : ↑components) (t : Inside a) (h : ‖v‖ = 1) :
    AnalyticOnNhd ℂ (fun z ↦ divided U V v (a*z)) (closedBall 0 1) := by
  intro z l
  exact (divided_analytic U V h _ (mem_closedBall_zero_iff.mpr
    (t.bound (mem_closedBall_zero_iff.mp l)))).comp (analyticAt_const.fun_mul analyticAt_id)

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
