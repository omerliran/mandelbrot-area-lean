module

public import MandelbrotArea.RadialSumCutArcDensity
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
# Universal boundary jets for the first two multiplier charts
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

namespace ArcArea

open Real (sin cos arccos arctan)
variable {t l θ : ℝ}

public lemma continue_chart (v : ‖z‖ ≤ 1) (a : AnalyticOnNhd ℂ g univ)
    (e : extended U =ᶠ[𝓝 0] g) : extended U =ᶠ[𝓝 z] g := by
  let R := 1 + Collar.width U
  have b : 1 < R := lt_add_of_pos_right _ (Collar.spec U).pos
  have t : AnalyticOnNhd ℂ (extended U) (ball (0:ℂ) R) :=
    (Collar.spec U).analytic.mono ball_subset_closedBall
  have d := t.eqOn_of_preconnected_of_eventuallyEq (a.mono (subset_univ _))
    (convex_ball (0:ℂ) R).isPreconnected (mem_ball_self (zero_lt_one.trans b)) e
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (v.trans_lt b))] with _ h
  exact d h

public lemma first_jet (t : Inside (x:ℂ)) (b : period U = 1) (w : ℂ) (v : ‖w‖ = 1) :
    Jet (chart U x) 1 (x/2) (x^2/4) w := by
  let f : ℂ → ℂ := fun z ↦ z*(2-z)/4
  have e : extended U =ᶠ[𝓝 ((x:ℂ)*w)] f := by
    refine continue_chart (t.bound v.le) (by unfold f;fun_prop) ?_
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z h
    exact main_value b (mem_ball_zero_iff.mp h).le
  have d (z : ℂ) : HasDerivAt f ((1-z)/2) z := by
    refine (((hasDerivAt_id' z).mul ((hasDerivAt_id' z).const_sub 2)).div_const 4).congr_deriv ?_
    ring
  refine ⟨w,v,?_,?_⟩
  · rw [chart,e.eq_of_nhds]
    unfold f
    push_cast
    ring
  rw [Cut.tangent_eq U t v,e.deriv_eq,(d _).deriv]
  push_cast
  ring

public lemma second_jet (t : Inside (x:ℂ)) (b : period U = 2) (w : ℂ) (v : ‖w‖ = 1) :
    Jet (chart U x) 0 1 (x/4) w := by
  have e := continue_chart (z:=(x:ℂ)*w) (t.bound v.le) (by fun_prop) (Tip.two_at b)
  have d (z : ℂ) : HasDerivAt (fun z : ℂ ↦ -1+z/4) (1/4) z := by
    refine (((hasDerivAt_id' z).div_const 4).const_add (-1)).congr_deriv ?_
    ring
  refine ⟨-1,by simp,?_,?_⟩
  · rw [chart,e.eq_of_nhds]
    push_cast
    ring
  rw [Cut.tangent_eq U t v,e.deriv_eq,(d _).deriv]
  push_cast
  ring

public lemma real_cast (t : Inside a) : Inside (‖a‖:ℂ) := by
  refine ⟨Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr t.1),?_⟩
  rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact t.2

public lemma real_eq (t : Inside a) (U : ↑components) (r : ℝ) :
    sectionArea U a r = sectionArea U ‖a‖ r := by
  rw [sectionArea,sectionArea,domain_eq U t,domain_eq U (real_cast t),
    Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

public theorem first (t : Inside a) (h : 0 ≤ r) :
    clipped 1 a r = formula 1 (‖a‖/2) (‖a‖^2/4) r := by
  have d := norm_pos_iff.mpr t.1
  have b : ‖a‖^2/4 < ‖a‖/2 := by nlinarith [t.2]
  have y := LogMean.low_counts.1
  rw [Arithmetic.count_eq,Fintype.card_coe] at y
  rw [clipped,Finset.sum_congr (s₂:=Collar.block 1)
    (g:=fun _ ↦ formula 1 (‖a‖/2) (‖a‖^2/4) r) rfl (fun U u ↦ (real_eq t U r).trans
      (section_eq (real_cast t) h (by positivity) b
        (first_jet (real_cast t) (Collar.mem_block.mp u)))),Finset.sum_const,y,one_smul]

public theorem second (t : Inside a) (h : 0 ≤ r) :
    clipped 2 a r = formula 0 1 (‖a‖/4) r := by
  have d := norm_pos_iff.mpr t.1
  have b : ‖a‖/4 < 1 := by linarith [t.2]
  have y := LogMean.low_counts.2
  rw [Arithmetic.count_eq,Fintype.card_coe] at y
  rw [clipped,Finset.sum_congr (s₂:=Collar.block 2)
    (g:=fun _ ↦ formula 0 1 (‖a‖/4) r) rfl (fun U u ↦ (real_eq t U r).trans
      (section_eq (real_cast t) h (by positivity) b
        (second_jet (real_cast t) (Collar.mem_block.mp u)))),Finset.sum_const,y,one_smul]

end ArcArea

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
