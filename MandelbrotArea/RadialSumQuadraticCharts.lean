module

public import MandelbrotArea.RadialSumQuadraticBounds
public import MandelbrotArea.RadialSumEnergy
public import MandelbrotArea.RadialSumTransfer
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
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The main chart and the true contribution of all Taylor orders above two
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

open Lauricella

/-- The constant and linear coefficients of the derivative of
the inverse multiplier, equivalently orders one and two of the chart. -/
@[expose] public def chart (U : ↑components) : Pair := (modes U 0,modes U 1)

public lemma chart_deriv (U : ↑components) :
    chart U = (deriv (extended U) 0,deriv (deriv (extended U)) 0) := by
  simp [chart,modes,taylor,iteratedDeriv_one]

public lemma main_origin :
    extended first =ᶠ[𝓝 0] Interior.parameter := by
  have b := Collar.spec first
  filter_upwards [ball_mem_nhds (0:ℂ) (show 0 < 1+Collar.width first from by
    linarith only [b.pos])] with w i
  obtain ⟨y,d⟩ := b.equation w (ball_subset_closedBall i)
  simp only [first_period,Nat.sub_self,cycleSystem,orbit,Prod.mk.injEq,quad,mul_one] at d
  unfold Interior.parameter
  rw [← d.2] at *
  linear_combination d.1

public theorem main_chart : chart first = (1/2,-1/2) := by
  have v : deriv Interior.parameter = fun z ↦ 1/2-z/2 := by
    funext z
    apply HasDerivAt.deriv
    refine (((hasDerivAt_id' z).div_const 2).fun_sub
      ((hasDerivAt_pow 2 z).div_const 4)).congr_deriv ?_
    push_cast
    ring
  have y : HasDerivAt (fun z : ℂ ↦ 1/2-z/2) (-1/2) 0 := by
    refine (((hasDerivAt_id' (0:ℂ)).div_const 2).const_sub (1/2)).congr_deriv ?_
    ring
  rw [chart_deriv,main_origin.deriv_eq,main_origin.deriv.deriv_eq,v,y.deriv]
  simp

@[expose] public def finitePart := π*(alpha-2*beta+gamma)/4

public theorem main_value : π*value (chart first) = finitePart := by
  rw [main_chart]
  norm_num [value,mixed,finitePart,norm_div]
  ring

@[expose] public def tail (U : ↑components) :=
  volume.real U.val-π*energy (chart U)

public theorem higher_terms (U : ↑components) :
    HasSum (fun i : ℕ ↦ π*‖modes U (i+2)‖^2/(i+3:ℝ)) (tail U) := by
  have e := (hasSum_nat_add_iff' 3).mpr (Collar.area_sum U)
  have a : ∑ i ∈ Finset.range 3, centerTerm (central U) i = π*energy (chart U) := by
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,
      show centerTerm (central U) 0 = 0 by simp [centerTerm],modes_term U 0,modes_term U 1]
    norm_num [energy,chart]
    ring
  rw [a] at e
  refine e.congr_fun fun i ↦ ?_
  rw [show i+3 = i+2+1 by omega,modes_term]
  push_cast
  ring

public lemma tail_nonneg (U : ↑components) : 0 ≤ tail U :=
  (higher_terms U).nonneg fun _ ↦ by positivity

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
