module

public import MandelbrotArea.FaberPotential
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Circle averages of analytic and conjugate analytic parts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

public lemma circle (r₀ : 0 ≤ R) (a : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ 1 f z) :
    (∫ z in ball (0:ℂ) R, bar f z) =
    (2*π) • Real.circleAverage (fun z ↦ z*f z) 0 R := by
  rw [green r₀ a,Real.circleAverage_eq_integral_add (-π),smul_smul,
    mul_inv_cancel₀ (show 2*π ≠ 0 by positivity),one_smul,
    intervalIntegral.integral_comp_add_right (fun θ ↦ circleMap 0 R θ*f (circleMap 0 R θ)),
    zero_add,show 2*π + -π = π by ring]
  simp only [circleMap_zero,radial,point,turn]

public lemma mean (p : 0 ≤ R) (a : AnalyticOnNhd ℂ f (closedBall 0 R)) :
    Real.circleAverage f 0 R = f 0 := by
  apply circleAverage_of_differentiable_on_off_countable countable_empty
  · rw [abs_of_nonneg p];exact a.continuousOn
  intro z h
  rw [abs_of_nonneg p] at h
  exact (a _ (ball_subset_closedBall h.1)).differentiableAt

public lemma mean_pair (p : 0 ≤ R) (a : AnalyticOnNhd ℂ f (closedBall 0 R))
    (b : AnalyticOnNhd ℂ g (closedBall 0 R)) (c : ℂ) :
    Real.circleAverage (fun z ↦ f z+conj (g z)+c) 0 R = f 0+conj (g 0)+c := by
  have X := (a.continuousOn.mono sphere_subset_closedBall).circleIntegrable p
  have Y := (b.continuousOn.mono sphere_subset_closedBall).circleIntegrable p
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have H := (L.continuous.comp_continuousOn
    (b.continuousOn.mono sphere_subset_closedBall)).circleIntegrable p
  change Real.circleAverage (f + L ∘ g + fun _ ↦ c) 0 R = _
  rw [Real.circleAverage_add (X.add H)
    (continuousOn_const.circleIntegrable p),Real.circleAverage_add X H,
    L.circleAverage_comp_comm Y,mean p a,mean p b,Real.circleAverage_const]
  rfl
end
end MandelbrotArea.Faber
