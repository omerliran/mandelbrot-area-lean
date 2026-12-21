module

public import MandelbrotArea.SurgeryShadowRoot
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# A single selected tail on the parameter circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Shadow

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}

/-- Only the tail associated with the actual period is required. -/
public structure Window (c : ℂ) (V : ↑components) (n : ℕ) (R B : ℝ) : Prop where
  radius : 0 < R
  period_le : period V ≤ n
  inner : dist c (central V).val ≤ R/2
  boundary : ∀ a ∈ sphere c R, ‖tail n (n%period V) a‖ ≤ B^(n/period V)

public lemma Window.disk (H : Window c V n R B) (u : z ∈ closedBall c R) :
    ‖tail n (n%period V) z‖ ≤ B^(n/period V) := by
  have F : AnalyticOnNhd ℂ (tail n (n%period V)) (closure (ball c R)) :=
    fun _ _ ↦ tail_analytic _ _ _
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    F.differentiableOn.diffContOnCl (fun a h ↦ H.boundary a (frontier_ball_subset_sphere h))
    (by rwa [closure_ball c H.radius.ne'])

public theorem Window.price (H : Window c V n R B) (b : 0 ≤ B) :
    dist c (central V).val * jac V ≤ 2*B := by
  refine (mul_le_mul_of_nonneg_right H.inner (jac_pos V).le).trans ?_
  apply Tower.price_disk H.period_le (half_pos H.radius) b
  intro z h
  exact H.disk (mem_closedBall.mpr (by
    linarith only [H.inner,mem_ball.mp h,dist_triangle_right z c (central V).val]))
end Shadow

end
end MandelbrotArea.Periods.Surgery
