module

public import MandelbrotArea.RadialSumQuadraticTransitionError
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
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

/-!
# Approximating the actual child chart with a holomorphic transition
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

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

/-- Error in using the half-plane transition as the full child chart
translated to the contact and rescaled by the parent derivative. -/
@[expose] public def chartError (U V : ↑components) (v : Turn) (R : ℂ → ℂ) (z : ℂ) :=
  extended V z-extended U v.val-(ratio v:ℂ)*velocity U v.val*transition v R z

public lemma chartError_analytic (h : Contact U V v.val (orderOf v.val) R) :
    AnalyticOnNhd ℂ (chartError U V v R) (ball 0 1) :=
  fun z e ↦ ((at_circle V (mem_ball_zero_iff.mp e).le).sub analyticAt_const).sub
    (analyticAt_const.mul (transition_analytic h z e))

public lemma chartError_bound (h : Contact U V v.val (orderOf v.val) R)
    (g : BoundedCollar U δ M) (e : z ∈ ball (0:ℂ) 1)
    (a : ratio v*‖transition v R z‖ ≤ 1) (b : ‖R z-v.val‖ ≤ δ)
    (u : extended U (R z) = extended V z) :
    ‖chartError U V v R z‖ ≤ 5*M*(ratio v*‖transition v R z‖)^2 := by
  have Y := transition_room h e a
  have k := (g.quadratic b).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) Y 2) g.positive.le)
  let d := deriv (extended U) v.val
  have m : chartError U V v R z =
      (extended U (R z)-extended U v.val-d*(R z-v.val)) +
        d*(R z-v.val-(ratio v:ℂ)*v.val*transition v R z) := by
    rw [chartError,← u,velocity]
    unfold d
    ring
  rw [m]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add k (mul_le_mul (g.slope _ (g.base v)) (transition_difference h e a)
    (norm_nonneg _) g.positive.le)).trans_eq ?_
  ring

public theorem chartError_inner (h : Contact U V v.val (orderOf v.val) R)
    (g : BoundedCollar U δ M) (p : r < 1) (d : 8/(1-r)*ratio v ≤ δ) (l : ‖z‖ ≤ r) :
    ‖chartError U V v R z‖ ≤ 5*M*(ratio v*‖transition v R z‖)^2 := by
  have a := (norm_nonneg _).trans l
  have f : 4/(1-r)*ratio v ≤ 1 := by
    have y : 2*(4/(1-r)*ratio v) = 8/(1-r)*ratio v := by ring
    linarith only [g.le,d,y]
  have e : z ∈ reach r := Or.inl (mem_closedBall_zero_iff.mpr l)
  refine chartError_bound h g (mem_ball_zero_iff.mpr (l.trans_lt p)) ?_
    ((reach_control h a p f e).trans d) (reach_chart h a p f g.toCollar d e)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (reach_transition h a p e) (ratio_positive v).le).trans f

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
