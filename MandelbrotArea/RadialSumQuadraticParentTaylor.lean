module

public import MandelbrotArea.RadialSumQuadraticBoundedCollar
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
# Quadratic Taylor error in the parent collar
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

public theorem BoundedCollar.linear (h : BoundedCollar U δ M)
    (l : ‖z-v.val‖ ≤ δ) :
    ‖extended U z-extended U v.val‖ ≤ M * ‖z-v.val‖ :=
  Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x e ↦ (h.analytic x e).differentiableAt) h.slope
    (convex_closedBall _ _) (h.base v) (h.inner l)

public lemma BoundedCollar.tangent (h : BoundedCollar U δ M)
    (l : ‖z-v.val‖ ≤ δ) :
    ‖deriv (extended U) z-deriv (extended U) v.val‖ ≤ M * ‖z-v.val‖ :=
  Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x e ↦ (h.analytic x e).deriv.differentiableAt) h.curvature
    (convex_closedBall _ _) (h.base v) (h.inner l)

public theorem BoundedCollar.quadratic (h : BoundedCollar U δ M)
    (l : ‖z-v.val‖ ≤ δ) :
    ‖extended U z-extended U v.val-deriv (extended U) v.val*(z-v.val)‖ ≤ M*‖z-v.val‖^2 := by
  let f := fun x ↦ extended U x-deriv (extended U) v.val*x
  have P (x : ℂ) (e : x ∈ closedBall v.val ‖z-v.val‖) :
      HasDerivAt f (deriv (extended U) x-deriv (extended U) v.val) x := by
    rw [mem_closedBall,dist_eq_norm] at e
    simpa only [mul_one] using! ((h.analytic x (h.inner (e.trans l))).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' x).const_mul (deriv (extended U) v.val)))
  have Q (x : ℂ) (e : x ∈ closedBall v.val ‖z-v.val‖) :
      ‖deriv f x‖ ≤ M*‖z-v.val‖ := by
    rw [(P x e).deriv]
    rw [mem_closedBall,dist_eq_norm] at e
    exact (h.tangent (e.trans l)).trans (mul_le_mul_of_nonneg_left e h.positive.le)
  have b := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x e ↦ (P x e).differentiableAt) Q (convex_closedBall _ _)
    (mem_closedBall_self (norm_nonneg _)) (show z ∈ closedBall v.val ‖z-v.val‖ by
      rw [mem_closedBall,dist_eq_norm])
  rw [show extended U z-extended U v.val-deriv (extended U) v.val*(z-v.val) = f z-f v.val
    by unfold f; ring,sq,← mul_assoc]
  exact b

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
