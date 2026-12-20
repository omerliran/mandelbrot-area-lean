module

public import MandelbrotArea.RadialSumQuadraticResponse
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
# Unconditional holomorphy of the sum over all children in the open disk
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

public lemma response_bound (U : ↑components) (v : Turn)
    (l : ‖z‖ ≤ r) (p : r < 1) :
    ‖response U v z‖ ≤ (1+r)/(1-r)*rootWeight U v := by
  have b : 0 ≤ rootWeight U v := sq_nonneg _
  rw [response,norm_mul,Complex.norm_real,Real.norm_of_nonneg b]
  exact mul_le_mul_of_nonneg_right (profile_cap (branch_contact U v) l p) b

public lemma response_nonneg (U : ↑components) (v : Turn)
    (e : z ∈ ball (0:ℂ) 1) : 0 ≤ (response U v z).re := by
  rw [response,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg (profile_pos (branch_contact U v) e).le (sq_nonneg _)

public theorem response_summable (U : ↑components) (e : z ∈ ball (0:ℂ) 1) :
    Summable fun v ↦ response U v z :=
  Summable.of_norm_bounded ((weight_summable U).mul_left ((1+‖z‖)/(1-‖z‖)))
    (fun v ↦ response_bound U v le_rfl (mem_ball_zero_iff.mp e))

/-- The sum is used inside the open disk. No boundary summability
is implicit in this definition. -/
@[expose] public def pooled (U : ↑components) (z : ℂ) :=
  ∑' v, response U v z

public theorem pooled_regular (U : ↑components) : AnalyticOnNhd ℂ (pooled U) (ball 0 1) := by
  intro z e
  obtain ⟨r,l,p⟩ := exists_between (mem_ball_zero_iff.mp e)
  have d : DifferentiableOn ℂ (pooled U) (ball 0 r) :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((weight_summable U).mul_left ((1+r)/(1-r)))
      (fun v ↦ (response_analytic U v).2.differentiableOn.mono (ball_subset_ball p.le))
      isOpen_ball (fun v _ h ↦ response_bound U v (mem_ball_zero_iff.mp h).le p)
  exact d.analyticOnNhd isOpen_ball z (mem_ball_zero_iff.mpr l)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
