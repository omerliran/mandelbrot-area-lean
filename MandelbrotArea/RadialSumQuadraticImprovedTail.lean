module

public import MandelbrotArea.RadialSumQuadraticMomentSum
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
# Removing the unknown offspring area from the endpoint estimate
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

public lemma BoundedCollar.controls (g : BoundedCollar U δ M) :
    Envelope U (2*M) := by
  have m := g.positive
  refine ⟨by positivity,fun v ↦ ⟨by linarith only [g.speed v,m],?_⟩⟩
  rw [acceleration]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,unit_norm,one_pow,one_mul]
  linarith only [g.speed v,g.curvature _ (g.base v)]

public lemma improved_gap (g : BoundedCollar U δ M) (d : 32*ratio v ≤ δ) :
    ‖forcedTerm U v-slopeTerm U v‖ ≤
      644*M^2*discount 6 v + 12*M^2*discount 4 v := by
  have e : forcedTerm U v-slopeTerm U v = forcedTerm U v-endpointTerm U v +
      contactMoment (response U v)+momentError U v := by unfold momentError; ring
  have w : rootWeight U v ≤ discount 4 v*M^2 := by
    rw [root_weight]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (g.speed v) _)
      (by unfold discount; positivity)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith only [endpoint_gap g.controls v,moment_estimate U v,w,moment_discrepancy g d]

public theorem improved_tail (g : BoundedCollar U δ M) (t : 0 < q)
    (d : 32 ≤ δ*q^2) (S : Finset Turn) (b : ∀ v ∈ S, q < orderOf v.val) :
    (∑ v ∈ S, ‖forcedTerm U v-slopeTerm U v‖) ≤
      161*M^2/(q:ℝ)^4 + 6*M^2/(q:ℝ)^2 := by
  refine (Finset.sum_le_sum fun v e ↦ improved_gap (v:=v) g ?_).trans ?_
  · have k := order_window t (b v e) (show 16*((2:ℕ):ℝ) ≤ δ*q^2 by
      push_cast; linarith only [d]) le_rfl
    push_cast at k
    linarith only [k]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (denominator_tail (show 0 < 4 by decide) t S b)
      (show 0 ≤ 644*M^2 by positivity))
    (mul_le_mul_of_nonneg_left (denominator_tail (show 0 < 2 by decide) t S b)
      (show 0 ≤ 12*M^2 by positivity))).trans_eq ?_
  norm_num
  ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
