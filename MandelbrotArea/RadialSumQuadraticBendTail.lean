module

public import MandelbrotArea.RadialSumQuadraticBend
public import MandelbrotArea.RadialSumQuadraticTotal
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

/-!
# Uniform bounds on every finite tail and absolute convergence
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

variable {M : ℝ}

@[expose] public def chargeTail (M B : ℝ) (q : ℕ) :=
  M^2*(B/(q:ℝ)+1/(4*(q:ℝ)^4))

public theorem finite_bend (h : Envelope U M) (p : 0 ≤ B) (b : Linear U B)
    (t : 0 < q) (S : Finset Turn) (a : ∀ v ∈ S, q < orderOf v.val) :
    (∑ v ∈ S, bend U v) ≤ chargeTail M B q := by
  refine (Finset.sum_le_sum fun v _ ↦ bend_linear h b v).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,chargeTail]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _)
  · have x := denominator_tail (by decide : 0 < 1) t S a
    simpa only [Nat.cast_one,one_mul,pow_one,mul_one_div] using
      mul_le_mul_of_nonneg_left x p
  · simpa using denominator_tail (by decide : 0 < 4) t S a

public theorem bend_summable (b : Linear U B) : Summable (bend U) := by
  obtain ⟨M,h⟩ := envelope_exists U
  have a := (discount_sum (by decide : 3 ≤ 3)).summable.mul_left B
  have c := (discount_sum (by decide : 3 ≤ 6)).summable
  exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (bend_linear h b) ((a.add c).mul_left (M^2))

public theorem child_pairing_summable (b : Linear U B) :
    Summable fun v : Turn ↦ pairing (target (U,v)) 1 :=
  Summable.of_norm_bounded (bend_summable b) (pairing_bend U)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
