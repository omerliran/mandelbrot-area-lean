module

public import MandelbrotArea.RadialSumQuadraticPairSums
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
# The exact cancellation at the level of complex derivatives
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

@[expose] public def forcedTerm (U : ↑components) (v : Turn) :=
  invariant U v * (‖velocity (target (U,v)) 1‖^2:ℝ)

@[expose] public def endpointTerm (U : ↑components) (v : Turn) :=
  deriv (deriv (extended (target (U,v)))) 1 * conj (velocity (target (U,v)) 1)

@[expose] public def slopeTerm (U : ↑components) (v : Turn) :=
  higherSlope (target (U,v)) 1 * conj (velocity (target (U,v)) 1)

public lemma forced_real (U : ↑components) (v : Turn) :
    (forcedTerm U v).re = totalBend U v := by
  obtain ⟨_,h⟩ := contact U v
  rw [totalBend,inheritedBend,← ratio_power v 3,curvature_identity h,
    forcedTerm,invariant_eq h,Complex.re_mul_ofReal]

public lemma slope_norm (U : ↑components) (v : Turn) :
    ‖slopeTerm U v‖ = slopeProduct U v := by
  simp [slopeTerm,slopeProduct,velocity,mul_comm]

public theorem endpoint_identity (U : ↑components) (v : Turn) :
    forcedTerm U v-endpointTerm U v =
      (↑(discount 6 v):ℂ)*(acceleration U v.val*conj (velocity U v.val)) +
      ↑(discount 4 v*‖velocity U v.val‖^2:ℝ) := by
  obtain ⟨_,h⟩ := contact U v
  let V := target (U,v)
  have k : deriv (deriv (extended V)) 1 = acceleration V 1-velocity V 1 := by
    unfold acceleration
    ring
  change forcedTerm U v - deriv (deriv (extended V)) 1 * conj (velocity V 1) = _
  rw [k]
  have y : (↑(‖velocity U v.val‖^2):ℂ) = velocity U v.val * conj (velocity U v.val) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  unfold V forcedTerm
  rw [acceleration_contact h,invariant_eq h,child_speed,velocity_contact h,
    ← ratio_power v 2,← ratio_power v 3]
  rw [mul_pow,Complex.ofReal_mul,y]
  simp only [Complex.ofReal_pow,map_mul,map_neg,Complex.conj_ofReal]
  ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
