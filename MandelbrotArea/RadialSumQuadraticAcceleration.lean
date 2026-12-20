module

public import MandelbrotArea.RadialSumQuadraticCurvature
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
# A signed law for the change of logarithmic acceleration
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

variable {v : Turn}

/-- First two derivatives in the logarithm of the multiplier. -/
@[expose] public def velocity (U : ↑components) (z : ℂ) := z*deriv (extended U) z
@[expose] public def acceleration (U : ↑components) (z : ℂ) :=
  velocity U z + z^2*deriv (deriv (extended U)) z

public lemma velocity_contact (h : Contact U V v.val (orderOf v.val) R) :
    velocity V 1 = -(ratio v:ℂ)*velocity U v.val := by
  rw [velocity,first_contact h,velocity]
  ring

public theorem acceleration_contact (h : Contact U V v.val (orderOf v.val) R) :
    acceleration V 1 =
      (ratio v:ℂ)^2*acceleration U v.val + remainder v R 1*velocity V 1 := by
  rw [acceleration,acceleration,velocity_contact h,second_contact h,remainder_second h,velocity]
  ring

@[expose] public def pairing (U : ↑components) (z : ℂ) :=
  (acceleration U z * conj (velocity U z)).re

public theorem curvature_identity (h : Contact U V v.val (orderOf v.val) R) :
    pairing V 1+ratio v^3*pairing U v.val =
      (remainder v R 1).re*‖velocity V 1‖^2 := by
  have a : acceleration V 1 * conj (velocity V 1) =
      -(↑(ratio v^3):ℂ)*(acceleration U v.val * conj (velocity U v.val)) +
        remainder v R 1 * (‖velocity V 1‖^2:ℝ) := by
    rw [acceleration_contact h,add_mul, mul_assoc (remainder v R 1),
      Complex.mul_conj,Complex.normSq_eq_norm_sq]
    congr 1
    rw [velocity_contact h,map_mul,map_neg,Complex.conj_ofReal]
    push_cast
    ring
  rw [pairing,pairing,a,Complex.add_re,Complex.re_mul_ofReal,
    neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
  ring

public theorem curvature_inequality (h : Contact U V v.val (orderOf v.val) R) :
    0 ≤ pairing V 1+ratio v^3*pairing U v.val := by
  rw [curvature_identity h]
  exact mul_nonneg (remainder_root h) (sq_nonneg _)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
