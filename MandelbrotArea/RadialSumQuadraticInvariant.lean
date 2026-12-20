module

public import MandelbrotArea.RadialSumQuadraticTransfer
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
# Intrinsic contact curvature and the signed child identity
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

/-- Normalized second logarithmic derivative and the intrinsic contact term. -/
@[expose] public def normalized (U : ↑components) (z : ℂ) :=
  acceleration U z / velocity U z

@[expose] public def invariant (U : ↑components) (v : Turn) :=
  normalized (target (U,v)) 1 + (ratio v:ℂ)*normalized U v.val

public theorem invariant_eq (h : Contact U V v.val (orderOf v.val) R) :
    invariant U v = remainder v R 1 := by
  obtain ⟨_,e⟩ := contact U v
  have t := child_unique e h
  have y : velocity U v.val ≠ 0 := mul_ne_zero (parent_nonzero h)
    (regular_angle U h.unit (h.primitive.ne_one h.many))
  have p : (ratio v:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ratio_positive v).ne'
  rw [invariant,t,normalized,normalized,acceleration_contact h,velocity_contact h]
  field_simp
  ring

public theorem invariant_nonnegative (U : ↑components) (v : Turn) :
    0 ≤ (invariant U v).re := by
  obtain ⟨_,h⟩ := contact U v
  rw [invariant_eq h]
  exact remainder_root h

/-- The signed identity is independent of either extension estimate. -/
public theorem child_pairing (U : ↑components) (v : Turn) :
    pairing (target (U,v)) 1 =
      discount 4 v * (invariant U v).re * ‖velocity U v.val‖^2 -
      discount 6 v * pairing U v.val := by
  obtain ⟨_,h⟩ := contact U v
  rw [invariant_eq h,eq_sub_iff_add_eq,show discount 6 v = ratio v^3 by
    unfold ratio discount; ring,curvature_identity h,velocity_contact h,norm_mul,
    norm_neg,Complex.norm_real,Real.norm_of_nonneg (ratio_positive v).le]
  unfold ratio discount
  ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
