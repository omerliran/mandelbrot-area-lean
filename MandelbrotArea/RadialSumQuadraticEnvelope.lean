module

public import MandelbrotArea.RadialSumQuadraticTail
public import MandelbrotArea.RadialSumQuadraticError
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
# Uniform bounds over the unit circle of a fixed parent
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

variable {v : Turn} {M : ℝ}

@[expose] public def Envelope (U : ↑components) (M : ℝ) :=
  0 < M ∧ ∀ v : Turn, ‖velocity U v.val‖ ≤ M ∧ ‖acceleration U v.val‖ ≤ M

public lemma envelope_exists (U : ↑components) : ∃ M, Envelope U M := by
  have t : ContinuousOn (fun z ↦ max ‖velocity U z‖ ‖acceleration U z‖) (Metric.sphere 0 1) := by
    intro z e
    have h := at_circle U (mem_sphere_zero_iff_norm.mp e).le
    have y : ContinuousAt (velocity U) z :=
      continuousAt_id.mul h.deriv.continuousAt
    have a : ContinuousAt (acceleration U) z :=
      y.add ((continuousAt_id.pow 2).mul h.deriv.deriv.continuousAt)
    exact ContinuousAt.continuousWithinAt (y.norm.max a.norm)
  obtain ⟨m,h⟩ := (isCompact_sphere (0:ℂ) 1).bddAbove_image t
  refine ⟨max 1 m,one_pos.trans_le (le_max_left _ _),fun v ↦ ?_⟩
  apply max_le_iff.mp
  apply le_max_of_le_right
  exact h ⟨v.val,mem_sphere_zero_iff_norm.mpr (unit_norm v),rfl⟩

public lemma child_speed (v : Turn) (U : ↑components) :
    ‖velocity (target (U,v)) 1‖ = ratio v * ‖velocity U v.val‖ := by
  obtain ⟨_,h⟩ := contact U v
  rw [velocity_contact h,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_of_nonneg (ratio_positive v).le]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
