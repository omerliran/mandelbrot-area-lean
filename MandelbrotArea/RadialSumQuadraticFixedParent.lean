module

public import MandelbrotArea.RadialSumQuadraticClosedGap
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
# Summability over all angles of one parent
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

variable {A : Set ℂ} {L C D : ℝ}

public lemma sums_of_linear (p : 0 ≤ B) (b : Linear U B) :
    Summable (forcedTerm U) ∧ Summable (endpointTerm U) ∧ Summable (slopeProduct U) ∧
      Summable fun v : Turn ↦ pairing (target (U,v)) 1 := by
  have a := slope_summable p b
  have s := (forced_iff U).mpr a
  exact ⟨s,(s.sub (endpoint_difference U)).congr (fun _ ↦ sub_sub_cancel _ _),
    a,child_pairing_summable b⟩

/-- For the cardioid, no assumption on the domain of the parent chart is needed. -/
public theorem primary_sums (b : 0 < L) (u : InverseEstimate first slit L) :
    Summable (forcedTerm first) ∧ Summable (endpointTerm first) ∧
      Summable (slopeProduct first) ∧ Summable fun v : Turn ↦ pairing (target (first,v)) 1 := by
  have p : 0 ≤ coefficientBound first L := by
    have y := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    unfold coefficientBound
    positivity
  apply sums_of_linear p
  intro v
  obtain ⟨_,h⟩ := contact first v
  rw [invariant_eq h]
  exact primary_bound h b u

/-- Under extension and inverse branch hypotheses, all angles of the
fixed parent are included. No restriction to a compact arc is made. -/
public theorem fixed_parent (b : 0 < L) (u : InverseEstimate U A L)
    (hc : 0 < C) (hd : 0 < D) (a : ChartOn U A (region C D)) :
    Summable (forcedTerm U) ∧ Summable (endpointTerm U) ∧ Summable (slopeProduct U) ∧
      Summable fun v : Turn ↦ pairing (target (U,v)) 1 := by
  obtain ⟨B,p,t⟩ := linear_of_region b u hc hd a
  exact sums_of_linear p.le t

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
