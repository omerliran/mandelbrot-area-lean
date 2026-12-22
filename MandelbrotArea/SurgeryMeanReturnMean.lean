module

public import MandelbrotArea.SurgeryMeanReturnSignal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A single common repetition pays for all candidate periods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public theorem mean (p : 0 < R) (h : ∀ z ∈ ball x R, ‖dyn z n‖ ≤ 64) :
    (∫ z in ball x R, expense n z) ≤ R^2*π*6 := by
  rw [← integral_fixed x p]
  refine setIntegral_mono_on (expense_integrable ..) (integrableOn_const)
    measurableSet_ball fun z m ↦ ?_
  have e : 64 ≤ Real.exp 6 := by have b := exp_one_pow 6; norm_num at b; exact b
  rw [← Real.exp_le_exp,expense,exp_growth]
  exact (max_le (by norm_num : (1:ℝ) ≤ 64) (h _ m)).trans e

/-- Bounded returns at exact multiples of n pay for every candidate period.
A common choice k=n works for all q. -/
public theorem budget_of_multiples (p : 0 < R) (v : 0 < n)
    (h : ∀ k : ℕ, ∀ z ∈ ball x (2*R), ‖dyn z (n*k)‖ ≤ 64) :
    Budget x R n 24 := by
  intro q _ _
  refine ⟨n,v,?_⟩
  rw [Nat.mul_comm q]
  apply (mean (by positivity : 0 < 2*R) (h q)).trans
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast v
  have t := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ R^2*π)
  linarith
end MeanReturn

end
end MandelbrotArea.Periods.Surgery
