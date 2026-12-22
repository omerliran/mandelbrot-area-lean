module

public import MandelbrotArea.ParameterWindowAverage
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

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# Two almost-everywhere rates for the distance to every earlier center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Window
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Punctures.Contacts
open Finset (range)
variable {a b : ℕ → ℝ}

public theorem Envelope.summable (e : Envelope a) (v : ∀ n, 0 ≤ a n) :
    Summable (fun n : ℕ ↦ (a n/(n:ℝ))^3) := by
  obtain ⟨b,p,s,t⟩ := e
  apply (hardy p s).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [t] with n h
  have w : 0 ≤ a n/(n:ℝ) := div_nonneg (v n) (by positivity)
  rw [Real.norm_of_nonneg (pow_nonneg w _)]
  exact pow_le_pow_left₀ w (div_le_div_of_nonneg_right h (by positivity)) _

public theorem Envelope.rate (e : Envelope a) (v : ∀ n, 0 ≤ a n) :
    Tendsto (fun n : ℕ ↦ (a n)^3/(n:ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨b,p,s,t⟩ := e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (cube_average p s) (Eventually.of_forall fun n ↦
      div_nonneg (pow_nonneg (v n) _) (sq_nonneg _)) ?_
  filter_upwards [t] with n h
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (v n) h _) (sq_nonneg _)

/-- All periods through n are included in the distance at horizon n. -/
public theorem conclusions :
    ∀ᵐ c : ℂ ∂volume, c ∈ M →
      Summable (fun n : ℕ ↦ (depth c n/(n:ℝ))^3) ∧
      Tendsto (fun n : ℕ ↦ depth c n^3/(n:ℝ)^2) atTop (𝓝 0) := by
  filter_upwards [envelope_ae] with c v t
  have h (n : ℕ) : 0 ≤ depth c n := le_max_left _ _
  exact ⟨(v t).summable h,(v t).rate h⟩
end Window
end
end MandelbrotArea.Periods
