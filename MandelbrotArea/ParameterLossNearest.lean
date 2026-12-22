module

public import MandelbrotArea.ParameterLossGrowth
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
# The nearest center has sub-square-root logarithmic depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Loss
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Punctures.Contacts
open Finset (range)
variable {a b : ℕ → ℝ}
variable {S : ℕ → Set ℂ} {t u : ℝ}
open Window (size depth)

public theorem transfer (hc : c ∈ M) (h : ∀ H : ↑components, period H ≤ n →
    size n c ≤ 9*((n:ℝ)+1)^2*dist c (Window.mark H)) (p : 0 < n) :
    0 < proximity c (n-1) ∧
    depth c n ≤ level n c + Real.log 9 + 2 * Real.log ((n:ℝ)+1) := by
  have u : cap n c ≤ 9*((n:ℝ)+1)^2*proximity c (n-1) :=
    (cap_le n c).trans (h _ ((closest_spec c (n-1)).1.trans (by omega)))
  have v := positive hc n
  have w := pos_of_mul_pos_right (v.trans_le u) (by positivity)
  have k := Real.log_le_log v u
  rw [Real.log_mul (by positivity) w.ne',Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Nat.cast_ofNat] at k
  refine ⟨w,max_le ?_ ?_⟩
  · exact add_nonneg (add_nonneg (level_nonneg hc _) (Real.log_nonneg (by norm_num)))
      (mul_nonneg (by norm_num) (Real.log_nonneg (by simp)))
  unfold level
  linarith only [k]

public theorem nearest :
    ∀ᵐ c : ℂ ∂volume, c ∈ M →
      Tendsto (fun i : ℕ ↦ depth c i / √i) atTop (𝓝 0) := by
  filter_upwards [growth,Window.polynomial] with c h t hc
  have y : Tendsto (fun i : ℕ ↦ Real.log 9 / √i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop root_atTop
  have u := ((h hc).add y).add (correction.const_mul 2)
  simp only [add_zero,mul_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
  · exact Eventually.of_forall fun i ↦ div_nonneg (le_max_left _ _) (by positivity)
  filter_upwards [t,eventually_gt_atTop 0] with i k p
  simpa only [add_div,mul_div_assoc] using
    div_le_div_of_nonneg_right (transfer hc k p).2 (Real.sqrt_nonneg i)
end Loss
end
end MandelbrotArea.Periods
