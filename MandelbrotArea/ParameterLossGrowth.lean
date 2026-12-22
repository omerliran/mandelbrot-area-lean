module

public import MandelbrotArea.ParameterLossSavings
public import MandelbrotArea.ParameterLossZero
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
# Almost everywhere growth of the logarithmic loss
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

public theorem growth :
    ∀ᵐ c : ℂ ∂volume, c ∈ M →
      Tendsto (fun i : ℕ ↦ level i c / √i) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr fun q : ℕ ↦
    majorize (L:=(q:ℝ)+1) (by simp)] with c t hc
  exact decays (level_nonneg hc) fun q ↦ t q hc

public lemma correction :
    Tendsto (fun i : ℕ ↦ Real.log ((i:ℝ)+1) / √i) atTop (𝓝 0) := by
  have t : Tendsto (fun i : ℕ ↦ Real.log (i:ℝ) / √i) atTop (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have u : Tendsto (fun i : ℕ ↦ Real.log 2 / √i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop root_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun i : ℕ ↦ Real.log 2 / √i + Real.log (i:ℝ) / √i) atTop (𝓝 0)
      by simpa using u.add t)
  · exact Eventually.of_forall fun i ↦ div_nonneg (Real.log_nonneg (by simp)) (by positivity)
  filter_upwards [eventually_ge_atTop 1] with i h
  have p : (1:ℝ) ≤ i := by exact_mod_cast h
  rw [← add_div,← Real.log_mul (by norm_num) (by linarith)]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (by linarith)) (by positivity)
end Loss
end
end MandelbrotArea.Periods
