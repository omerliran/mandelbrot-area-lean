module

public import MandelbrotArea.ParameterLossAll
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
# Dyadic cutoff at inverse square root scale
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

public theorem shift {g : ℕ → ℝ≥0∞} (h : ∑' n, g n ≠ ∞) :
    ∑' n, g (n+1) ≠ ∞ := by
  exact ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective g)

public theorem later : ∑' n, volume (shell (n+1)) ≠ ∞ :=
  shift (g:=fun n ↦ volume (shell n)) shell_summable

public theorem choose_power (h : 1 ≤ L) (n : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ (1/2:ℝ)^m ≤ 1/(L*√(n+1)) ∧
      1/(L*√(n+1)) ≤ 2*(1/2:ℝ)^m := by
  have a := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ n+1 by simp)
  have t := one_le_mul_of_one_le_of_one_le h a
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near_of_lt_one
    (one_div_pos.mpr (zero_lt_one.trans_le t))
    (one_div_le_one_div_of_le zero_lt_one t |>.trans (by norm_num))
    (by norm_num : 0 < (1/2:ℝ)) (by norm_num)
  exact ⟨i+1,Nat.succ_pos _,hi.le,by rw [pow_succ]; linarith⟩
end Loss
end
end MandelbrotArea.Periods
