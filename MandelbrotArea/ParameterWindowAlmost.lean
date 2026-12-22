module

public import MandelbrotArea.ParameterWindowScale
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

/-!
# A simultaneous lower bound for distances to all centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Window
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

public theorem comparison {N : ℕ → ℕ} {b : ℕ → ℝ}
    (p : ∀ i, 0 ≤ b i) (u : ∀ i, b i ≤ 1)
    (s : Summable (fun i ↦ b i^2*(3*(N i:ℝ)+2))) :
    ∀ᵐ x : ℂ ∂volume, ∀ᶠ i : ℕ in atTop, ∀ H : ↑components, period H ≤ N i →
      b i * size (N i) x ≤ 9*dist x (mark H) := by
  have h : ∑' i, volume (cluster (N i) (b i)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun i ↦ area (N i) (p i)))
    rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) s]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  filter_upwards [ae_eventually_notMem h] with x t
  filter_upwards [t] with i e H l
  exact avoid e (p i) (u i) l

public theorem polynomial :
    ∀ᵐ x : ℂ ∂volume, ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, period H ≤ n →
      size n x ≤ 9*((n:ℝ)+1)^2*dist x (mark H) := by
  let b (n : ℕ) := 1/((n:ℝ)+1)^2
  have h : Summable (fun n : ℕ ↦ b n^2*(3*(n:ℝ)+2)) := by
    have g := ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))).mul_left 3
    apply g.of_nonneg_of_le (fun n ↦ by positivity)
    intro n
    unfold b
    push_cast
    field_simp
    linarith
  have e (n : ℕ) : b n ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (by simp)) (by positivity)
  filter_upwards [comparison (N:=id) (fun n ↦ by unfold b;positivity) e h] with x y
  filter_upwards [y] with n t H l
  have v := t H l
  simp only [id,b] at v
  field_simp at v
  linarith only [v]
end Window
end
end MandelbrotArea.Periods
