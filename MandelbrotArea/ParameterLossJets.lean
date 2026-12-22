module

public import MandelbrotArea.ParameterLossEscape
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
# Cauchy control of every order and every earlier iterate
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

public theorem jets (h : Real.exp (-(ε*√n)) < cap n c) (t : i ≤ n) (j : ℕ) :
    ‖iteratedDeriv j (critical i) c‖ ≤
      (j.factorial:ℝ) * 3 * Real.exp ((j:ℝ)*(ε*√n)) := by
  have e : ∀ y ∈ sphere c (Real.exp (-(ε*√n))), ‖critical i y‖ ≤ 3 :=
    fun _ hy ↦ Window.bounded ((mem_sphere.mp hy).trans_lt (h.trans_le (cap_le _ _))) i t
  have b := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (Real.exp_pos _) (critical_entire i).diffContOnCl e
  rwa [Real.exp_neg,inv_pow,div_inv_eq_mul,← Real.exp_nat_mul] at b

public theorem disks :
    ∀ᵐ c : ℂ ∂volume, c ∈ M → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∀ y ∈ closedBall c (Real.exp (-(ε*√n))),
        (∀ i ≤ n, ‖critical i y‖ ≤ 3) ∧ (∀ i < n, critical i y ≠ 0)) ∧
      (∀ i ≤ n, ∀ j : ℕ, ‖iteratedDeriv j (critical i) c‖ ≤
        (j.factorial:ℝ) * 3 * Real.exp ((j:ℝ)*(ε*√n))) := by
  filter_upwards [uniform] with c h hc ε p
  filter_upwards [h hc ε p] with n v
  exact ⟨fun _ hy ↦ ⟨Window.bounded ((mem_closedBall.mp hy).trans_lt
    (v.1.trans_le (cap_le _ _))), fun _ i ↦ clear v.2 hy i⟩,
    fun _ t ↦ jets v.1 t⟩
end Loss
end
end MandelbrotArea.Periods
