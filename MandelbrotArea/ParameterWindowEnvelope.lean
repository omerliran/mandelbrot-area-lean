module

public import MandelbrotArea.ParameterWindowLog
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
# Partial sums of an ℓ³ sequence suffice at all late horizons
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

@[expose] public def Envelope (u : ℕ → ℝ) :=
  ∃ b : ℕ → ℝ, (∀ i, 0 ≤ b i) ∧ Summable (fun i ↦ b i^3) ∧
    ∀ᶠ n : ℕ in atTop, u n ≤ ∑ i ∈ range n, b i

public lemma combine {x y : ℝ} (t : 0 ≤ x) (u : 0 ≤ y) :
    (x+y)^3 ≤ 4*(x^3+y^3) := by
  linarith only [mul_nonneg (sq_nonneg (x-y)) (add_nonneg t u)]

public theorem absorb (s : Summable (fun i ↦ a i^3)) (v : ∀ i, 0 ≤ a i) (t : 0 ≤ C) :
    Summable (fun i : ℕ ↦ (2*a i+C/((i:ℝ)+1))^3) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
  apply (((s.mul_left 8).add (h.mul_left (C^3))).mul_left 4).of_nonneg_of_le
    (fun i ↦ by have := v i; positivity)
  intro i
  apply (combine (by have := v i; positivity) (by positivity)).trans_eq
  simp only [Nat.cast_add,Nat.cast_one,mul_pow,div_pow]
  ring

public theorem envelope_ae :
    ∀ᵐ c : ℂ ∂volume, c ∈ M → Envelope (depth c) := by
  filter_upwards [controlled] with c w t
  obtain ⟨δ,a,p,h,s,r⟩ := w t
  refine ⟨_,fun i ↦ ?_,absorb s (fun i ↦ (h i).1)
    (show 0 ≤ 2+|Real.log 9 - Real.log δ| by positivity),?_⟩
  · have := (h i).1
    positivity
  filter_upwards [r,eventually_gt_atTop 0] with n e v
  exact major p h e v
end Window
end
end MandelbrotArea.Periods
