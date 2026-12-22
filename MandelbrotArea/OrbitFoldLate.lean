module

public import MandelbrotArea.OrbitFoldColor
public import MandelbrotArea.OrbitFoldMature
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
# Failure of the sharper bound forces late pairs of nearby records
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace OrbitFold
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}

public lemma too_many (s : InfiniteReturns c) (ha : 1 < a) (hv : 1 < v)
    (e : ¬ Ceiling c (a*v)) (w : 0 < p) (b : (4:ℝ)^M₀ ≤ v^p) (H₀ : ℕ) :
    ∃ i m : ℕ, H₀ ≤ m ∧ M₀ < (records (score c a i) m (m+p)).card := by
  by_contra! t
  have A := zero_lt_one.trans ha
  apply e
  refine ⟨4^(H₀+p),one_le_pow₀ (by norm_num),fun i n ↦ ?_⟩
  have h := bound (change s ha i) (by unfold score;positivity) hv w b (t i) n
  rw [score,score,Nat.add_zero,pow_zero,div_one,div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by rw [mul_pow];ring)

public lemma late (s : InfiniteReturns c) (ha : 1 < a) (hv : 1 < v)
    (e : ¬ Ceiling c (a*v)) (r : 0 < R) :
    ∃ p : ℕ, ∀ H₀ : ℕ, ∃ i n l : ℕ, H₀ < n ∧ 0 < l ∧ l ≤ p ∧
      RecordAt (score c a i) n ∧ RecordAt (score c a i) (n+l) ∧
      dist (critical (i+n) c) (critical (i+n+l) c) ≤ R := by
  obtain ⟨M₀,p,w,b,T⟩ := collide s r hv
  refine ⟨p,fun H₀ ↦ ?_⟩
  obtain ⟨i,m,d,u⟩ := too_many s ha hv e w b H₀
  obtain ⟨n,l,z,h⟩ := T i m _ u
  exact ⟨i,n,l,d.trans_lt z,h⟩
end OrbitFold
end
end MandelbrotArea.Periods
