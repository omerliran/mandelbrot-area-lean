module

public import MandelbrotArea.TraceTubeValence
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The parameter and dynamical derivatives of every finite iterate
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

open MeasureTheory
open scoped ENNReal Classical
variable {S U : Set ℂ} {P : ℕ → Set ℂ} {Y : ℂ → ℝ≥0∞}

open Polynomial

public theorem in_parameter (z : ℂ) (n : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 2^n ∧ ∀ c, (quad c)^[n] z = P.eval c := by
  induction n with
  | zero => exact ⟨C z,by simp,fun c ↦ by simp⟩
  | succ n ih =>
    obtain ⟨P,b,e⟩ := ih
    refine ⟨P^2+X,(natDegree_add_le ..).trans (max_le ?_ ?_),?_⟩
    · rw [natDegree_pow,pow_succ']
      exact Nat.mul_le_mul_left _ b
    · rw [natDegree_X]
      exact Nat.one_le_pow _ _ (by decide)
    intro c
    rw [iterate_succ_apply',quad,e c,eval_add,eval_pow,eval_X]

@[expose] public def response (c z : ℂ) (n : ℕ) :=
  deriv (fun a ↦ (quad a)^[n] z) c

public lemma joint (n : ℕ) : Continuous (fun x : ℂ × ℂ ↦ (quad x.1)^[n] x.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    simp only [iterate_succ_apply',quad]
    exact (ih.pow 2).add continuous_fst

public lemma entire (z : ℂ) (n : ℕ) (c : ℂ) :
    AnalyticAt ℂ (fun a ↦ (quad a)^[n] z) c := by
  induction n with
  | zero => exact analyticAt_const
  | succ n ih =>
    simp only [iterate_succ_apply',quad]
    exact (ih.pow 2).add analyticAt_id

public lemma response_zero (c z : ℂ) : response c z 0 = 0 := by simp [response]

public lemma response_step (c z : ℂ) (n : ℕ) :
    response c z (n+1) = 2*(quad c)^[n] z*response c z n+1 := by
  have d : HasDerivAt (fun a ↦ (quad a)^[n] z) (response c z n) c :=
    (entire z n c).differentiableAt.hasDerivAt
  have w := ((d.pow 2).add (hasDerivAt_id' c)).deriv
  simpa [response,iterate_succ_apply',quad] using! w

public lemma horizontal (n : ℕ) :
    Continuous (fun x : ℂ × ℂ ↦ response x.1 x.2 n) := by
  induction n with
  | zero => simp [response_zero,continuous_const]
  | succ n ih =>
    simp only [response_step]
    exact ((continuous_const.mul (joint n)).mul ih).add continuous_const

public lemma vertical (n : ℕ) :
    Continuous (fun x : ℂ × ℂ ↦ mulAt x.1 x.2 n) := by
  induction n with
  | zero => simp [mulAt,orbit,continuous_const]
  | succ n ih =>
    simp only [mulAt_step,point]
    exact (continuous_const.mul (joint n)).mul ih
end Tube

end
end MandelbrotArea.Periods.Backward
