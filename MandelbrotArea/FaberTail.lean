module

public import MandelbrotArea.FaberParseval
public import MandelbrotArea.Reversion
public import MandelbrotArea.Recurrence
public import MandelbrotArea.Density
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Removing an arbitrary initial Taylor segment without a singular value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
/-- Delete the first d coefficients and shift down by d, including at zero. -/
@[expose] public def tail (u : ℂ → ℂ) : ℕ → (ℂ → ℂ)
  | 0 => u
  | d+1 => dslope (tail u d) 0

public lemma tail_analytic (h : AnalyticAt ℂ u z) (d : ℕ) : AnalyticAt ℂ (tail u d) z := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.dslope

public lemma tail_coeff (h : AnalyticAt ℂ u 0) (d j : ℕ) :
    coeff (tail u d) j = coeff u (d+j) := by
  induction d generalizing j with
  | zero => rw [zero_add,tail]
  | succ d ih =>
    rw [tail,Reversion.divided (tail_analytic h d),ih,Nat.succ_add,Nat.add_succ]

public lemma tail_recover (h : AnalyticAt ℂ u 0)
    (e : ∀ j, 0 < j → j < d → coeff u j = 0) (p : 0 < d) (z : ℂ) :
    z^d * tail u d z = u z - u 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    have b := sub_smul_dslope (tail u d) 0 z
    rw [sub_zero,smul_eq_mul] at b
    rw [tail,pow_succ,mul_assoc,b]
    by_cases t : d = 0
    · simp [t,tail]
    have y : tail u d 0 = 0 := by
      rw [← Reversion.zero (tail u d),tail_coeff h,add_zero,e d (by omega) (by omega)]
    rw [y,sub_zero,ih (fun j l k ↦ e j l (by omega)) (by omega)]
end
end MandelbrotArea.Faber
