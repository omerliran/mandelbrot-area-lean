module

public import MandelbrotArea.FaberShiftMean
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

public import Ray.Multibrot.Tail
public import Ray.Koebe.Gronwall
public import Ray.Multibrot.RayBound
public import Ray.Multibrot.Rinv
public import Ray.Dynamics.Postcritical
public import Ray.Multibrot.Postcritical
public import MandelbrotArea.RayMotion

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The missing mass dominates every positive Fourier mode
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
open Finset (range)
open Block Layers
open Profile
namespace Shifts
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal


variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

public lemma mode_zero (h : 0 < k) (R : ℝ) :
    circleAverage (fun z : ℂ ↦ conj (z^k)) 0 R = 0 := by
  rw [← dilate]
  have e := Periods.RadialSum.TracePair.Moving.average_mode 0 k (conj ((R:ℂ)^k))
  rw [ite_eq_right h.ne] at e
  unfold Periods.RadialSum.mode at e
  simpa only [pow_zero,mul_one,mul_pow,map_mul] using e

public lemma residual_le (u : z ∈ punctured) (F : Finset ℕ) (k : ℕ) :
    ‖conj (z^k) - ∑ m ∈ F, tone k m z‖ ≤ 1 - ∑ m ∈ F, Dynamical.term m z := by
  have le : ∑ m ∈ F, Dynamical.term m z ≤ 1 := by
    have e := exterior_series u
    exact (e.summable.sum_le_tsum F (fun m _ ↦ term_pos m z)).trans
      (e.tsum_eq.trans_le (sub_le_self _ (bounds u).1))
  have eq : conj (z^k) - ∑ m ∈ F, tone k m z =
      conj (z^k)*((1 - ∑ m ∈ F, Dynamical.term m z:ℝ):ℂ) := by
    simp only [tone,← Finset.mul_sum,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_sum,mul_sub,mul_one]
  rw [eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr le),
    Complex.norm_conj,norm_pow]
  exact mul_le_of_le_one_left (sub_nonneg.mpr le)
    (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp u.1).le)
end Shifts
end
end MandelbrotArea.Faber
