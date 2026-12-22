module

public import MandelbrotArea.FaberSliceMean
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

public import Mathlib.RingTheory.PowerSeries.Derivative

public import Mathlib.Analysis.Real.Pi.Wallis

/-!
# All positive-degree correlations from one polynomial moment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Slice
open Harmonic Exchange
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {t y : ℂ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

open Hardy Lacunary
open Grunsky (plan canonical)
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
open PowerSeries
variable {U V W : PS}
open Bernoulli (p)

public theorem diagonal (n : ℕ) : form (n+1) (n+1) / 2 = (cost n:ℂ) := by
  have x := Complex.hasSum_ofReal.mpr (mass n)
  push_cast at x
  have y := cross (Nat.succ_pos n) (Nat.succ_pos n)
  have z := HasSum.unique y (x.congr_fun fun k ↦ by
    rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow])
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp at z ⊢
  linear_combination z

public theorem positive_shift (p : 0 < q) :
    HasSum (fun n : ℕ ↦ form (n+1+q) (n+1) / 2) (mean q) := by
  have t := (hasSum_nat_add_iff' 1).mpr (by_degree q)
  rw [ite_eq_right p.ne',Finset.sum_range_one,zero_add,(initial_pair p).tsum_eq] at t
  have e : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have b := t.mul_left ((π:ℂ)/2)
  rw [show (π:ℂ)/2*(0- -2/π*mean q)=mean q by field_simp;ring] at b
  refine b.congr_fun fun n ↦ ?_
  rw [(cross (by omega : 0 < n+1+q) (Nat.succ_pos n)).tsum_eq]
  field_simp

public theorem correlations (q : ℕ) :
    HasSum (fun n : ℕ ↦ form (n+1+q) (n+1) / 2) (mean q) := by
  rcases eq_zero_or_pos q with rfl|p
  · simp only [Nat.add_zero,diagonal,mean,ite_true]
    simpa using Complex.hasSum_ofReal.mpr total
  exact positive_shift p
end Slice
end
end MandelbrotArea.Faber
