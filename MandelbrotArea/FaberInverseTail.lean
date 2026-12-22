module

public import MandelbrotArea.FaberInverseCompare
public import MandelbrotArea.FaberInverseStable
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
# Uniform tail control by fixed truncations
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
namespace ReciprocalRow
open Slice
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {t y : ℂ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

open Grunsky (plan canonical)
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
open PowerSeries
variable {U V W : PS}


@[expose] public def remnant (m d : ℕ) :=
  ∑' i, portion (range m) inverse (i+d)

@[expose] public def remainder (m : ℕ) := ∑' i, ‖inverse (i+m)‖^2

public lemma nonneg (m d : ℕ) : 0 ≤ remnant m d :=
  tsum_nonneg fun _ ↦ portion_nonneg _ _ _

public lemma remaining (m d : ℕ) :
    squares (Finset.Ico m d) inverse ≤ remainder m := by
  rw [squares,Finset.sum_Ico_eq_sum_range]
  simp_rw [Nat.add_comm m]
  exact ((summable_nat_add_iff m).mpr all_squares).sum_le_tsum _ fun _ _ ↦ sq_nonneg _

public lemma bound_part (s : Finset ℕ) (d : ℕ) :
    ∑' i, portion s inverse (i+d) ≤ quadratic s inverse covariance := by
  have e := (portion_total s inverse).summable.sum_add_tsum_nat_add d
  rw [(portion_total s inverse).tsum_eq] at e
  rw [← e]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ portion_nonneg _ _ i)

public lemma tail_bound (h : m ≤ d) :
    remnant d d ≤ 2*remnant m d + 2*((2*π-2)*remainder m) := by
  have t (s : Finset ℕ) := (summable_nat_add_iff d).mpr (portion_total s inverse).summable
  have a := (t (range d)).tsum_le_tsum (fun i ↦ comparison inverse h (i+d))
    (((t (range m)).mul_left 2).add ((t (Finset.Ico m d)).mul_left 2))
  rw [Summable.tsum_add ((t (range m)).mul_left 2) ((t (Finset.Ico m d)).mul_left 2),
    tsum_mul_left,tsum_mul_left] at a
  have z := base_mass.nonneg fun k ↦ mul_nonneg (density_nonneg k) (sq_nonneg _)
  have b := ((bound_part (Finset.Ico m d) d).trans (Slice.uniform _ _).1).trans
    (mul_le_mul_of_nonneg_left (remaining m d) (by linarith))
  exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left b (by norm_num)))
end ReciprocalRow
end
end MandelbrotArea.Faber
