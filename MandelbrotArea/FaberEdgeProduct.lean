module

public import MandelbrotArea.FaberEdgeTail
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
# The weighted row advances by multiplication by the critical series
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
namespace Edge
open Slice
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
variable {L N u₀ : ℕ} {α β : ℕ → PS}

public lemma high_product (n L : ℕ) :
    X^L ∣ part n L * partialFlux n L -
      ∑ m ∈ range L, pair (piece n) (weighted n) m := by
  unfold part partialFlux pair
  rw [Finset.sum_mul,Finset.sum_range_diag_flip L
    (fun i j ↦ piece n i * weighted n j),← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i b ↦ ?_
  have h := Finset.mem_range.mp b
  rw [Finset.mul_sum]
  let F' (j) := piece n i * weighted n j
  have w : (∑ k ∈ range L, F' k) - (∑ k ∈ range (L-i), F' k) =
      ∑ k ∈ range i, F' (L-i+k) := by
    have e := Finset.sum_range_add F' (L-i) i
    rw [Nat.sub_add_cancel h.le] at e
    rw [e,add_sub_cancel_left]
  rw [w]
  refine Finset.dvd_sum fun k _ ↦ ?_
  unfold F' weighted piece
  rw [← mul_assoc (1-_),mul_mul_mul_comm,← pow_add,← Nat.add_mul]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _
    ((show L ≤ i+(L-i+k) by omega).trans (Nat.le_mul_of_pos_right _ (shift_pos n)))) _

public lemma paired_cut (n L : ℕ) :
    X^L ∣ cascadeSeries n * flow n - partialFlux (n+1) L := by
  have e := high_product n (2*L)
  rw [joined] at e
  apply dvd_trans (pow_dvd_pow X (by omega : L ≤ 2*L))
  rw [show cascadeSeries n * flow n - partialFlux (n+1) L =
    (cascadeSeries n - part n (2*L)) * flow n +
    part n (2*L) * (flow n - partialFlux n (2*L)) +
    (part n (2*L)*partialFlux n (2*L)-partialFlux (n+1) L) by ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (cut_plain _ _) _)
    (dvd_mul_of_dvd_right (cut _ _) _)) e

public theorem step (n : ℕ) :
    cascadeSeries n * flow n = flow (n+1) := by
  ext j
  have v := X_pow_dvd_iff.mp (paired_cut n (j+1)) j (Nat.lt_succ_self j)
  rw [map_sub,sub_eq_zero] at v
  exact v.trans (enough (n+1) (Nat.lt_succ_self j)).symm
end Edge
end
end MandelbrotArea.Faber
