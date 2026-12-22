module

public import MandelbrotArea.FaberEdgePair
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
# Finite precision for weighted layer sums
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

@[expose] public def partialFlux (n L : ℕ) := ∑ i ∈ range L, weighted n i
@[expose] public def flow (n : ℕ) : PS := PowerSeries.mk fun j ↦ cf j (partialFlux n (j+1))

public lemma big (n : ℕ) (h : j < i) : cf j (weighted n i) = 0 := by
  have t := h.trans_le (Nat.le_mul_of_pos_right i (shift_pos n))
  rw [weighted,piece,← mul_assoc,coeff_mul_X_pow',ite_eq_right t.not_ge]

public lemma enough (n : ℕ) (h : j < L) :
    cf j (flow n) = cf j (partialFlux n L) := by
  rw [flow,coeff_mk,partialFlux,partialFlux,map_sum,map_sum]
  exact Finset.sum_subset (Finset.range_mono h) fun i _ t ↦
    big _ (by simp only [Finset.mem_range] at t;omega)

public lemma cut (n L : ℕ) : X^L ∣ flow n - partialFlux n L := by
  rw [X_pow_dvd_iff]
  exact fun j u ↦ by rw [map_sub,enough n u,sub_self]

public lemma cut_plain (n L : ℕ) : X^L ∣ cascadeSeries n - part n L := by
  rw [X_pow_dvd_iff]
  intro j u
  rw [map_sub,sub_eq_zero,part,map_sum,series_coeff]
  exact Layers.recover (u.trans_le (Nat.le_mul_of_pos_right L (shift_pos n)))

public lemma flow_one (n : ℕ) : constantCoeff (flow n)=1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,enough n (by decide : 0 < 1)]
  simp [partialFlux,weighted,piece_zero]
end Edge
end
end MandelbrotArea.Faber
