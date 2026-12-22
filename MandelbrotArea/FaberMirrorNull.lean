module

public import MandelbrotArea.FaberMirrorPair
public import MandelbrotArea.FaberPullInteriorIdentity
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

/-!
# Orthogonality in every null omitted region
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
namespace Mirror
open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff
open Dynamical
variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

/-- Green's formula leaves just the Kronecker term when the omitted
region has area zero. -/
public theorem Row.orthogonal (hG : Frame g) (h : volume (region g) = 0)
    (H : Row g P d u) (K : Row g Q m v) (l : m ≤ d) :
    HasSum (fun j : ℕ ↦ (j:ℂ)*(conj (coeff u j)*coeff v j)) ((m:ℂ)*0^(d-m)) := by
  have s := (H.series hG K l).div_const (π:ℂ)
  have p : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have t : pairing (region g) P Q = 0 := by
    unfold pairing
    rw [Measure.restrict_eq_zero.mpr h, integral_zero_measure]
  rw [t,sub_zero,mul_div_cancel_left₀ _ p] at s
  refine s.congr_fun fun j ↦ ?_
  rw [entry,mul_assoc,mul_div_cancel_left₀ _ p]

public theorem Row.full (hG : Frame g) (h : volume (region g) = 0)
    (H : Row g P d u) (K : Row g Q m v) :
    HasSum (fun j : ℕ ↦ (j:ℂ)*(conj (coeff u j)*coeff v j))
      (if m=d then (m:ℂ) else 0) := by
  rcases lt_trichotomy m d with b|b|b
  · simpa only [ite_eq_right b.ne,zero_pow (Nat.sub_ne_zero_of_lt b),mul_zero] using
      H.orthogonal hG h K b.le
  · subst m
    simpa using H.orthogonal hG h K le_rfl
  · have s := (K.orthogonal hG h H b.le).star
    simp only [ite_eq_right b.ne',zero_pow (Nat.sub_ne_zero_of_lt b),mul_zero,star_zero,
      star_mul,Complex.star_def,map_natCast,starRingEnd_self_apply] at s ⊢
    exact s.congr_fun fun j ↦ by ring

public theorem Row.norm (hG : Frame g) (h : volume (region g) = 0)
    (H : Row g P d u) : HasSum (fun j : ℕ ↦ (j:ℝ)*‖coeff u j‖^2) (d:ℝ) := by
  have s := H.full hG h H
  rw [ite_eq_left rfl] at s
  apply Complex.hasSum_ofReal.mp
  push_cast
  exact s.congr_fun fun j ↦ by
    simp only [mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
end Mirror
end
end MandelbrotArea.Faber
