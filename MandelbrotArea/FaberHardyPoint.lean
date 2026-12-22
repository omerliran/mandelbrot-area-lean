module

public import MandelbrotArea.FaberHardyTurn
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
# The angular sum collapses to one Fourier mode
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
namespace Hardy
open Harmonic Exchange
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {a t y : ℂ} {p : ℝ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

public lemma spin_cancel (q : ℕ) (θ : ℝ) : spin q θ * conj (spin q θ) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit_spin,one_pow,Complex.ofReal_one]

public lemma factor (j l q k : ℕ) (θ : ℝ) :
    kernel j l q k θ = (spin l θ * conj (spin q θ * spin j θ)) *
      (conj (plain j k (land θ))*plain k l (land θ)) := by
  have e : rim k l θ = spin l θ * spin (k+1) θ * plain k l (land θ) := by
    rw [rim,edge,Nat.add_comm k l,Nat.add_assoc,pow_add,spin,spin]
  rw [kernel,e,rim_shift]
  simp only [map_mul]
  linear_combination
    (spin l θ*plain k l (land θ)*conj (spin q θ)*conj (spin j θ)*conj (plain j k (land θ))) *
      (spin_cancel (k+1) θ)

public theorem pointwise (j l q : ℕ) :
    ∀ᵐ θ ∂volume.restrict angles, HasSum (fun k ↦ kernel j l q k θ)
      (if l=j then conj (spin q θ) else 0) := by
  filter_upwards [Exchange.product] with θ t
  have h := (t j l).mul_left (spin l θ * conj (spin q θ * spin j θ))
  have e : spin l θ * conj (spin q θ * spin j θ) * (if l=j then (1:ℂ) else 0) =
      if l=j then conj (spin q θ) else 0 := by
    split
    · next w => rw [w,mul_one,map_mul,mul_left_comm,spin_cancel,mul_one]
    · rw [mul_zero]
  rw [e] at h
  exact h.congr_fun fun k ↦ factor j l q k θ
end Hardy
end
end MandelbrotArea.Faber
