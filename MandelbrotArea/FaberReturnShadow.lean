module

public import MandelbrotArea.FaberReturnStay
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

public import Ray.Multibrot.PotentialLower
public import Mathlib.Analysis.Complex.JensenFormula

/-!
# A degree-independent Green function bound at every small critical return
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
open Periods (critical critical_entire critical_bound critical_eq)
open Real (log)
open Finset (range)
open Block Layers
open Profile
namespace Return
open Harmonic
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

public lemma close (h : ‖critical n c‖ ≤ target k) (e : i ≤ k) :
    ‖critical (n+1+i) c - critical i c‖ ≤ target (k-i)^2 := by
  induction i with
  | zero =>
    rw [Nat.sub_zero,Nat.add_zero,critical,id_eq,critical,
      show critical n c ^ 2 + c - c = critical n c ^ 2 by ring,norm_pow]
    exact pow_le_pow_left₀ (_root_.norm_nonneg _) h _
  | succ i ih =>
    have b := ih (by omega)
    have t := next (near (h.trans (small _)))
      (b.trans (pow_le_one₀ (positive _).le (small _)))
    refine t.trans ((mul_le_mul_of_nonneg_left b (by norm_num)).trans_eq ?_)
    rw [show k-i=k-(i+1)+1 by omega,target,target,pow_succ]
    ring

public lemma bounded (h : ‖critical n c‖ ≤ target k) :
    ‖critical (n+1+k) c‖ ≤ 4 := by
  have t := close h (le_refl k)
  rw [Nat.sub_self,target,pow_zero,one_pow] at t
  exact (comparison (near (h.trans (small _))) t).2

public lemma power (c : ℂ) (i : ℕ) :
    Julia.value c (critical i c) = (potential 2 c)^(2^i) := by
  rw [potential_coe,critical_eq]
  exact value_iter c c i

public lemma lower (h : ‖critical n c‖ ≤ target k) :
    0.216 ≤ (potential 2 c)^(2^(n+1+k)) := by
  rw [← power]
  exact le_potential ((near (h.trans (small _))).trans (by norm_num)) (bounded h)

@[expose] public def loss (k : ℕ) := 2/(2:ℝ)^k
@[expose] public def green (c : ℂ) := -log (potential 2 c)

public lemma log_lower : -4 ≤ log 0.216 := by
  have e := Real.log_le_sub_one_of_pos (show (0:ℝ) < (0.216:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at e
  linarith

public theorem green_bound (h : ‖critical n c‖ ≤ target k) :
    degree n * green c ≤ loss k := by
  have a := log_lower.trans (Real.log_le_log (by norm_num) (lower h))
  rw [Real.log_pow,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_succ] at a
  rw [degree,green,loss,Nat.cast_pow,Nat.cast_ofNat,le_div_iff₀ (by positivity)]
  linarith only [a]
end Return
end
end MandelbrotArea.Faber
