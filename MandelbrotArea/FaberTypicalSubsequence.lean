module

public import MandelbrotArea.FaberTypicalVanishing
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

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Poisson

import Mathlib.Analysis.PSeries

/-!
# Average logarithmic modulus tends to zero along the sixth powers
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
namespace Typical
open Noise
open Return
open InnerProductSpace
open Harmonic
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Access
open Periods.Renorm.Julia (value_iter)
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open MeromorphicOn

open Periods (attracting attracting_open all_subset)
variable {G H : ℂ → ℝ}

public lemma diagonal_bound (t : 3 ≤ k) :
    (20*k:ℝ)*diagonal k / (↑(k^6:ℕ):ℝ) ≤ 2560*π*(1/(k:ℝ)^3) := by
  have p : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have g : 0 < (k:ℝ) := by linarith only [p]
  have b : Noise.span k ≤ 8*(k:ℝ) := by rw [Noise.span];linarith only [p]
  have a := pow_le_pow_left₀ (span_pos k).le b 2
  rw [Nat.cast_pow,diagonal]
  calc
    _ ≤ 20*k*(2*π*(8*(k:ℝ))^2) / (k:ℝ)^6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left a (by positivity)) (by positivity)) (by positivity)
    _ = _ := by field_simp;ring

public theorem square_decay : ∀ᵐ θ ∂volume.restrict angles,
    Tendsto (fun k : ℕ ↦ square k (k^6) θ) atTop (𝓝 0) := by
  have b := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)).mul_left (2560*π)
  refine vanish (F:=fun k ↦ square k (k^6))
    (fun _ ↦ square_integrable ..) (Eventually.of_forall fun _ _ ↦ sq_nonneg _)
    (far_sum.add b) ?_
  filter_upwards [eventually_ge_atTop 3] with k e
  exact (second_moment e (pow_pos (by omega : 0 < k) 6)).trans
    (add_le_add le_rfl (diagonal_bound e))

public theorem excess_decay : ∀ᵐ θ ∂volume.restrict angles,
    Tendsto (fun k : ℕ ↦ excess k (k^6) θ) atTop (𝓝 0) := by
  refine vanish (F:=fun k ↦ excess k (k^6)) (fun _ ↦ excess_integrable ..)
    ?_ (loss_sum.mul_left (2*π)) ?_
  · filter_upwards [safe_land] with θ h k
    exact div_nonneg (Finset.sum_nonneg (fun i _ ↦ bill_nonneg h k i)) (by positivity)
  filter_upwards [eventually_gt_atTop 0] with k e
  exact excess_bound _ (pow_pos e 6)

public theorem on_sixth_powers : ∀ᵐ θ ∂volume.restrict angles,
    Tendsto (fun k : ℕ ↦ uncut (k^6) θ / (↑(k^6:ℕ):ℝ)) atTop (𝓝 0) := by
  filter_upwards [square_decay,excess_decay] with θ b h
  have a : Tendsto (fun k : ℕ ↦ truncated k (k^6) θ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [comp_def,square,Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto _).comp b
  have t := a.sub h
  simpa only [excess_eq,sub_zero] using t
end Typical
end
end MandelbrotArea.Faber
