module

public import MandelbrotArea.FaberTypicalSecond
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
# Almost sure convergence from integrated bounds along a subsequence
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

public theorem vanish {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ}
    (a : ∀ n, IntegrableOn (F n) angles)
    (p : ∀ᵐ θ ∂volume.restrict angles, ∀ n, 0 ≤ F n θ)
    (s : Summable g) (q : ∀ᶠ n in atTop, (∫ θ in angles, F n θ) ≤ g n) :
    ∀ᵐ θ ∂volume.restrict angles, Tendsto (fun n ↦ F n θ) atTop (𝓝 0) := by
  have z (n) : 0 ≤ᵐ[volume.restrict angles] F n := p.mono fun _ h ↦ h n
  have b (n) : 0 ≤ ∫ θ in angles, F n θ := integral_nonneg_of_ae (z n)
  have h : Summable (fun n ↦ ∫ θ in angles, F n θ) :=
    .of_norm_bounded_eventually_nat s (q.mono fun n u ↦ by rw [Real.norm_of_nonneg (b n)];exact u)
  let D (n : ℕ) (θ : ℝ) := ENNReal.ofReal (F n θ)
  have v (n) : AEMeasurable (D n) (volume.restrict angles) :=
    (a n).aemeasurable.ennreal_ofReal
  have t (n) : (∫⁻ θ in angles, D n θ) =
      ENNReal.ofReal (∫ θ in angles, F n θ) :=
    (ofReal_integral_eq_lintegral_ofReal (a n) (z n)).symm
  have w : (∫⁻ θ in angles, ∑' n, D n θ) ≠ ⊤ := by
    rw [lintegral_tsum v]
    simp_rw [t]
    rw [← ENNReal.ofReal_tsum_of_nonneg b h]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum v) w,p] with θ e r
  have m : Summable fun n ↦ F n θ :=
    (ENNReal.summable_toReal e.ne).congr fun n ↦ ENNReal.toReal_ofReal (r n)
  exact m.tendsto_atTop_zero

public lemma loss_sum : Summable Return.loss := by
  have a := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num)).mul_left 2
  exact a.congr fun k ↦ by rw [inv_pow,← div_eq_mul_inv];rfl

public lemma far_sum : Summable far := by
  have p : ‖(2:ℝ)⁻¹‖ < 1 := by norm_num
  have y := (summable_pow_mul_geometric_of_norm_lt_one 1 p).add
    (summable_geometric_of_norm_lt_one p)
  refine (y.mul_left (288*π)).congr fun k ↦ ?_
  rw [far,Noise.span,Return.loss,pow_one,inv_pow,div_eq_mul_inv]
  ring
end Typical
end
end MandelbrotArea.Faber
