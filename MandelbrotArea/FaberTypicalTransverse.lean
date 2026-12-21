module

public import MandelbrotArea.FaberTypicalExponent
public import MandelbrotArea.SummableTransversality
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

public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Transfer of the Lyapunov exponent to parameter derivatives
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

open Periods (dyn Expanding expanding_data derivative_ratio)

public theorem inverse_powers (g : Expanding c) {α : ℝ} (p : 0 < α) :
    Summable fun n ↦ ‖(dyn c n)⁻¹‖ ^ α := by
  obtain ⟨b,h,u⟩ := g
  have v := zero_lt_one.trans h
  have e := Real.rpow_lt_one (inv_nonneg.mpr v.le) (inv_lt_one_of_one_lt₀ h) p
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by positivity) e) ?_
  filter_upwards [u] with n l
  rw [Real.norm_of_nonneg (by positivity),norm_inv,← Real.rpow_mul_natCast
    (by positivity),mul_comm, Real.rpow_natCast_mul (by positivity),inv_pow]
  exact Real.rpow_le_rpow (by positivity) (inv_anti₀ (pow_pos v n) l) p.le

public theorem nonzero_ratio (a : c ∈ M) (g : Expanding c) :
    ∃ s : ℂ, s ≠ 0 ∧ Tendsto (fun n ↦ deriv (critical n) c / dyn c n) atTop (𝓝 s) := by
  obtain ⟨p,q⟩ := expanding_data g
  refine ⟨_,Periods.SummableOrbit.nonvanish c a p q,?_⟩
  simpa only [comp_def,← derivative_ratio p] using
    q.of_norm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

public theorem parameter_exponent : ∀ᵐ θ ∂volume.restrict angles,
    Tendsto (fun n : ℕ ↦ log ‖deriv (critical n) (land θ)‖ / n) atTop (𝓝 (log 2)) := by
  filter_upwards [exponent,membership,collet_eckmann] with θ h a g
  obtain ⟨s,hs,t⟩ := nonzero_ratio a g
  have d := (expanding_data g).1
  have l := (t.norm.log (norm_ne_zero_iff.mpr hs)).mul
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [mul_zero] at l
  have b := l.add h
  rw [zero_add] at b
  refine b.congr' ?_
  filter_upwards [t.eventually_ne hs] with n e
  have q := (div_ne_zero_iff.mp e).1
  simp only [comp_apply,norm_div,Real.log_div (norm_ne_zero_iff.mpr q)
    (norm_ne_zero_iff.mpr (d n)),← div_eq_mul_inv,sub_div,sub_add_cancel]
end Typical
end
end MandelbrotArea.Faber
