module

public import MandelbrotArea.FaberHardyPartial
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
# Radial limit of mixed circular averages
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

public theorem full (a : Expansion P B d) (b : Expansion Q F m) :
    Tendsto (avg B F) (𝓝[<] 1) (𝓝 (∑' i, coeff B i*conj (coeff F i))) := by
  let V (r : ℝ) (i : ℕ) := coeff B i * conj (coeff F i) * ((r:ℂ)^2)^i
  have t : Tendsto (fun r ↦ ∑' i, V r i) (𝓝[<] 1)
      (𝓝 (∑' i, coeff B i * conj (coeff F i))) := by
    refine tendsto_tsum_of_dominated_convergence (f:=V) (paired a b).norm ?_ ?_
    · intro i
      have u : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
      simpa only [V,Complex.ofReal_one,one_pow,mul_one] using
        ((u.ofReal.pow 2).pow i).const_mul (coeff B i * conj (coeff F i))
    · filter_upwards [Dynamical.radii] with r e i
      unfold V
      rw [norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg e.1.le]
      exact mul_le_of_le_one_right (_root_.norm_nonneg _)
        (pow_le_one₀ (by positivity) (pow_le_one₀ e.1.le e.2.le))
  exact t.congr' (Dynamical.radii.mono fun _ h ↦ (disk a b h.1.le h.2).tsum_eq)

public lemma angular (f : ℂ → ℂ) (r : ℝ) :
    (∫ θ in angles, f (circleMap 0 r θ)) = (2*π:ℝ) • circleAverage f 0 r := by
  rw [Real.circleAverage_eq_integral_add (-π),smul_smul,
    mul_inv_cancel₀ (show 2*π ≠ 0 by positivity),one_smul,
    intervalIntegral.integral_comp_add_right (fun θ ↦ f (circleMap 0 r θ)),
    zero_add,show 2*π + -π = π by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),angles,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
end Hardy
end
end MandelbrotArea.Faber
