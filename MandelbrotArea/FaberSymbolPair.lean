module

public import MandelbrotArea.FaberSymbolDerivative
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

/-!
# Pairing against the derivative of the exterior map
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
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Symbol
open Dynamical Shifts
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal


variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open Periods.RadialSum.LogMean (Schur)

@[expose] public def paired (f : ℂ → ℂ) (i : ℕ) :=
  coeff (fun z ↦ pray 2 z * f z) i * conj (coeff (pray 2) (i+1))

public lemma paired_norm (f : ℂ → ℂ) (i : ℕ) :
    ‖paired f i‖ = Real.sqrt (diskCost (fun z ↦ pray 2 z*f z) i) *
      Real.sqrt (diskCost (deriv (pray 2)) i) := by
  rw [← Real.sqrt_mul (cost_pos _ _),← Real.sqrt_sq (norm_nonneg (paired f i))]
  congr 1
  rw [paired,norm_mul,Complex.norm_conj,diskCost,diskCost,wt,Reversion.diff,norm_mul,
    show ‖(i+1:ℂ)‖=(i+1:ℝ) by simpa using Complex.norm_natCast (i+1)]
  field_simp

public lemma paired_quotient (i : ℕ) :
    paired quotient i = (diskCost (deriv (pray 2)) i : ℂ) := by
  have g : (fun z ↦ pray 2 z * quotient z) =ᶠ[𝓝 0] deriv (pray 2) := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z a
    rw [quotient,reciprocalC,← mul_assoc,mul_inv_cancel₀ (pray_ne_zero a),one_mul]
  rw [paired,coeff_congr g,diskCost,Reversion.diff,wt,norm_mul,
    show ‖(i+1:ℂ)‖=(i+1:ℝ) by simpa using Complex.norm_natCast (i+1),
    mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_pow]
  have eq : ((i:ℝ)+1)⁻¹ * (((i:ℝ)+1)^2 * ‖coeff (pray 2) (i+1)‖^2) =
      ((i:ℝ)+1)*‖coeff (pray 2) (i+1)‖^2 := by field_simp
  rw [eq,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast]
end Symbol
end
end MandelbrotArea.Faber
