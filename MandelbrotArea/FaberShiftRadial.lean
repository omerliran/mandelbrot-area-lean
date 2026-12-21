module

public import MandelbrotArea.FaberShiftMean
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
# The boundary limits of individual rows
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
namespace Shifts
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal


variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

public lemma energy_limit (m : ℕ) :
    Tendsto (fun R ↦ circleAverage (Dynamical.term m) 0 R) (𝓝[<] 1)
      (𝓝 (∑' j, weights (m,j))) := by
  have t : Tendsto (fun R : ℝ ↦ R) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  refine Tendsto.congr' (f₁:=fun R ↦ ∑' j, damp R (m,j))
    (radii.mono fun R h ↦ (term_mean h.1.le h.2 m).tsum_eq) ?_
  refine tendsto_tsum_of_dominated_convergence (f:=fun R j ↦ damp R (m,j)) (energy_row m)
    (fun j ↦ ?_) (radii.mono fun _ h j ↦ damp_bound h.1.le h.2.le (m,j))
  simpa only [damp,one_pow,mul_one] using ((t.pow 2).pow j).const_mul (weights (m,j))

public lemma tone_limit (k m : ℕ) :
    Tendsto (fun R ↦ circleAverage (tone k m) 0 R) (𝓝[<] 1)
      (𝓝 (∑' j, lag k (m,j))) := by
  have t : Tendsto (fun R : ℝ ↦ (R:ℂ)) (𝓝[<] 1) (𝓝 (1:ℂ)) := by
    simpa using (show Tendsto (fun R : ℝ ↦ R) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds).ofReal
  refine Tendsto.congr' (f₁:=fun R : ℝ ↦ ∑' j, lag k (m,j)*((R:ℂ)^2)^(j+k))
    (radii.mono fun R h ↦ (tone_mean h.1.le h.2 k m).tsum_eq) ?_
  refine tendsto_tsum_of_dominated_convergence
    (f:=fun (R : ℝ) j ↦ lag k (m,j)*((R:ℂ)^2)^(j+k)) (shift_row k m).norm
    (fun j ↦ ?_) (radii.mono fun R h j ↦ ?_)
  · simpa only [one_pow,mul_one] using ((t.pow 2).pow (j+k)).const_mul (lag k (m,j))
  · rw [norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg h.1.le]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (sq_nonneg R)
      (pow_le_one₀ h.1.le h.2.le))
end Shifts
end
end MandelbrotArea.Faber
