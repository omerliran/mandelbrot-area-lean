module

public import MandelbrotArea.FaberShiftBound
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
# Full orthogonality of distinct shifts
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

public lemma finite_estimate (h : 0 < k) (F : Finset ℕ) :
    ‖∑ m ∈ F, ∑' j, lag k (m,j)‖ ≤ 1 - ∑ m ∈ F, ∑' j, weights (m,j) := by
  exact le_of_tendsto_of_tendsto
    (tendsto_finsetSum F (fun m _ ↦ tone_limit k m)).norm
    (tendsto_const_nhds.sub (tendsto_finsetSum F (fun m _ ↦ energy_limit m)))
    (radii.mono fun _ a ↦ finite_mean a.1 a.2 h F)

public theorem lag_zero (h : 0 < k) : (∑' x, lag k x) = 0 := by
  have v : ‖∑' m, ∑' j, lag k (m,j)‖ ≤ 1 - ∑' m, ∑' j, weights (m,j) := by
    exact le_of_tendsto_of_tendsto
      (Tendsto.norm (lag_summable k).prod.hasSum)
      (tendsto_const_nhds.sub summable_weights.prod.hasSum)
      (Eventually.of_forall (finite_estimate h))
  rw [← summable_weights.tsum_prod,show (∑' x, weights x) = 1 from Pull.full,sub_self,
    ← (lag_summable k).tsum_prod] at v
  exact norm_le_zero_iff.mp v

public theorem autocorrelation (k : ℕ) :
    HasSum (lag k) (if k = 0 then 1 else 0) := by
  rcases k.eq_zero_or_pos with rfl|h
  · rw [ite_eq_left rfl]
    have s : HasSum weights 1 := by rw [← Pull.full];exact summable_weights.hasSum
    have e := Complex.ofRealCLM.hasSum s
    simp only [Complex.ofRealCLM_apply] at e
    rw [Complex.ofReal_one] at e
    exact e.congr_fun fun x ↦ by
      simp only [lag,weights,moment,add_zero,Complex.mul_conj,
        Complex.normSq_eq_norm_sq,Complex.ofReal_mul]
  · rw [ite_eq_right h.ne']
    exact (lag_zero h) ▸ (lag_summable k).hasSum
end Shifts
end
end MandelbrotArea.Faber
