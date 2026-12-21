module

public import MandelbrotArea.FaberSymbolPair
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
# The derivative pairing is continuous in the disk norm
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

@[expose] public def dirichlet := ∑' i, diskCost (deriv (pray 2)) i

public lemma bound (h : AnalyticAt ℂ f 0) (n : ℕ) :
    ‖∑ i ∈ range n, paired f i‖^2 ≤
      (4 * ∑ i ∈ range n, diskCost f i)*dirichlet := by
  let g := fun z ↦ pray 2 z*f z
  have e := Finset.sum_mul_sq_le_sq_mul_sq (range n) (fun i ↦ Real.sqrt (diskCost g i))
    (fun i ↦ Real.sqrt (diskCost (deriv (pray 2)) i))
  simp_rw [Real.sq_sqrt (cost_pos _ _)] at e
  refine (pow_le_pow_left₀ (_root_.norm_nonneg _) (norm_sum_le (range n) (paired f)) 2).trans ?_
  simp_rw [paired_norm]
  refine e.trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun i _ ↦ cost_pos _ i)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ cost_pos _ i)))
  · simpa only [show (2:ℝ)^2=4 by norm_num] using disk_multiply pray_analyticOnNhd
      (by norm_num : (0:ℝ)<2) (fun _ a ↦ upper a) h n
  exact derivative_sum.summable.sum_le_tsum _ (fun i _ ↦ cost_pos _ i)

public theorem paired_limit (h : AnalyticAt ℂ f 0)
    (u : ∀ n, ∑ i ∈ range n, diskCost f i ≤ R)
    (v : HasSum (paired f) z) : ‖z‖^2 ≤ 4*R*dirichlet := by
  have b : 0 ≤ dirichlet := tsum_nonneg (cost_pos _)
  exact le_of_tendsto (v.tendsto_sum_nat.norm.pow 2) (Eventually.of_forall fun n ↦
    (bound h n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (u n) (by norm_num)) b))
end Symbol
end
end MandelbrotArea.Faber
