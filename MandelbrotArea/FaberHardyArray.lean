module

public import MandelbrotArea.FaberHardyMass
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
# The untruncated shifted orthogonality identity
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

public lemma entry_bound (k l i : ℕ) :
    ‖entry k l i‖ ≤ (2*(k:ℝ)+1)*‖entry l k i‖ := by
  have t := congrArg norm (coeff_transpose l k i)
  have h (m : ℕ) : ‖2*(m:ℂ)+1‖ = 2*(m:ℝ)+1 := by
    rw [← Complex.norm_of_nonneg (show (0:ℝ) ≤ 2*m+1 by positivity)]
    push_cast
    rfl
  rw [norm_mul,norm_mul,h,h] at t
  rw [t]
  exact le_mul_of_one_le_left (_root_.norm_nonneg _) (by simp)

public lemma cell_bound (j k l i q : ℕ) :
    ‖entry k l (i+q) * conj (entry j k i)‖ ≤ cell j k i + cell l k (i+q) := by
  rw [norm_mul,RCLike.norm_conj,cell,cell,← mul_add]
  apply (mul_le_mul_of_nonneg_right (entry_bound k l _) (_root_.norm_nonneg _)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [sq_nonneg (‖entry j k i‖-‖entry l k (i+q)‖),sq_nonneg ‖entry j k i‖,
    sq_nonneg ‖entry l k (i+q)‖]

public theorem array (j l q : ℕ) :
    HasSum (fun w : ℕ × ℕ ↦ entry w.1 l (w.2+q) * conj (entry j w.1 w.2))
      (if l=j ∧ q=0 then (1:ℂ) else 0) := by
  let f (w : ℕ × ℕ) := entry w.1 l (w.2+q) * conj (entry j w.1 w.2)
  have t : Injective (fun w : ℕ × ℕ ↦ (w.1,w.2+q)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp only [Prod.mk.injEq,add_left_inj]
    exact id
  have s : Summable f := ((row_summable j).add ((row_summable l).comp_injective t)).of_norm_bounded
    fun w ↦ cell_bound j w.1 l w.2 q
  exact s.hasSum_iff.mpr (s.tsum_prod.trans (mixed j l q).tsum_eq)
end Hardy
end
end MandelbrotArea.Faber
