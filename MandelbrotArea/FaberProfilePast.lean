module

public import MandelbrotArea.FaberProfileOverlap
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
/-!
# An error bound on an entire square of the coefficient table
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
namespace Profile
open Periods.RadialSum.TracePair.Rotation
open Real (circleAverage)

variable {B F W : ℂ → ℂ} {L p q : ℕ} {Y : ℕ → ℝ}

open Periods.Susceptibility (atOrigin origin_one origin_mul origin_scale)

variable {K : ℕ} {ξ ζ : ℕ × ℕ} {U V : ℕ × ℕ → ℝ}

public lemma small_bound (h : K*K ≤ shift n) : K ≤ shift n := by
  cases K with
  | zero => omega
  | succ K => exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos K)).trans h

public lemma prior_bound (h : K*K ≤ shift n) (a : ξ ∈ box K) :
    prior n ξ ≤ 2 * ∑ i ∈ range ξ.1, target (source n ⟨ξ,i⟩) := by
  obtain ⟨p,q⟩ := mem_box.mp a
  have v : weight ξ ≤ 2*K := by
    unfold weight
    exact_mod_cast (show ξ.1+1+ξ.2 ≤ 2*K by omega)
  apply (mul_le_mul_of_nonneg_left (leak_point n ξ.1 ξ.2) (weight_nonneg ξ)).trans
  rw [← mul_assoc,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i e ↦ ?_
  have l : shift n ≤ (source n ⟨ξ,i⟩).2 :=
    far (K:=K) (past_mem.mpr ⟨⟨p,q⟩,Finset.mem_range.mp e⟩)
  rw [target,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (mul_le_mul v (show (ξ.1:ℝ) ≤ K by exact_mod_cast p.le)
    (by positivity) (by positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  exact (show (K:ℝ)*K ≤ (source n ⟨ξ,i⟩).2 by exact_mod_cast h.trans l).trans
    (le_add_of_nonneg_left (by positivity))

public theorem prior_total (h : K*K ≤ shift n) :
    ∑ x ∈ box K, prior n x ≤
      2*((∑' x, target x)-∑ x ∈ box K, target x) := by
  have e := small_bound h
  have w := target_summable.sum_le_tsum (box K ∪ (past K).image (source n))
    fun x _ ↦ target_nonneg x
  rw [Finset.sum_union (outside e),Finset.sum_image (separates e),past,Finset.sum_sigma] at w
  apply le_trans (Finset.sum_le_sum fun x a ↦ prior_bound h a)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr w) zero_le_two
end Profile
end
end MandelbrotArea.Faber
