module

public import MandelbrotArea.PushRingFactor
public import MandelbrotArea.PushRingIdentity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Uniform bounds for complex Lagrange coefficients by radial spacing
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

public lemma denom (l : i ∈ indices k) :
    2*(i:ℝ)^2 * (∏ j ∈ (indices k).erase i, (|(i:ℝ)-j| * (i+j:ℝ))) =
      fac (k-i) * fac (k+i) := by
  have v := Finset.prod_erase_mul (indices k) (fun j : ℕ ↦ ((i:ℝ)+j)) l
  rw [Finset.prod_mul_distrib,← fac_add k i]
  rw [← v]
  linear_combination 2 * i * (∏ j ∈ (indices k).erase i, ((i:ℝ)+j)) * diff_prod l

public lemma weighted (l : i ∈ indices k) (g : ℕ → ℝ)
    (a : ∀ j ∈ (indices k).erase i, 0 ≤ g j)
    (h : ∀ j ∈ (indices k).erase i, g j * (|(i:ℝ)-j| * (i+j:ℝ)) ≤ (j:ℝ)^2) :
    (∏ j ∈ (indices k).erase i, g j) ≤ 2 := by
  have t := Finset.prod_le_prod₀ (s:=(indices k).erase i)
    (fun j p ↦ mul_nonneg (a j p) (by positivity)) h
  rw [Finset.prod_mul_distrib] at t
  apply le_of_mul_le_mul_right _ (mul_pos (fac_pos (k-i)) (fac_pos (k+i)))
  apply le_trans _ (mul_le_mul_of_nonneg_left (convex (mem.mp l).2)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [← denom l]
  have e : fac k ^ 2 = (∏ j ∈ (indices k).erase i, (j:ℝ)^2) * (i:ℝ)^2 := by
    rw [Finset.prod_erase_mul _ _ l,Finset.prod_pow]
    rfl
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg (i:ℝ))]

public lemma coeff_bound {v : ℕ → ℂ} (l : i ∈ indices k)
    (h : ∀ j ∈ (indices k).erase i,
      dist (v j) c * (|(i:ℝ)-j| * (i+j:ℝ)) ≤ (j:ℝ)^2 * dist (v i) (v j)) :
    ‖coeff (indices k) v c i‖ ≤ 2 := by
  rw [coeff,norm_prod]
  apply weighted l _ (fun _ _ ↦ norm_nonneg _)
  intro j p
  rw [norm_div,← dist_eq_norm,← dist_eq_norm,dist_comm c (v j)]
  rcases dist_nonneg (x:=v i) (y:=v j) |>.eq_or_lt with e|e
  · rw [← e,div_zero,zero_mul]
    exact sq_nonneg _
  rw [div_mul_eq_mul_div,div_le_iff₀ e]
  exact h _ p

end Rings

end
end MandelbrotArea.Periods.Pushforward
