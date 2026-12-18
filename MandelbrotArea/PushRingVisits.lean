module

public import MandelbrotArea.PushRingCoverage
public import MandelbrotArea.PushSlices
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
# A lower estimate in terms of the number of visits
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

variable {τ N : ℕ}

public theorem visits (s : InfiniteReturns c) (l : 0 < n) (q : 0 < m)
    (u : clearance c n B) (p : 0 < B) (y : 0 < k)
    (d : 48*(k:ℝ)^3 ≤ ‖dyn c m‖ * B^2) (b : 2 * weights c n ≤ (2:ℝ)^k)
    (a : Spaced c (ball c (B^2/4)) τ) (t : m ≤ N * τ) :
    B^2 ≤ 2^30*(k:ℝ)^4*m*N*error c n := by
  have o : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at t;omega
  rw [mul_assoc _ (N:ℝ) (error c n)]
  apply signal_local s l q u p y d b (mul_pos (Nat.cast_pos.mpr o) (error_pos s _))
  have j : ‖c‖ ≤ 2 := critical_bound s.exceptional_mem.1 0
  have v := chain s.nonzero n
  apply (visit_loss j v.transfer (poles_integrable _ _ _ _) (pushed_integrable _ _ _ _)
    measurableSet_ball a t).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (v.defect rfl) (Nat.cast_nonneg _)

public theorem visits_center (s : InfiniteReturns c) (l : 0 < n) (q : 0 < m)
    (u : clearance c n B) (p : 0 < B) (y : 0 < k)
    (d : 48*(k:ℝ)^3 ≤ ‖dyn c m‖ * B^2) (b : 2 * weights c n ≤ (2:ℝ)^k)
    (a : Spaced c (ball c (B^2/4)) τ) (t : m ≤ N * τ)
    (g : 2^74*(k:ℝ)^8*(m:ℝ)^2*(N:ℝ)^2*(weights c n)^2*‖critical n c‖ ≤ B^5) :
    ∃ G : ↑components, period G = n+1 ∧ score c G ≤ (288*‖dyn c (n+1)‖)^2 := by
  have o : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at t;omega
  have j : 1 ≤ weights c n := weights_one _ _
  have v : 1 ≤ (k:ℝ)^8*(m:ℝ)^2*(N:ℝ)^2*(weights c n)^2 := by
    repeat' first | apply one_le_mul_of_one_le_of_one_le | apply one_le_pow₀
    all_goals first | exact j | exact_mod_cast y | exact_mod_cast q | exact_mod_cast o
  have w := (u 0 l).trans (critical_bound s.exceptional_mem.1 0)
  have h : 2*‖critical n c‖ ≤ B := by
    linarith only [g,mul_le_mul_of_nonneg_right v (norm_nonneg (critical n c)),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le w 4) p.le,norm_nonneg (critical n c)]
  have y' : 2^37*(k:ℝ)^4*m*N*weights c n*Real.sqrt (‖critical n c‖/B) ≤ B^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ p]
    linarith only [g]
  have q' : 128 * weights c n * Real.sqrt (‖critical n c‖/B) ≤ error c n := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)^4*m*N)
    linarith only [visits s l q u p y d b a t,y']
  have f := deep_of_gain s p (absorb_terminal s l u p h q')
  obtain ⟨_,_,_,_,r,j⟩ := gap_charts (half_pos p) (gap_clear u h)
  obtain ⟨G,m,_,e⟩ := r.deep_center (j.symm ▸ f) (s.no_center n)
  exact ⟨G,m,e⟩

end Rings

end
end MandelbrotArea.Periods.Pushforward
