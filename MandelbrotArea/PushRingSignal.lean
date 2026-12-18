module

public import MandelbrotArea.PushRingEstimate
public import MandelbrotArea.PushLayerFind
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
# Logarithmic weight dependence in the lower bound for a signed response
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

public theorem signal_local (s : InfiniteReturns c) (l : 0 < n) (q : 0 < m)
    (u : clearance c n B) (p : 0 < B) (y : 0 < k)
    (d : 48*(k:ℝ)^3 ≤ ‖dyn c m‖ * B^2) (b : 2 * weights c n ≤ (2:ℝ)^k)
    (yA : 0 < A) (aA : (∫ z in ball c (B^2/4) ∩ gone c m, ‖transform c n z‖) ≤ 8*π*A) :
    B^2 ≤ 2^30*(k:ℝ)^4*(m:ℝ)*A := by
  let r := B^2/(8*(k:ℝ)^3)
  have a : 0 < r := by unfold r;positivity
  have v : 8*(k:ℝ)^3*r = B^2 := by unfold r;field_simp
  have e : 6 ≤ ‖dyn c m‖*r := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)^3 by positivity)
    rw [← v] at d
    linarith only [d]
  rw [show B^2/4 = 2*(k:ℝ)^3*r by linarith only [v]] at aA
  have h := estimate_local s l q u p a e y v.le b yA aA
  linarith only [v,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k:ℝ)^3)]

public theorem signal (s : InfiniteReturns c) (l : 0 < n) (q : 0 < m)
    (u : clearance c n B) (p : 0 < B) (y : 0 < k)
    (d : 48*(k:ℝ)^3 ≤ ‖dyn c m‖ * B^2) (b : 2 * weights c n ≤ (2:ℝ)^k) :
    B^2 ≤ 2^30*(k:ℝ)^4*(m:ℝ)^2*error c n := by
  rw [show 2^30*(k:ℝ)^4*(m:ℝ)^2*error c n = 2^30*(k:ℝ)^4*m*(m*error c n) by ring]
  exact signal_local s l q u p y d b (mul_pos (by positivity) (error_pos s n))
    (sample_integral s m n _)

public lemma signed_response (s : InfiniteReturns c) (l : 0 < n) (q : 0 < m)
    (u : clearance c n B) (p : 0 < B) (y : 0 < k)
    (d : 48*(k:ℝ)^3 ≤ ‖dyn c m‖ * B^2) (b : 2 * weights c n ≤ (2:ℝ)^k)
    (t : 2^35*(k:ℝ)^4*(m:ℝ)^2*‖critical n c‖ ≤ B^2)
    (h : 2*‖critical n c‖ ≤ B) :
    B^2 ≤ 2^31*(k:ℝ)^4*(m:ℝ)^2*‖signed n (invDyn c)‖ := by
  have f := gap_floor s (fun i w ↦
    (show ‖critical n c‖ ≤ B/2 by linarith).trans (gap_clear u h i w))
  have e := signal s l q u p y d b
  unfold error at e
  linarith only [e,t,mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (k:ℝ)^4*(m:ℝ)^2)]

public lemma strength (s : InfiniteReturns c) (l : 0 < n) (u : clearance c n B) (p : 0 < B)
    (y : 0 < k) (t : 2^35*(k:ℝ)^4*(n:ℝ)^2*‖critical n c‖ ≤ B^2) :
    2*‖critical n c‖ ≤ B ∧ 48*(k:ℝ)^3 ≤ ‖dyn c n‖ * B^2 := by
  have v := (u 0 l).trans (critical_bound s.exceptional_mem.1 0)
  have j : 1 ≤ (k:ℝ)^3 := one_le_pow₀ (by exact_mod_cast y)
  have w : 1 ≤ k*(n:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast y) (one_le_pow₀ (by exact_mod_cast l))
  have b : 896*(k:ℝ)^3*‖critical n c‖ ≤ B^2 := by
    linarith only [mul_le_mul_of_nonneg_right w (show 0 ≤ (k:ℝ)^3*‖critical n c‖ by positivity),
      t,show 0 ≤ (k:ℝ)^3*‖critical n c‖ by positivity]
  have h : 2*‖critical n c‖ ≤ B := by
    linarith only [b,mul_le_mul_of_nonneg_right j (norm_nonneg (critical n c)),
      mul_le_mul_of_nonneg_right v p.le,norm_nonneg (critical n c)]
  exact ⟨h,by linarith only [j,Layer.expanding s u h b (by positivity)]⟩

end Rings

end
end MandelbrotArea.Periods.Pushforward
