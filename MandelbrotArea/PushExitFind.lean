module

public import MandelbrotArea.PushExitArea
public import MandelbrotArea.PushPeakFind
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
# A center from the area of the set escaping in at most m steps
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

public lemma absorb_terminal (s : InfiniteReturns c) (l : 0 < n) (u : clearance c n B)
    (p : 0 < B) (k : 2*‖critical n c‖ ≤ B)
    (g : 128 * weights c n * Real.sqrt (‖critical n c‖/B) ≤
      ‖signed n (invDyn c)‖+‖invDyn c n‖) :
    96 * weights c n * Real.sqrt (‖critical n c‖/B) ≤ ‖signed n (invDyn c)‖ := by
  have j := norm_pos_iff.mpr (s.no_center n)
  have b : B ≤ 2 := (u 0 l).trans (critical_bound s.exceptional_mem.1 0)
  have f := gap_floor s (fun i y ↦
    (show ‖critical n c‖ ≤ B/2 by linarith).trans (gap_clear u k i y))
  let x := Real.sqrt (‖critical n c‖/B)
  have y : 0 < x := Real.sqrt_pos.2 (by positivity)
  have z : x^2 * B = ‖critical n c‖ := by
    rw [show x = _ from rfl,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ p.ne']
  have d : x ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    apply le_of_mul_le_mul_right _ p
    rw [z];linarith
  have q : ‖critical n c‖ ≤ 2 * weights c n * x := by
    rw [← z]
    nlinarith only [mul_le_mul_of_nonneg_left b (sq_nonneg x),
      mul_le_mul_of_nonneg_right d y.le,mul_le_mul_of_nonneg_right (weights_one c n) y.le]
  change 96*weights c n*x ≤ _
  change 128 * weights c n * x ≤ _ at g
  linarith only [g,q,f]

public lemma exit_gain (s : InfiniteReturns c) (l : 0 < n) (u : clearance c n B)
    (p : 0 < B) (w : 0 < r) (e : 4*r*weights c n ≤ B^2) (a : 0 < m)
    (k : 2*‖critical n c‖ ≤ B)
    (v : 2048*π*r*m*weights c n * Real.sqrt (‖critical n c‖/B) ≤ exitArea c m r) :
    96 * weights c n * Real.sqrt (‖critical n c‖/B) ≤ ‖signed n (invDyn c)‖ := by
  apply absorb_terminal s l u p k
  have h := v.trans (exit_area s l u p w e m)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16*π*r*m)
  linarith only [h]

public lemma deep_of_gain (s : InfiniteReturns c) (p : 0 < B)
    (h : 96 * weights c n * Real.sqrt (‖critical n c‖/B) ≤ ‖signed n (invDyn c)‖) :
    Renorm.Deep c n (B/2) := by
  have j := norm_pos_iff.mpr (s.no_center n)
  have v := weights_pos c n
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) p.le
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_left_comm B, mul_div_cancel₀ _ p.ne'] at q
  rw [deep_iff (s.nonzero n)]
  change 4096*‖critical n c‖*weights c n^2 < B/2*‖signed n (invDyn c)‖^2
  linarith only [q,show 0 < ‖critical n c‖*weights c n^2 by positivity]

public theorem exit_find (s : InfiniteReturns c) (l : 0 < n) (u : clearance c n B)
    (p : 0 < B) (w : 0 < r) (e : 4*r*weights c n ≤ B^2) (a : 0 < m)
    (k : 2*‖critical n c‖ ≤ B)
    (v : 2048*π*r*m*weights c n * Real.sqrt (‖critical n c‖/B) ≤ exitArea c m r) :
    ∃ G : ↑components, period G = n+1 ∧ score c G ≤ (288*‖dyn c (n+1)‖)^2 := by
  have d := deep_of_gain s p (exit_gain s l u p w e a k v)
  obtain ⟨_,_,_,_,h,j⟩ := gap_charts (half_pos p) (gap_clear u k)
  obtain ⟨G,b,_,t⟩ := h.deep_center (j.symm ▸ d) (s.no_center n)
  exact ⟨G,b,t⟩

end
end MandelbrotArea.Periods.Pushforward
