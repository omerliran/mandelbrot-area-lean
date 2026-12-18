module

public import MandelbrotArea.PushLayerCost
import Mathlib.Analysis.Complex.Schwarz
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
# Locating a center without a signed transversality or escaping set hypothesis
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Layer

public lemma expanding (s : InfiniteReturns c) (u : clearance c n B)
    (j : 2*‖critical n c‖ ≤ B) (b : 896*A*‖critical n c‖ ≤ B^2)
    (p : 0 ≤ A) :
    56*A ≤ ‖dyn c n‖ * B^2 := by
  have f := gap_floor s (fun i y ↦
    (show ‖critical n c‖ ≤ B/2 by linarith).trans (gap_clear u j i y))
  rw [invDyn,norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr (s.nonzero n))] at f
  linarith only [mul_le_mul_of_nonneg_right f p,
    mul_le_mul_of_nonneg_left b (norm_nonneg (dyn c n))]

public theorem locate (s : InfiniteReturns c) (l : 0 < n)
    (u : clearance c n B) (p : 0 < B) (w : weights c n ≤ A) (j : 0 < m)
    (e : 56*A ≤ ‖dyn c m‖ * B^2) (h : Budget B A ‖critical n c‖ m) :
    ∃ G : ↑components, period G = n+1 ∧ score c G ≤ (288*‖dyn c (n+1)‖)^2 := by
  have a := s.exceptional_mem.1
  have b : B ≤ 2 := (u 0 l).trans (critical_bound a 0)
  have v := (weights_one c n).trans w
  have y : 0 < A := zero_lt_one.trans_le v
  have k := (h.small j v p b (norm_nonneg _)).2
  let R := B^2/(4*A)
  have z : 0 < R := by unfold R;positivity
  have d : R ≤ 1 := by
    rw [show R = _ from rfl,div_le_iff₀ (by positivity)]
    nlinarith
  have i : 4*R*A = B^2 := by unfold R;field_simp
  have g : 14 ≤ ‖dyn c m‖ * R := by
    apply le_of_mul_le_mul_right _ y
    rw [← i] at e
    linarith only [e]
  have t := h.transfer j p (norm_nonneg _) z i (lower a z.le d g)
  apply exit_find s l u p z ((mul_le_mul_of_nonneg_left w (by positivity)).trans_eq i) j k
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (by positivity))
    (by positivity)).trans t

public theorem find (s : InfiniteReturns c) (l : 0 < n) (u : clearance c n B)
    (p : 0 < B) (w : weights c n ≤ A) (h : Budget B A ‖critical n c‖ n) :
    ∃ G : ↑components, period G = n+1 ∧ score c G ≤ (288*‖dyn c (n+1)‖)^2 := by
  have b := (u 0 l).trans (critical_bound s.exceptional_mem.1 0)
  have v := (weights_one c n).trans w
  obtain ⟨d,k⟩ := h.small l v p b (norm_nonneg _)
  exact locate s l u p w l (expanding s u k d (zero_le_one.trans v)) h

end Layer

end
end MandelbrotArea.Periods.Pushforward
