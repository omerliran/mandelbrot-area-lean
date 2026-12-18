module

public import MandelbrotArea.PushLayerArea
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
# Accumulating disjoint escape disks up to a finite time
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Layer

private lemma advance {x y : ℝ} (m : ℕ) (ha : 0 ≤ A)
    (h : x^2 ≤ (m:ℝ)*A) (b : A+y^2 ≤ B) :
    (x+y)^2 ≤ ((m:ℝ)+1)*B := by
  rcases m.eq_zero_or_pos with rfl|p
  · simp at h ⊢
    have hx : x = 0 := by nlinarith
    rw [hx,zero_add]
    linarith
  clear ha
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ))
  linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ (m:ℝ)*((m:ℝ)+1) by positivity),
    mul_le_mul_of_nonneg_left h (show 0 ≤ (m:ℝ)+1 by positivity),
    sq_nonneg (x-(m:ℝ)*y)]

public theorem ledger (a₀ : ‖x‖ ≤ 3) (j : ‖c‖ ≤ 2) (k : m ≤ n) (p : 0 ≤ R) (a : R ≤ 1) :
    ∃ t, 0 ≤ t ∧ t ≤ R ∧ BoundedAt c x m t ∧
      (R-t)^2 ≤ (m:ℝ)*spent c x n R t := by
  induction m with
  | zero =>
    refine ⟨R,p,le_rfl,?_,by simp⟩
    intro z h
    rw [iterate_zero_apply,← dist_zero_right]
    exact (dist_triangle _ x _).trans (by rw [dist_zero_right];linarith [mem_ball.mp h])
  | succ m ih =>
    obtain ⟨t,q,l,b,v⟩ := ih (Nat.le_of_succ_le k)
    obtain ⟨r,u,e,d,w⟩ := step a₀ j k a l q b
    refine ⟨r,u,e.trans l,d,?_⟩
    rw [show R-r = R-t+(t-r) by ring,Nat.cast_succ]
    exact advance m (spent_pos _ _ _ _ _) v w

public lemma spent_le (c x : ℂ) (n : ℕ) (R t : ℝ) :
    spent c x n R t ≤ (512^2/π)*volume.real (ball x R ∩ gone c n) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact measureReal_mono (show region c x n R t ⊆ ball x R ∩ gone c n from
    fun _ h ↦ ⟨h.1.1,h.2⟩) (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)

end Layer

end
end MandelbrotArea.Periods.Pushforward
