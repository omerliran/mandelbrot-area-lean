module

public import MandelbrotArea.PushExitFind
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
# Failed coverage forces small escaping area on every sufficiently late isolated return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

@[expose] public def exitRadius (B : ℝ) (n : ℕ) := B^2 / (4*((n:ℝ)+1)^4)

@[expose] public def signal (B : ℝ) (c : ℂ) (n m : ℕ) :=
  512*π*m*B^2*Real.sqrt (‖critical n c‖/B)

public lemma exitRadius_pos (p : 0 < B) (n : ℕ) : 0 < exitRadius B n := by
  unfold exitRadius;positivity

public lemma exitRadius_mul (B : ℝ) (n : ℕ) :
    4*exitRadius B n*((n:ℝ)+1)^4 = B^2 := by
  unfold exitRadius;field_simp

public lemma from_signal (s : InfiniteReturns c) (l : 0 < n) (p : 0 < B)
    (u : clearance c n B) (k : 2*‖critical n c‖ ≤ B) (a : 0 < m)
    (v : signal B c n m ≤ exitArea c m (exitRadius B n)) :
    ∃ G : ↑components, period G = n+1 ∧ score c G ≤ (288*‖dyn c (n+1)‖)^2 := by
  have d := exitRadius_pos p n
  have e := (mul_le_mul_of_nonneg_left (no_short s n).mass
    (by positivity : 0 ≤ 4*exitRadius B n)).trans_eq (exitRadius_mul B n)
  apply exit_find s l u p d e a k
  apply le_trans _ v
  unfold signal
  linarith only [mul_le_mul_of_nonneg_right e
    (by positivity : 0 ≤ π*m*Real.sqrt (‖critical n c‖/B))]

public theorem exit_coverage (s : InfiniteReturns c) (p : 0 < L)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ L ∧ ∃ B, 0 < B ∧
      clearance c n B ∧ 2*‖critical n c‖ ≤ B ∧
      ∃ m : ℕ, 0 < m ∧ signal B c n m ≤ exitArea c m (exitRadius B n)) : Ample c := by
  apply score_sequence p
  apply (h.and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨⟨y,B,b,u,k,m,a,t⟩,l⟩
  exact ⟨y,from_signal s l b u k a t⟩

public theorem exit_obstruction (s : InfiniteReturns c) (p : 0 < L) (f : ¬ Ample c) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ L → ∀ B, 0 < B →
      clearance c n B → 2*‖critical n c‖ ≤ B → ∀ m : ℕ, 0 < m →
        exitArea c m (exitRadius B n) < signal B c n m := by
  have e := not_frequently.mp (fun h ↦ f (exit_coverage s p h))
  filter_upwards [e] with n d l B y u k m a
  exact lt_of_not_ge fun t ↦ d ⟨l,B,y,u,k,m,a,t⟩

end
end MandelbrotArea.Periods.Pushforward
