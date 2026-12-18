module

public import MandelbrotArea.PushLayerFind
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
# A polynomial recurrence test for the coverage inequality
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Layer

/-- Only the period, the return distance, and earlier distances enter this test. -/
@[expose] public def Plunge (c : ℂ) (n : ℕ) :=
  ∃ B, 0 < B ∧ clearance c n B ∧
    2^66*((n:ℝ)+1)^20*‖critical n c‖ ≤ B^5

public theorem Plunge.find (h : Plunge c n) (s : InfiniteReturns c) (l : 0 < n) :
    ∃ G : ↑components, period G = n+1 ∧ score c G ≤ (288*‖dyn c (n+1)‖)^2 := by
  obtain ⟨B,p,u,t⟩ := h
  apply Layer.find s l u p (no_short s n).mass
  unfold Budget
  apply le_trans _ t
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ 2^66*((n:ℝ)+1)^4 * (((n:ℝ)+1)^4)^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by simp) _) (by positivity)) (by positivity)
    _ = _ := by ring

public theorem coverage (s : InfiniteReturns c) (p : 0 < L)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ L ∧ Plunge c n) : Ample c := by
  apply score_sequence p
  exact (h.and_eventually (eventually_gt_atTop 0)).mono fun _ v ↦
    ⟨v.1.1,v.1.2.find s v.2⟩

public theorem obstruction (s : InfiniteReturns c) (p : 0 < L) (f : ¬ Ample c) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ L → ∀ B, 0 < B →
      clearance c n B → B^5 < 2^66*((n:ℝ)+1)^20*‖critical n c‖ := by
  have h := not_frequently.mp (fun h ↦ f (coverage s p h))
  filter_upwards [h] with n d l B b u
  exact lt_of_not_ge fun t ↦ d ⟨l,B,b,u,t⟩

end Layer

end
end MandelbrotArea.Periods.Pushforward
