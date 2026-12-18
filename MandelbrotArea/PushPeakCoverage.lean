module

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
# Coverage from a finite dynamical separation test at unbounded periods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

@[expose] public def separatedReturn (c : ℂ) (n : ℕ) :=
  0 < n ∧ ∃ P A ε B, Peak c n P A ε ∧ ε*((n:ℝ)+1)^4 ≤ 1/2 ∧
    clearance c n B ∧ 2*expense A n * ‖critical n c‖ < B

public theorem separatedReturn.find (s : InfiniteReturns c) (h : separatedReturn c n) :
    ∃ G : ↑components, period G = n+1 ∧ score c G ≤ (288*‖dyn c (n+1)‖)^2 := by
  obtain ⟨l,P,A,ε,B,p,k,u,e⟩ := h
  have d : 1 ≤ expense A n := (show 1 ≤ 4096*A by linarith only [p.factor]).trans
    (expense_floor p.factor n)
  have v : 2*‖critical n c‖ ≤ B := by
    linarith only [e,mul_le_mul_of_nonneg_right d (norm_nonneg (critical n c))]
  exact p.find s l k (gap_clear u v) (by linarith only [e])

public theorem coverage (s : InfiniteReturns c) (d : 0 < L)
    (h : ∃ᶠ n in atTop, separatedReturn c n ∧ ‖dyn c (n+1)‖ ≤ L) : Ample c := by
  exact score_sequence d (h.mono fun _ j ↦ ⟨j.2,j.1.find s⟩)

public lemma obstruction (s : InfiniteReturns c) (d : 0 < L) (v : ¬ Ample c) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ L → ∀ P A ε B, Peak c n P A ε →
      ε*((n:ℝ)+1)^4 ≤ 1/2 → clearance c n B → B ≤ 2*expense A n*‖critical n c‖ := by
  have b := not_frequently.mp (fun h ↦ v (coverage s d h))
  filter_upwards [b,eventually_gt_atTop 0] with n u l k P A ε B p r t
  exact le_of_not_gt fun j ↦ u ⟨⟨l,P,A,ε,B,p,r,t,j⟩,k⟩

end
end MandelbrotArea.Periods.Pushforward
