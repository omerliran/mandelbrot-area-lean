module

public import MandelbrotArea.CriticalTest
public import MandelbrotArea.ClearCore
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Coverage and an obstruction in terms of signed partial sums
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n i j k l q : ℕ} {R r B δ L C A t : ℝ}
  {I J : Finset ℕ}

open Expansion Julia Envelope Recurrence Rigidity.Moving

/-- The size and cancellation assumptions in the parameter estimate. -/
@[expose] public def FourthTest (c : ℂ) (n : ℕ) (B : ℝ) :=
  0 < B ∧ clearance c n B ∧ 2*‖critical n c‖ ≤ B ∧ signedSum c n ≠ 0 ∧
  12800 * ‖critical n c‖^2 * logWidth B * fourth c n < B^2

public theorem FourthTest.pass (h : FourthTest c n B) (s : InfiniteReturns c) :
    Return.Pass c n :=
  fourth_test s h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

public theorem fourth_coverage (s : InfiniteReturns c) (p : 0 < C)
    (h : ∃ᶠ n : ℕ in atTop, ‖dyn c (n+1)‖ ≤ C ∧ ∃ B, FourthTest c n B) :
    Ample c := by
  apply Return.from_returns p
  apply h.mono
  rintro n ⟨v,_,t⟩
  exact ⟨t.pass s,v⟩

public theorem core_coverage (s : InfiniteReturns c)
    (h : ∃ᶠ n : ℕ in atTop, (∃ A K, Clear.Core c n A K) ∧ ∃ B, FourthTest c n B) :
    Ample c := by
  apply fourth_coverage s (show (0:ℝ) < 16 by norm_num)
  apply h.mono
  rintro n ⟨⟨_,_,t⟩,v⟩
  exact ⟨t.multiplier,v⟩

/-- At a parameter outside the coverage set this holds for all large
returns with bounded derivative and all possible choices of B. -/
public theorem obstruction (s : InfiniteReturns c) (d : ¬Ample c) (p : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n+1)‖ ≤ C → ∀ B, 0 < B →
      clearance c n B → 2*‖critical n c‖ ≤ B →
      signedSum c n = 0 ∨ B^2 ≤ 12800 * ‖critical n c‖^2 * logWidth B * fourth c n := by
  have m := not_frequently.mp fun z ↦ d (fourth_coverage s p z)
  filter_upwards [m] with n v t B a b e
  exact or_iff_not_imp_left.mpr fun k ↦ le_of_not_gt fun w ↦ v ⟨t,B,a,b,e,k,w⟩

end
end MandelbrotArea.Periods.Renorm.Visits
