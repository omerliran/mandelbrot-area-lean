module

public import MandelbrotArea.OptimalSegment
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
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
# An improved universal lower bound for the derivative at the critical value
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Optimal

open Real
variable {x y t b u v s r R : ℝ} {c : ℂ} {n i j m : ℕ}

open Expansion Julia Envelope Recurrence

public lemma first (s : NoShort c n) (p : 0 < n)
    (a : ∀ i < n, 1 ≤ ((i:ℝ)+1)^exponent * ‖dyn c i‖)
    (d : ((n:ℝ)+1)^exponent * ‖dyn c n‖ < 1) : False := by
  obtain ⟨j,v⟩ := nearest c n p
  have t := v.1
  let r := dist (critical j c) (critical n c)
  have k : 0 < r := by
    apply dist_pos.mpr
    intro e
    have y : (j:ℝ)+1 ≤ n+1 := by exact_mod_cast Nat.add_le_add_right t.le 1
    exact d.not_ge ((a _ t).trans (mul_le_mul
      (Real.rpow_le_rpow (by positivity) y exponent_pos.le) (equal_segment s t e)
      (norm_nonneg _) (by positivity)))
  obtain ⟨i,w⟩ := nearest c n (Nat.sub_pos_of_lt t)
  have u := w.1.trans_le (Nat.sub_le _ _)
  let R := dist (critical i c) (critical n c)
  have b : 0 < R := k.trans_le (v.2 i u)
  have e := charge s u k (fun l h ↦ v.2 l (h.trans_le (Nat.sub_le _ _))) (a i u) d
  have f := charge s t b w.2 (a j t) d
  have l : (i:ℝ)+1 + (j+1) ≤ n+1 := by
    exact_mod_cast (show i+1+(j+1) ≤ n+1 by have := w.1;omega)
  have m := mul_le_mul_of_nonneg_right l (add_pos
    (rpow_pos_of_pos k share) (rpow_pos_of_pos b share)).le
  unfold r R at *
  linarith only [e,f,m]

/-- No cycle of period through n attracts. No recurrence or
renormalizability hypothesis is required. -/
public theorem bound (s : NoShort c n) :
    1 ≤ ((n:ℝ)+1)^exponent * ‖dyn c n‖ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl|u
    · simp [dyn,orbit]
    exact le_of_not_gt (first s u (fun i l ↦ ih i l (s.weaken l.le)))

public theorem inverse (s : NoShort c n) :
    ‖(dyn c n)⁻¹‖ ≤ ((n:ℝ)+1)^exponent := by
  have w := bound s
  have q : 0 < ‖dyn c n‖ := pos_of_mul_pos_right (zero_lt_one.trans_le w) (by positivity)
  rw [norm_inv,← one_div,div_le_iff₀ q]
  exact w

public theorem returns (h : InfiniteReturns c) (n : ℕ) :
    ‖(dyn c n)⁻¹‖ ≤ ((n:ℝ)+1)^exponent :=
  inverse (no_short h _)

end Optimal

end
end MandelbrotArea.Periods.Renorm.Visits
