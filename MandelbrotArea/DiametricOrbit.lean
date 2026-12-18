module

public import MandelbrotArea.DiametricComparison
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
# A real derivative bound of exponent 28/13
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Diametric

open Real Doubling RealBounds Expansion
variable {x y t b a c d u v s r R L U A B : ℝ} {z w D : ℂ} {n q i j m : ℕ} {f g : ℂ → ℂ}

open Recurrence

public lemma first (s : NoShort c n) (p : 0 < n)
    (a : ∀ i < n, 1 ≤ ((i:ℝ)+1)^28 * ‖dyn c i‖^13)
    (d : ((n:ℝ)+1)^28 * ‖dyn c n‖^13 < 1) : False := by
  obtain ⟨j,v⟩ := nearest c n p
  have t := v.1
  let r := dist (critical j c) (critical n c)
  have k : 0 < r := by
    apply dist_pos.mpr
    intro e
    have y : (j:ℝ)+1 ≤ n+1 := by exact_mod_cast Nat.add_le_add_right t.le 1
    exact d.not_ge ((a _ t).trans (mul_le_mul
      (pow_le_pow_left₀ (by positivity) y 28)
      (pow_le_pow_left₀ (norm_nonneg _) (equal_segment s t e) 13)
      (by positivity) (by positivity)))
  obtain ⟨i,w⟩ := nearest c n (Nat.sub_pos_of_lt t)
  have u := w.1.trans_le (Nat.sub_le _ _)
  let R := dist (critical i c) (critical n c)
  have b : 0 < R := k.trans_le (v.2 i u)
  let x := √(r/R)
  have g : 0 < x := Real.sqrt_pos.mpr (div_pos k b)
  have z : r = R*x^2 := by
    unfold x
    rw [Real.sq_sqrt (div_pos k b).le,mul_div_cancel₀ _ b.ne']
  have m : x ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one b).mpr (v.2 i u))
  have f := near_visit s t g m b z w.2
  have y := far_visit s u g b rfl (fun l h ↦ z ▸ v.2 l (h.trans_le (Nat.sub_le _ _)))
  have sp := split_pos g
  have e : 0 < 1+split x := by positivity
  have o := growth (by positivity) (by positivity) (norm_nonneg _) (norm_nonneg _)
    (a _ t) d f (v:=1) one_pos e (by rw [one_pow,mul_one];exact near g.le)
  have h := growth (by positivity) (by positivity) (norm_nonneg _) (norm_nonneg _)
    (a _ u) d y sp e (far g m)
  have l : (i:ℝ)+1 + ((j:ℝ)+1) ≤ n+1 := by
    exact_mod_cast (show i+1+(j+1) ≤ n+1 by have := w.1;omega)
  linarith only [o,h,mul_le_mul_of_nonneg_right l e.le]

public theorem integer_bound (s : NoShort c n) :
    1 ≤ ((n:ℝ)+1)^28 * ‖dyn c n‖^13 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl|u
    · simp [dyn,orbit]
    exact le_of_not_gt (first s u (fun i l ↦ ih i l (s.weaken l.le)))

public theorem bound (s : NoShort c n) :
    1 ≤ ((n:ℝ)+1)^(28/13:ℝ) * ‖dyn c n‖ := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (13:ℕ) ≠ 0)).mp
  rw [one_pow,mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (28/13:ℝ)*(↑(13:ℕ)) = ↑(28:ℕ) by norm_num,Real.rpow_natCast]
  exact integer_bound s

public theorem inverse (s : NoShort c n) :
    ‖(dyn c n)⁻¹‖ ≤ ((n:ℝ)+1)^(28/13:ℝ) := by
  have w := bound s
  have q : 0 < ‖dyn c n‖ := pos_of_mul_pos_right (zero_lt_one.trans_le w) (by positivity)
  rw [norm_inv,← one_div,div_le_iff₀ q]
  exact w

public theorem returns (h : InfiniteReturns c) (n : ℕ) :
    ‖(dyn c n)⁻¹‖ ≤ ((n:ℝ)+1)^(28/13:ℝ) :=
  inverse (no_short h _)

end Diametric

end
end MandelbrotArea.Periods.Renorm.Visits
