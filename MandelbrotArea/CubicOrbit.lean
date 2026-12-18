module

public import MandelbrotArea.CubicBalance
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
# A polynomial lower bound along the orbit of the critical value

Until an attracting period is reached, the dynamical derivative cannot
drop below the reciprocal cube of the elapsed time plus one. The two
comparison indices are closest visits on different prefixes of the orbit.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

public lemma first_drop (s : NoShort c n) (u : 0 < n)
    (a : ∀ i < n, 1 ≤ ((i:ℝ)+1)^3 * ‖dyn c i‖)
    (h : ((n:ℝ)+1)^3 * ‖dyn c n‖ < 1) : False := by
  obtain ⟨k,y⟩ := nearest c n u
  have l := y.1
  let r := dist (critical k c) (critical n c)
  have d : 0 < r := by
    apply dist_pos.mpr
    intro e
    have b := mul_le_mul (pow_le_pow_left₀ (by positivity)
      (show (k:ℝ)+1 ≤ n+1 by exact_mod_cast Nat.add_le_add_right l.le 1) 3)
      (equal_segment s l e) (norm_nonneg _) (by positivity)
    exact h.not_ge ((a k l).trans b)
  have v : r * ‖dyn c k‖ ≤ 8*r * ‖dyn c n‖ := by
    have t := segment_bound s l d (fun j w ↦ y.2 _ (by omega)) one_pos le_rfl
    change 1 * r * _ ≤ (1+1)^2 * (r+1*r) * _ at t
    linarith only [t]
  let b := ((n-k:ℕ):ℝ) / ((n:ℝ)+1)
  have p : 0 < b := div_pos (by exact_mod_cast Nat.sub_pos_of_lt l) (by positivity)
  have eq : ((k:ℝ)+1)/((n:ℝ)+1) = 1-b := by
    unfold b
    rw [Nat.cast_sub l.le]
    field_simp
    ring
  have j := earlier_strict (norm_nonneg _) (by positivity) (by positivity) (a k l) h d v
  rw [eq] at j
  have t : b ≤ 1/2 := by
    by_contra! g
    have f : 0 < 1-b := by rw [← eq]; positivity
    linarith only [j,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ f.le (show 1-b ≤ 1/2 by linarith) 3) d.le]
  obtain ⟨i,z⟩ := nearest c n (Nat.sub_pos_of_lt l)
  have w := z.1
  have o : i < n := w.trans_le (Nat.sub_le _ _)
  let R := dist (critical i c) (critical n c)
  have e : 0 < R := d.trans_le (y.2 _ o)
  have m : 1 ≤ ((n-k:ℕ):ℝ)^3 * ‖dyn c i‖ := (a i o).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.succ_le_of_lt w) 3) (norm_nonneg _))
  have f : r * ‖dyn c i‖ ≤ 4*(R+r) * ‖dyn c n‖ := by
    have g := segment_bound s o d (fun j w ↦ y.2 _ (by omega)) one_pos le_rfl
    change 1 * r * _ ≤ (1+1)^2 * (R+1*r) * _ at g
    linarith only [g]
  have g := earlier_strict (norm_nonneg _) (by positivity) (by positivity) m h d f
  have x := segment_bound s l e z.2 p (by linarith)
  have q := earlier_strict (norm_nonneg _) (by positivity) (by positivity)
    (a k l) h (mul_pos p e) x
  rw [eq] at q
  exact cubic_conflict p t e.le g q

public theorem cubic (s : NoShort c n) :
    1 ≤ ((n:ℝ)+1)^3 * ‖dyn c n‖ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl|u
    · simp [dyn,orbit]
    exact le_of_not_gt (first_drop s u (fun i l ↦ ih i l (s.weaken l.le)))

public theorem cubic_return (s : InfiniteReturns c) (n : ℕ) :
    ‖(dyn c n)⁻¹‖ ≤ ((n:ℝ)+1)^3 := by
  rw [norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr (s.nonzero n))]
  exact cubic (no_short s _)

end
end MandelbrotArea.Periods.Renorm.Visits
