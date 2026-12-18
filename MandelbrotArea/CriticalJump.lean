module

public import MandelbrotArea.CriticalNeighbor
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
The nearest earlier value when a return derivative is small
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

public lemma separated (s : InfiniteReturns c) (p : 0 < R)
    (f : ∀ i < n, R ≤ dist (critical i c) (critical n c)) :
    R ≤ 4*(‖critical n c‖ + R)^2*‖dyn c n‖ := by
  obtain ⟨g,t⟩ := Clear.lift p (fun i m ↦ by rw [← dist_eq_norm]; exact f i m)
  have l := congrArg norm t.slope
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le] at l
  by_contra! d
  have b : (‖critical n c‖ + R)^2 < ‖deriv g 0‖/4 := by
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn c n))
    linarith
  apply no_trap s.exceptional_mem.1 (Contraction.value_boundary s)
    (by positivity : 0 < (‖critical n c‖+R)^2) (Nat.succ_pos n)
  intro x m
  have k := koebe_quarter t.ana t.injective
  rw [t.mark] at k
  obtain ⟨z,l,rfl⟩ := k (closedBall_subset_ball b m)
  have u : ‖(quad c)^[n] (g z)‖ ≤ ‖critical n c‖+R := by
    rw [t.solves _ l,Clear.target]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact add_le_add_right (mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp l)).le _
  rw [mem_closedBall,dist_eq_norm,iterate_succ_apply',quad,add_sub_cancel_right,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) u 2

public lemma jump (h : InfiniteReturns c) (p : ‖dyn c (n+1)‖ < 1/8) :
    ∃ k, Near c n n k ∧ dist (critical k c) (critical n c) < ‖critical n c‖ ∧
      dist (critical k c) (critical n c) ≤ 8*‖critical n c‖*‖dyn c (n+1)‖ := by
  have t := norm_pos_iff.mpr (h.no_center n)
  have e : ‖dyn c (n+1)‖ = 2 * ‖critical n c‖ * ‖dyn c n‖ := by
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  have r : ∃ k < n, dist (critical k c) (critical n c) < ‖critical n c‖ := by
    by_contra! a
    have l := separated h t a
    rw [e] at p
    linarith only [l,mul_lt_mul_of_pos_left p t]
  obtain ⟨i,u,v⟩ := r
  obtain ⟨k,a⟩ := nearest c n (Nat.zero_le i |>.trans_lt u)
  have b := (a.2 _ u).trans_lt v
  refine ⟨k,a,b,?_⟩
  have y := separated h (dist_pos.mpr (different h a.1)) a.2
  rw [e]
  apply y.trans
  have w := pow_le_pow_left₀ (by positivity)
    (add_le_add_right b.le ‖critical n c‖) 2
  linarith only [mul_le_mul_of_nonneg_right w (norm_nonneg (dyn c n))]

public lemma jump_bounds (h : InfiniteReturns c) (p : ‖dyn c (n+1)‖ < 1/8) :
    ∃ k < n, ‖dyn c (k+1)‖ ≤ 16 * ‖dyn c (n+1)‖ ∧
      dist (critical k c) (critical n c) ≤ 8*‖critical n c‖*‖dyn c (n+1)‖ := by
  obtain ⟨k,b,t,u⟩ := jump h p
  refine ⟨k,b.1,?_,u⟩
  have m : ‖critical k c‖ ≤ 2 * ‖critical n c‖ := by
    rw [dist_eq_norm] at t
    linarith [norm_sub_norm_le (critical k c) (critical n c)]
  rw [dyn_succ,dyn_succ,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_two]
  linarith only [mul_le_mul m (b.previous_slope h) (norm_nonneg _) (by positivity)]

end
end MandelbrotArea.Periods.Renorm.Visits
