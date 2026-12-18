module

public import MandelbrotArea.BackwardJoin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A bound at every landing of zero from one estimate on return times
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

variable {T : ℕ}

public lemma fold_pow (T : ℕ) (l : i ≤ n) :
    (128:ℝ)^(i/T)*128^((n-i)/T) ≤ 128^(n/T) := by
  rw [← pow_add]
  have e : i/T+(n-i)/T ≤ (i+(n-i))/T := Nat.div_add_div_le_add_div
  rw [Nat.add_sub_of_le l] at e
  exact pow_le_pow_right₀ (by norm_num) e

public theorem Quiet.inside (h : Quiet c n T r) (t : 0 < T) (s : NoShort c n)
    (b : ‖z‖ ≤ r) (d : (quad c)^[n] z = 0) :
    1 ≤ 128^(n/T)*‖mulAt c z n‖ := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    rcases n.eq_zero_or_pos with u|u
    · subst n
      simp [mulAt,orbit]
    have v : 0 < ‖z‖ := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
      exact nonzero s d
    obtain ⟨k,a,p,g,e⟩ := Backward.first u le_rfl (show ‖(quad c)^[n] z‖ ≤ ‖z‖ by
      rw [d,norm_zero]; exact v.le)
    have m := (h.mono p le_rfl).inner t a g e (s.weaken p) b v
    have l : n-k ≤ n := Nat.sub_le _ _
    have y : (quad c)^[n-k] ((quad c)^[k] z) = 0 := by
      rw [← iterate_add_apply,Nat.sub_add_cancel p,d]
    have x := ih (n-k) (by omega) (h.mono l le_rfl) (s.weaken l) (e.trans b) y
    exact join p m one_pos.le x (fold_pow T p)

public theorem Quiet.all (h : Quiet c n T r) (t : 0 < T) (s : NoShort c n)
    (a : 0 < r) (b : r ≤ 3) (y : ‖z‖ ≤ 3) (d : (quad c)^[n] z = 0) :
    r ≤ 12*128^(n/T)*‖mulAt c z n‖ := by
  rcases le_total ‖z‖ r with p|p
  · linarith only [b,h.inside t s p d]
  have l : 0 < n := by
    by_contra! m
    rw [Nat.eq_zero_of_le_zero m,iterate_zero_apply] at d
    rw [d,norm_zero] at p
    exact a.not_ge p
  obtain ⟨k,a',j,g,e⟩ := Backward.first l p (show ‖(quad c)^[n] z‖ ≤ r by rw [d,norm_zero]; exact a.le)
  have m := (h.mono j le_rfl).entry a t a' g e (s.weaken j)
  have v : n-k ≤ n := Nat.sub_le _ _
  have u := (h.mono v le_rfl).inside t (s.weaken v) e
    (by rw [← iterate_add_apply,Nat.sub_add_cancel j,d])
  refine join j m a.le u ?_
  have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) (by norm_num : (32:ℝ) ≤ 128) (k/T)
  have f : 4*32^(k/T)*‖z‖ ≤ 12*128^(k/T) := by
    linarith only [q,mul_le_mul_of_nonneg_left y (by positivity : (0:ℝ) ≤ 32^(k/T))]
  exact (mul_le_mul_of_nonneg_right f (by positivity)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (fold_pow T j) (by norm_num))

end
end MandelbrotArea.Periods.Backward
