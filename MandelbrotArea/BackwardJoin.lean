module

public import MandelbrotArea.BackwardSeparation
public import MandelbrotArea.BackwardRecords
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
# Derivative products across successive entries into smaller disks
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

public lemma first (a : 0 < n) (b : r ≤ ‖z‖) (e : ‖(quad c)^[n] z‖ ≤ r) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ Clear c z k r ∧ ‖(quad c)^[k] z‖ ≤ r := by
  classical
  have h : ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ ‖(quad c)^[k] z‖ ≤ r := ⟨n,a,le_rfl,e⟩
  obtain ⟨l,u,v⟩ := Nat.find_spec h
  refine ⟨_,l,u,?_,v⟩
  intro i m
  rcases i.eq_zero_or_pos with j|j
  · subst i; exact b
  exact not_lt.mp fun f ↦ Nat.find_min h m ⟨j,m.le.trans u,f.le⟩

public lemma Quiet.entry (h : Quiet c n T r) (a : 0 < r) (t : 0 < T) (l : 0 < n)
    (p : Clear c z n r) (e : ‖(quad c)^[n] z‖ ≤ r) (s : NoShort c n) :
    r ≤ 4*32^(n/T)*‖z‖*‖mulAt c z n‖ := by
  refine (post_derivative p a l e s).trans ?_
  gcongr
  · norm_num
  exact h.count t

public lemma Quiet.inner (h : Quiet c n T r) (t : 0 < T) (l : 0 < n)
    (p : Clear c z n ‖z‖) (e : ‖(quad c)^[n] z‖ ≤ ‖z‖) (s : NoShort c n)
    (b : ‖z‖ ≤ r) (d : 0 < ‖z‖) : 1 ≤ 128^(n/T)*‖mulAt c z n‖ := by
  have y := (h.mono le_rfl b).entry d t l p e s
  have m : ‖z‖ ≤ 2*r := by linarith
  have v : 1 ≤ n/T := (Nat.le_div_iff_mul_le t).mpr (by
    rw [one_mul]; exact h z m n l le_rfl (e.trans m))
  have a : (4:ℝ)*32^(n/T) ≤ 128^(n/T) := by
    rw [show (128:ℝ) = 4*32 by norm_num,mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
  apply le_of_mul_le_mul_left _ d
  rw [mul_one,← mul_assoc,mul_comm ‖z‖]
  exact y.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right a d.le) (norm_nonneg _))

public lemma join (l : i ≤ n) (p : a ≤ b*‖mulAt c z i‖) (d : 0 ≤ a)
    (q : 1 ≤ 128^((n-i)/T)*‖mulAt c ((quad c)^[i] z) (n-i)‖)
    (y : b * 128^((n-i)/T) ≤ r) :
    a ≤ r*‖mulAt c z n‖ := by
  have u := mul_le_mul p q one_pos.le (d.trans p)
  rw [mul_one] at u
  have e := NeutralCycle.weight_add c z (n-i) i
  rw [Nat.sub_add_cancel l,point] at e
  refine u.trans ?_
  rw [e,norm_mul]
  convert mul_le_mul_of_nonneg_right y
    (mul_nonneg (norm_nonneg (mulAt c ((quad c)^[i] z) (n-i))) (norm_nonneg (mulAt c z i))) using 1
  ring

end
end MandelbrotArea.Periods.Backward
