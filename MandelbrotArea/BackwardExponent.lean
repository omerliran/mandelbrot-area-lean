module

public import MandelbrotArea.BackwardGap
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
# A uniform root-exponential estimate for every preimage of the critical point
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

variable {T : ℕ} {H : ℝ}

public theorem for_time (s : NoShort c n) (b : 4 ≤ H) (y : H ≤ 6)
    (k : ‖c‖ ≤ (H/2)^2-H/2) (d : (quad c)^[n] z = 0) (t : 0 < T) :
    1 ≤ 24*H^T*128^(n/T)*‖mulAt c z n‖ := by
  have m := confined b k (by rw [d,norm_zero]; linarith : ‖(quad c)^[n] z‖ ≤ H/2)
  have v := one_le_pow₀ (n := T) (by linarith : 1 ≤ H)
  have j : 0 < 2*H^T := by linarith
  let r := 1/(2*H^T)
  have p : 0 < r := div_pos one_pos j
  have l := quiet s b k p (by unfold r; rw [mul_div_cancel₀ _ j.ne'])
  have a : r ≤ 3 := (div_le_iff₀ j).mpr (by linarith)
  have e := l.all t s p a (m.trans (by linarith)) d
  unfold r at e
  rw [div_le_iff₀ j] at e
  convert e using 1
  ring

public theorem disk_time (s : NoShort c n) (k : ‖c‖ ≤ 2) (d : (quad c)^[n] z = 0)
    (t : 0 < T) :
    1 ≤ 24*2^(2*T+7*(n/T))*‖mulAt c z n‖ := by
  have h := for_time s (le_refl 4) (by norm_num) (by norm_num; exact k) d t
  rw [pow_add,pow_mul,pow_mul,← mul_assoc]
  norm_num
  exact h

public lemma tune (n : ℕ) :
    ∃ T : ℕ, 0 < T ∧ 2*T+7*(n/T) ≤ 2*((14*n).sqrt+1) := by
  let l := (14*n).sqrt+1
  let T := (l+1)/2
  have y : l ≤ 2*T ∧ 2*T ≤ l+1 := by unfold T; omega
  have a : 0 < T := by unfold l at y; omega
  have k := Nat.lt_succ_sqrt (14*n)
  change 14*n < l*l at k
  have u : 7*(n/T) < l := by
    by_contra! h
    have f := Nat.div_mul_le_self n T
    have j := Nat.mul_le_mul h y.1
    nlinarith only [k,j,Nat.mul_le_mul_left 14 f]
  exact ⟨T,a,by change _ ≤ 2*l; omega⟩

public theorem disk_bound (s : NoShort c n) (k : ‖c‖ ≤ 2) (d : (quad c)^[n] z = 0) :
    1 ≤ 24*4^((14*n).sqrt+1)*‖mulAt c z n‖ := by
  obtain ⟨T,t,b⟩ := tune n
  have a := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) b
  rw [pow_mul (2:ℝ) 2,show (2:ℝ)^2 = 4 by norm_num] at a
  exact (disk_time s k d t).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a (by norm_num)) (norm_nonneg _))

public theorem infinite_bound (s : InfiniteReturns c) (d : (quad c)^[n] z = 0) :
    1 ≤ 24*4^((14*n).sqrt+1)*‖mulAt c z n‖ :=
  disk_bound (no_short s _) (critical_bound s.exceptional_mem.1 0) d

end
end MandelbrotArea.Periods.Backward
