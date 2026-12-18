module

public import MandelbrotArea.BackwardCapacity
public import MandelbrotArea.BackwardBarrier
public import MandelbrotArea.OptimalMass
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
# A polynomial derivative bound before entering a disk around zero
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

public lemma Clear.pos (h : Clear c z n r) (a : 0 < r) :
    ∀ i < n, 0 < ‖(quad c)^[i] z‖ := fun i l ↦ a.trans_le (h i l)

public lemma Clear.next (h : Clear c z (n+1) r) : Clear c (quad c z) n r :=
  fun j l ↦ by rw [← iterate_succ_apply]; exact h _ (Nat.succ_lt_succ l)

public lemma Clear.account (h : Clear c z n r) (a : 0 < r) :
    Backward.account c z n ≤ 8*(weights c n-1)/r^2 := by
  induction n generalizing z with
  | zero => simp [Backward.account,weights_zero]
  | succ n ih =>
    have b : r ≤ ‖z‖ := h 0 (Nat.succ_pos n)
    have j : 8*‖dyn c (n+1)‖⁻¹ / ‖z‖^2 ≤ 8*‖dyn c (n+1)‖⁻¹ / r^2 := by
      gcongr
    rw [Backward.account,weights_step,add_sub_right_comm,mul_add,add_div]
    exact add_le_add (ih h.next) j

public lemma entry_inequality (a : 0 < r) (k : ‖w‖ ≤ r) (b : 1 ≤ s) :
    shell w (r/(8*s)) * (8*(s-1)/r^2) < 1 := by
  have v := one_pos.trans_le b
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show shell w (r/(8*s)) ≤ r/(8*s)*(r+r/(8*s)) by unfold shell; gcongr)
    (show 0 ≤ 8*(s-1)/r^2 by have := sub_nonneg.mpr b; positivity))
  field_simp
  nlinarith

public theorem entry_inverse (h : Clear c z n r) (a : 0 < r) (k : ‖(quad c)^[n] z‖ ≤ r)
    (s : Regular c n) : Inverse c ((quad c)^[n] z) z n (r/(8*weights c n)) := by
  have b := weights_pos c n
  have p : 0 < r/(8*weights c n) := by positivity
  refine account_inverse s rfl (h.pos a) p ?_
  exact (mul_le_mul_of_nonneg_left (h.account a) (shell_pos _ p).le).trans_lt
    (entry_inequality a k (weights_one c n))

public theorem entry_derivative (h : Clear c z n r) (a : 0 < r) (l : 0 < n)
    (k : ‖(quad c)^[n] z‖ ≤ r) (s : Regular c n) :
    r ≤ 32*weights c n*‖z‖*‖mulAt c z n‖ := by
  have b := weights_pos c n
  have e := (entry_inverse h a k s).slope l
  rw [div_le_iff₀ (by positivity)] at e
  convert e using 1
  ring

public theorem first_entry (h : Clear c z n r) (a : 0 < r) (l : 0 < n)
    (k : ‖(quad c)^[n] z‖ ≤ r) (s : NoShort c n) (v : Optimal.Control c b) :
    r ≤ 32*((n:ℝ)+1)^(b+1)*‖z‖*‖mulAt c z n‖ := by
  refine (entry_derivative h a l k (regular s)).trans ?_
  gcongr
  exact v.mass s

end
end MandelbrotArea.Periods.Backward
