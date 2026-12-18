module

public import MandelbrotArea.BackwardQuadratic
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
# A linear cost for an exact landing after the initial squaring
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

public lemma gain (h : 0 < a) (p : 0 < R) :
    (1+a/(R+a))^2*(a^2+(a/(R+a)*R)^2) ≤ 2*a*(a/(R+a))*(R+2*a) := by
  rw [← sub_nonneg, show 2*a*(a/(R+a))*(R+2*a) -
      (1+a/(R+a))^2*(a^2+(a/(R+a)*R)^2) = a^4*R*(R+2*a)/(R+a)^4 by
    field_simp
    ring]
  positivity

public lemma Inverse.linear (h : Inverse c 0 (quad c z) n R)
    (s : c ∉ test (n+1)) (v : 0 < ‖z‖) :
    R ≤ (R+2*‖z‖)*‖mulAt c z (n+1)‖ := by
  obtain ⟨g,d,u⟩ := h
  have p := d.pos
  let b := ‖z‖/(R+‖z‖)
  have j : 0 < b := by unfold b; positivity
  have k : b ≤ 1 := (div_le_one (by positivity : 0 < R+‖z‖)).mpr (by linarith)
  have t := quadratic s d u j k
  rw [norm_zero,zero_add,← mul_assoc] at t
  apply le_of_mul_le_mul_left _ (show 0 < 2*‖z‖*b by positivity)
  rw [← mul_assoc]
  exact t.trans (mul_le_mul_of_nonneg_right (gain v p) (norm_nonneg _))

public theorem exact_bound (p : Clear c (quad c z) n r) (s : NoShort c (n+1))
    (u : 0 < r) (h : 0 < ‖z‖) (v : n < 2^l) (k : (quad c)^[n+1] z = 0) :
    r ≤ (r+8*((l:ℝ)+1)^2*‖z‖)*‖mulAt c z (n+1)‖ := by
  rw [iterate_succ_apply] at k
  have b := inverse p (s.weaken (Nat.le_succ _)) u k v
    (show ‖(0:ℂ)‖ ≤ scale r l/3 by rw [norm_zero]; have := scale_pos u l; positivity)
  have e := b.linear (s _ le_rfl) h
  have a := mul_le_mul_of_nonneg_left e (sq_nonneg (2*((l:ℝ)+1)))
  rw [scale_mul,← mul_assoc ((2*((l:ℝ)+1))^2),mul_add,scale_mul] at a
  convert a using 1
  ring

end
end MandelbrotArea.Periods.Backward
