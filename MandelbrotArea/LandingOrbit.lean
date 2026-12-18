module

public import MandelbrotArea.LandingFlat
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
# Positive weights and derivative identities on the limiting orbit
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}

namespace Flat
variable (a : Flat c)

public lemma positive_of (j : ℤ) (h : 0 < a.weight j) : 0 < ‖a.mark j‖ := by
  obtain ⟨r,p,f⟩ := a.decay 1
  simpa using lt_of_lt_of_le (by positivity : 0 < r^1 * a.weight j) (f j)

public lemma positive (j : ℤ) : 0 < a.weight j := by
  induction j using Int.induction_on with
  | zero => rw [a.peak];exact one_pos
  | succ j h => exact pos_of_mul_pos_right (h.trans_eq (a.step j)) (by positivity)
  | pred j h =>
    rw [a.step,sub_add_cancel]
    have v := a.positive_of _ h
    positivity

public lemma nz (j : ℤ) : a.mark j ≠ 0 := norm_pos_iff.mp (a.positive_of j (a.positive j))

public lemma action (j : ℤ) (n : ℕ) : point c (a.mark j) n = a.mark (j+n) := by
  unfold point
  induction n with
  | zero => simp
  | succ i h => rw [iterate_succ_apply',h,Nat.cast_succ,← add_assoc,a.moves]

public lemma distinct (s : InfiniteReturns c) : Injective a.mark := by
  suffices key : ∀ i j : ℤ, i < j → a.mark j ≠ a.mark i by
    intro i j h
    exact le_antisymm (le_of_not_gt fun l ↦ key j i l h) (le_of_not_gt fun l ↦ key i j l h.symm)
  intro i j h m
  apply Envelope.no_periodic (c:=c) s (a.post i)
    (by omega : 0 < (j-i).toNat)
  rw [a.action,show i+↑(j-i).toNat = j by omega,m]

public theorem product (j : ℤ) (n : ℕ) :
    a.weight j = ‖mulAt c (a.mark (j+1)) n‖ * a.weight (j+n) := by
  induction n with
  | zero => simp [mulAt,orbit]
  | succ i h =>
    rw [Nat.cast_succ,← add_assoc,add_comm i 1,NeutralCycle.weight_add,norm_mul,
      a.action,show j+1+(i:ℤ) = j+i+1 by omega]
    have b : ∀ z, ‖mulAt c z 1‖ = 2*‖z‖ := fun z ↦ by
      simp [mulAt,orbit]
    rw [b,h,a.step (j+i)]
    ring

public theorem two_sides (n : ℕ) :
    ‖mulAt c (a.mark (-(n:ℤ)+1)) n‖ ≤ 1 ∧ 1 ≤ ‖mulAt c (a.mark 1) n‖ := by
  have b := a.product (-↑n) n
  rw [neg_add_cancel,a.peak,mul_one] at b
  have y := a.product 0 n
  rw [zero_add,zero_add,a.peak] at y
  exact ⟨b ▸ (a.interval (-↑n)).2,y.trans_le
    (mul_le_of_le_one_right (norm_nonneg _) (a.interval n).2)⟩

end Flat

end Landing

end
end MandelbrotArea.Periods.Ramified
