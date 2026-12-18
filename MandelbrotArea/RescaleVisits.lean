module

public import MandelbrotArea.RescaleReduce
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Many terminal visits from an arbitrary number of connected folds
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts
variable {I J : Finset ℕ}

public lemma latest (s : c ∉ attracting) (p : 0 < r) (e : ‖critical n c‖ < r)
    (u : FoldAt c n r i) : ∃ k, CutAt c n r k := by
  classical
  let F := (Finset.range n).filter fun k ↦ ‖critical k c‖ < bufferFactor*r
  obtain ⟨m,_,b,v⟩ := u.before s p e
  have h : F.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b,v⟩⟩
  obtain ⟨t,y⟩ := Finset.mem_filter.mp (F.max'_mem h)
  exact ⟨_,Finset.mem_range.mp t,y,fun j d l ↦ le_of_not_gt fun a ↦
    d.not_ge (F.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,a⟩))⟩

/-- Any m+1 folds within a suffix force m+1 distinct visits of the
actual orbit to a disk enlarged by a factor depending only on m. -/
public theorem visits (s : c ∉ attracting) (p : 0 < r) (e : ‖critical n c‖ < r)
    (a : m < J.card) (u : ∀ i ∈ J, q ≤ i ∧ FoldAt c n r i) :
    ∃ I : Finset ℕ, m < I.card ∧ ∀ i ∈ I, q ≤ i ∧ i < n ∧
      ‖critical i c‖ < (2*bufferFactor)^(m+1)*r := by
  classical
  induction m generalizing n J r with
  | zero =>
    obtain ⟨i,b⟩ := Finset.card_pos.mp a
    obtain ⟨j,t,y,d⟩ := (u i b).2.before s p e
    refine ⟨{j},by simp,?_⟩
    intro k w
    have : k = j := Finset.mem_singleton.mp w
    subst k
    rw [pow_one]
    exact ⟨(u i b).1.trans t,y,by linarith only [d,norm_nonneg (critical j c)]⟩
  | succ m ih =>
    obtain ⟨i,b⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt a)
    obtain ⟨k,d⟩ := latest s p e (u i b).2
    have y : m < (J.erase k).card := by
      by_cases w : k ∈ J
      · rw [Finset.card_erase_of_mem w]; omega
      rw [Finset.erase_eq_of_notMem w]; omega
    have l : 1 ≤ 2*bufferFactor := by linarith only [buffer_large]
    have r' : 0 < 2*bufferFactor*r := mul_pos (one_pos.trans_le l) p
    have t : ‖critical k c‖ < 2*bufferFactor*r :=
      by linarith only [d.enters,norm_nonneg (critical k c)]
    obtain ⟨I,f,g⟩ := ih r' t y (by
      intro j w
      obtain ⟨z,v⟩ := Finset.mem_erase.mp w
      exact ⟨(u j v).1,d.reduce s (u j v).2 p
        (lt_of_le_of_ne (d.follows s (u j v).2 p e) z)⟩)
    have z : k ∉ I := fun h ↦ lt_irrefl k (g k h).2.1
    refine ⟨insert k I,by rw [Finset.card_insert_of_notMem z];omega,?_⟩
    intro j w
    rw [pow_succ (2*bufferFactor) (m+1),mul_assoc]
    rcases Finset.mem_insert.mp w with rfl|v
    · exact ⟨(u i b).1.trans (d.follows s (u i b).2 p e),d.early,
        t.trans_le (le_mul_of_one_le_left r'.le (one_le_pow₀ l))⟩
    exact ⟨(g _ v).1,(g _ v).2.1.trans d.early,(g _ v).2.2⟩

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
