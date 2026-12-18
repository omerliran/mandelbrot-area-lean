module

public import MandelbrotArea.VisitMass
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
# Packing record visits into blocks

For a nonnegative sequence whose positive entries at least double
over short gaps, each block contributes at most twice its maximum.
Applying this to record times yields a pointwise derivative estimate.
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

variable {F : ℕ → ℝ} {s : ℕ}

public lemma short_sum (w : 0 ≤ B) (v : ∀ i, 0 ≤ F i)
    (t : ∀ i < n, F i ≤ B) (u : ∀ i j, i < j → j < n → 0 < F j → 2*F i ≤ F j) :
    ∑ i ∈ Finset.range n, F i ≤ 2*B := by
  induction n generalizing B with
  | zero => simpa
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have a := t n n.lt_succ_self
    have b := fun i j (p : i < j) (q : j < n) ↦ u i j p (Nat.lt_succ_of_lt q)
    rcases (v n).eq_or_lt with e|p
    · rw [← e,add_zero]
      exact ih w (fun _ h ↦ t _ (Nat.lt_succ_of_lt h)) b
    have g := ih (half_pos p).le (fun _ h ↦
      (le_div_iff₀' two_pos).mpr (u _ _ h n.lt_succ_self p)) b
    linarith

public theorem blocks (v : ∀ i, 0 ≤ F i)
    (u : ∀ i j, i < j → j-i < s → 0 < F j → 2*F i ≤ F j)
    (w : 0 ≤ B) (t : ∀ i < n, F i ≤ B) (l : n ≤ s*k) :
    ∑ i ∈ Finset.range n, F i ≤ 2*(k:ℝ)*B := by
  induction k generalizing n with
  | zero =>
    have d : n = 0 := by omega
    simp [d]
  | succ k ih =>
    rw [Nat.mul_succ] at l
    rcases le_or_gt n (s*k) with d|d
    · refine (ih t d).trans ?_
      push_cast
      linarith
    have a := ih (n:=s*k) (fun i h ↦ t _ (h.trans d)) le_rfl
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le d.le
    have b := short_sum (F:=fun i ↦ F (s*k+i)) (n:=m) w (fun _ ↦ v _)
      (fun i h ↦ t _ (by omega)) (fun i j p q ↦ u _ _ (by omega) (by omega))
    rw [Finset.sum_range_add]
    push_cast
    linarith

public theorem big_record (h : InfiniteReturns c) (p : 0 < R) (a : clearance c (s-1) (5*R))
    (l : n ≤ s*k) (u : i < n) (b : ‖critical i c‖ ≤ R/2) :
    ∃ j < n, selected c R j ∧ 1 ≤ 16*R*k*‖dyn c j‖ := by
  obtain ⟨j,m,v⟩ := (Finset.range n).exists_max_image (amount c R)
    (show (Finset.range n).Nonempty from ⟨i,Finset.mem_range.mpr u⟩)
  have t := blocks (amount_nonneg c R) (fun _ _ ↦ ordered h p a) (amount_nonneg _ _ j)
    (fun _ y ↦ v _ (Finset.mem_range.mpr y)) l
  have e := (mass h p u b).trans (mul_le_mul_of_nonneg_left t (by positivity))
  unfold amount at e
  split at e
  next g => exact ⟨j,Finset.mem_range.mp m,g,by linarith⟩
  linarith

end
end MandelbrotArea.Periods.Renorm.Visits
