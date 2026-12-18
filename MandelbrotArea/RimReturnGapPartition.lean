module

public import MandelbrotArea.RimReturnGapSweep
import Ray.Analytic.Log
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
# Partitioning a finite orbit at the weak returns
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
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

/-- Index j belongs to the interval after i and up to the next
visit to the closed central disk, including that next visit. -/
@[expose] public def interval (f : ℕ → ℝ) (R : ℝ) (i j : ℕ) : Prop :=
  f i ≤ R ∧ i < j ∧ ∀ l, i < l → l < j → R < f l

variable {v w : ℕ → ℝ} {F₀ : ℕ → ℝ}

public lemma unique (h : interval F₀ R i j) (t : interval F₀ R k j) : i = k := by
  rcases lt_trichotomy i k with a|a|a
  · exact ((h.2.2 _ a t.2.1).not_ge t.1).elim
  · exact a
  exact ((t.2.2 _ a h.2.1).not_ge h.1).elim

open Classical in
@[expose] public def part (f w : ℕ → ℝ) (R : ℝ) (i j : ℕ) :=
  if interval f R i j then w j else 0

public lemma part_bounds (p : 0 ≤ w j) :
    0 ≤ part F₀ w R i j ∧ part F₀ w R i j ≤ w j := by
  unfold part
  split <;> simp [p]

public lemma collect (F₀ : ℕ → ℝ) (R : ℝ) (p : 0 ≤ w j) (n : ℕ) :
    ∑ i ∈ Finset.range n, part F₀ w R i j ≤ w j := by
  classical
  by_cases h : ∃ i ∈ Finset.range n, interval F₀ R i j
  · obtain ⟨i,k,v⟩ := h
    rw [Finset.sum_eq_single_of_mem i k]
    · exact (part_bounds p).2
    intro l _ m
    exact ite_eq_right (fun q ↦ m (unique q v))
  have z (i) (k : i ∈ Finset.range n) : part F₀ w R i j = 0 :=
    ite_eq_right (fun q ↦ h ⟨i,k,q⟩)
  rw [Finset.sum_eq_zero z]
  exact p

public theorem count (p : ∀ j, 0 ≤ w j)
    (b : ∀ i < n, v i ≤ ∑ j ∈ Finset.Ico (i+1) (n+1), part F₀ w R i j) :
    ∑ i ∈ Finset.range n, v i ≤ ∑ j ∈ Finset.range (n+1), w j := by
  have l (i) (t : i < n) :
      v i ≤ ∑ j ∈ Finset.range (n+1), part F₀ w R i j := by
    apply (b i t).trans
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j m
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp m).2
    exact fun j _ _ ↦ (part_bounds (p j)).1
  apply (Finset.sum_le_sum (fun i t ↦ l i (Finset.mem_range.mp t))).trans
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun j _ ↦ collect _ _ (p j) n)

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
