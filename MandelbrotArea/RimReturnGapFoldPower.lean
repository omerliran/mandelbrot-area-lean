module

public import MandelbrotArea.RimReturnGapFoldSum
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# Controlling a chain of missed critical values by its number of encounters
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
namespace FoldScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def level (A x : ℝ) := min 1 x/(1+A)

public lemma square_level (l : D ≤ A) (v : 0 ≤ A)
    {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (h : y^2 ≤ x*(x+D)) :
    level A y ^ 2 ≤ level A x := by
  unfold level
  have P : 0 < 1+A := by positivity
  have V : (min 1 y)^2 ≤ min 1 x * (1+A) := by
    have Y : (min 1 y)^2 ≤ y^2 := by
      rcases le_total 1 y with w|w
      · rw [min_eq_left w];exact pow_le_pow_left₀ zero_le_one w _
      rw [min_eq_right w]
    rcases le_total 1 x with b|b
    · rw [min_eq_left b,one_mul]
      rcases le_total 1 y with m|m
      · rw [min_eq_left m];linarith only [v]
      rw [min_eq_right m]
      exact (pow_le_one₀ q m).trans (by linarith only [v])
    rw [min_eq_right b]
    exact Y.trans (h.trans (mul_le_mul_of_nonneg_left (add_le_add b l) p))
  rw [div_pow]
  field_simp
  exact V.trans_eq (mul_comm _ _)

public theorem powered (s : c ∉ attracting) (p : 0 < r) (v : 0 < ρ) (u : 1 ≤ A)
    (h : ∀ i < n, ρ*rate c i ≤ A) :
    ∃ g, Domain c n 0 (‖critical n c‖+r) g ∧
      ∃ I : Finset ℕ, Active c n (‖critical n c‖+r) I ∧
      level A (ρ*weight c 0 g) ^ (2^I.card : ℕ) ≤ level A (ρ*(‖dyn c n‖/r)) := by
  obtain ⟨g,U,Y⟩ := start p c n
  let P (j : ℕ) (x : ℝ) := ∃ I : Finset ℕ, Active c n (‖critical n c‖+r) I ∧
      (∀ i ∈ I, j ≤ i) ∧ level A x ^ (2^I.card : ℕ) ≤ level A (ρ*(‖dyn c n‖/r))
  have X : P n (ρ*weight c n g) := ⟨∅,active_empty _ _ _,by simp,by simp [Y]⟩
  have H (j) (l : j < n) (x y : ℝ) (a : 0 ≤ x) (b₀ : 0 ≤ y)
      (e : P (j+1) x) (r₀ : y = x ∨ (Folds.Encounter c c n (‖critical n c‖+r) (n-(j+1)) ∧
        y^2 ≤ x*(x+ρ*rate c j))) : P j y := by
    obtain ⟨I,t,b,w⟩ := e
    rcases r₀ with rfl|⟨m,d⟩
    · exact ⟨I,t,fun i e ↦ (Nat.le_succ _).trans (b _ e),w⟩
    refine ⟨insert j I,t.insert l m,?_,?_⟩
    · intro i e
      rcases Finset.mem_insert.mp e with rfl|z
      · exact le_rfl
      exact (Nat.le_succ _).trans (b _ z)
    rw [Finset.card_insert_of_notMem (show j ∉ I from fun e ↦ (Nat.lt_irrefl _) (b _ e)),
      pow_succ',pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (square_level (h j l)
      (zero_le_one.trans u) a b₀ d) _).trans w
  obtain ⟨f,w,I,E,_,D⟩ := descend s U v P X H
  exact ⟨f,w,I,E,D⟩

end FoldScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
