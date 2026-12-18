module

public import MandelbrotArea.RimReturnGapFoldTrace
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
# A weighted estimate involving only reflected critical visits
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

@[expose] public def Active (c : ℂ) (n : ℕ) (R : ℝ) (I : Finset ℕ) :=
  ∀ i ∈ I, i < n ∧ Folds.Encounter c c n R (n-(i+1))

public lemma active_empty (c : ℂ) (n : ℕ) (R : ℝ) : Active c n R ∅ :=
  fun _ e ↦ (Finset.notMem_empty _ e).elim

public lemma Active.insert (h : Active c n R I) (l : i < n)
    (a : Folds.Encounter c c n R (n-(i+1))) : Active c n R (insert i I) := by
  intro j m
  rcases Finset.mem_insert.mp m with rfl|e
  · exact ⟨l,a⟩
  exact h _ e

public lemma linear (p : 0 ≤ A) (d : 0 ≤ D) (v : B^2 ≤ A*(A+D)) :
    B ≤ A+D/2 := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [v,sq_nonneg D]

public theorem reflected (s : c ∉ attracting) (p : 0 < r) (v : 0 < ρ) (n : ℕ) :
    ∃ g, Domain c n 0 (‖critical n c‖+r) g ∧
      ∃ I : Finset ℕ, Active c n (‖critical n c‖+r) I ∧
      ρ*weight c 0 g ≤ ρ*(‖dyn c n‖/r) + ∑ i ∈ I, ρ*rate c i/2 := by
  obtain ⟨g,U,Y⟩ := start p c n
  let P (j : ℕ) (x : ℝ) := ∃ I : Finset ℕ, Active c n (‖critical n c‖+r) I ∧
      (∀ i ∈ I, j ≤ i) ∧ x ≤ ρ*(‖dyn c n‖/r) + ∑ i ∈ I, ρ*rate c i/2
  have X : P n (ρ*weight c n g) := ⟨∅,active_empty _ _ _,by simp,by simp [Y]⟩
  have H (j) (l : j < n) (x y : ℝ) (a : 0 ≤ x) (_ : 0 ≤ y)
      (h : P (j+1) x) (r₀ : y = x ∨ (Folds.Encounter c c n (‖critical n c‖+r) (n-(j+1)) ∧
        y^2 ≤ x*(x+ρ*rate c j))) : P j y := by
    obtain ⟨I,t,b,w⟩ := h
    rcases r₀ with rfl|⟨m,d⟩
    · exact ⟨I,t,fun i e ↦ (Nat.le_succ _).trans (b _ e),w⟩
    refine ⟨insert j I,t.insert l m,?_,?_⟩
    · intro i e
      rcases Finset.mem_insert.mp e with rfl|a
      · exact le_rfl
      exact (Nat.le_succ _).trans (b _ a)
    rw [Finset.sum_insert (show j ∉ I from fun e ↦ (Nat.lt_irrefl _) (b _ e))]
    linarith only [w,linear a (mul_nonneg v.le (rate_nonneg c j)) d]
  obtain ⟨f,w,I,A,_,D⟩ := descend s U v P X H
  exact ⟨f,w,I,A,D⟩

end FoldScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
