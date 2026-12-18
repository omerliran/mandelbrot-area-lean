module

public import MandelbrotArea.RimReturnGapFoldShift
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
# The mixed estimate holds simultaneously for all choices of retained folds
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

public theorem mixed (s : c ∉ attracting) (p : 0 < r) (v : 0 < ρ) (u : 1 ≤ A)
    (h : ∀ i < n, ρ*rate c i ≤ A) :
    ∃ g, Domain c n 0 (‖critical n c‖+r) g ∧
      ∃ I : Finset ℕ, Active c n (‖critical n c‖+r) I ∧
      Shift c ρ A (ρ*(‖dyn c n‖/r)) (ρ*weight c 0 g) I := by
  obtain ⟨g,U,Y⟩ := start p c n
  let P (j : ℕ) (x : ℝ) := ∃ I : Finset ℕ, Active c n (‖critical n c‖+r) I ∧
      (∀ i ∈ I, j ≤ i) ∧ Shift c ρ A (ρ*(‖dyn c n‖/r)) x I
  have X : P n (ρ*weight c n g) := ⟨∅,active_empty _ _ _,by simp,by rw [Y];exact shift_empty _ _ _ _⟩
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
    exact w.insert (fun e ↦ (Nat.lt_irrefl _) (b _ e)) v.le
      (zero_le_one.trans u) (h _ l) a b₀ d
  obtain ⟨f,w,I,E,_,D⟩ := descend s U v P X H
  exact ⟨f,w,I,E,D⟩

end FoldScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
