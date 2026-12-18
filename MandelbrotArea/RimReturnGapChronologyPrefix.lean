module

public import MandelbrotArea.RimReturnGapChronologyEarly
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
# A truncated sum of reflected terms for a univalent pullback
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
namespace Chronology
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem short_prefix (s : c ∉ attracting) (p : 0 < ρ) (q : 0 < r) (l : m ≤ n) :
    ∃ g, Strip c n (n-m) (‖critical n c‖+r) g ∧ ∃ I : Finset ℕ,
      Active c n (‖critical n c‖+r) I ∧ (∀ i ∈ I, n-m ≤ i) ∧
      ρ*FoldScale.weight c (n-m) g ≤ ρ*(‖dyn c n‖/r) +
        32 * ∑ i ∈ I, ρ*FoldScale.rate c i := by
  induction m with
  | zero =>
    obtain ⟨g,t,w⟩ := begin_strip q c n
    exact ⟨g,t,∅,active_empty _ _ _,by simp,by simp [w]⟩
  | succ m ih =>
    obtain ⟨g,t,I,e,u,w⟩ := ih (by omega)
    let j := n-(m+1)
    rw [show n-m = j+1 by unfold j;omega] at t u w
    have z : j < n := by unfold j;omega
    by_cases h : c ∈ g '' Renorm.disk
    · have k := t.toDomain.encounter h
      obtain ⟨v,d,x⟩ := h
      obtain ⟨f,y,b⟩ := t.early s p d x
      refine ⟨f,y,insert j I,e.insert z k,?_,?_⟩
      · intro i a
        rcases Finset.mem_insert.mp a with rfl|a
        · exact le_rfl
        exact (Nat.le_succ _).trans (u i a)
      rw [Finset.sum_insert (show j ∉ I from fun v ↦ (Nat.lt_irrefl _) (u _ v))]
      exact b.trans (by linarith only [w])
    obtain ⟨f,y,b⟩ := t.skip h
    exact ⟨f,y,I,e,fun _ a ↦ (Nat.le_succ _).trans (u _ a),
      by change ρ * FoldScale.weight c j f ≤ _;rwa [b]⟩

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
