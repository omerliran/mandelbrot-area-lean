module

public import MandelbrotArea.RimReturnGapTimeCount
import Mathlib.Analysis.Complex.Polynomial.Basic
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
# A common return radius for every requested fraction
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
namespace TimeGap
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def Many (c : ℂ) (n m : ℕ) (T : ℝ) :=
  ∃ I : Finset ℕ, At c n T I ∧ m < I.card

public lemma Many.mono (h : Many c n m T) (l : q ≤ m) : Many c n q T := by
  obtain ⟨I,a,w⟩ := h
  exact ⟨I,a,l.trans_lt w⟩

public theorem fixed {P : ℕ → Prop} (s : c ∉ attracting) (b : 1 ≤ B) (t : 1 ≤ T)
    (h : ∀ m : ℕ, ∃ᶠ n in atTop, P n ∧ Shielded c n B ∧ Many c n m T) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ m : ℕ, 0 < m →
      ∃ᶠ n in atTop, P n ∧ Shielded c n B ∧ Many c n m T ∧ Early c n m L := by
  have U : 1 ≤ 16*T := by linarith only [t]
  by_cases H : ∀ m : ℕ, 0 < m →
      ∃ᶠ n in atTop, P n ∧ Shielded c n B ∧ Many c n m T ∧ Early c n m (16*T)
  · exact ⟨16*T,U,H⟩
  rw [not_forall] at H
  obtain ⟨q,v⟩ := H
  obtain ⟨p,d⟩ := not_imp.mp v
  obtain ⟨L,l,F⟩ := TimeGap.count b t p
  refine ⟨L,l,?_⟩
  intro m u
  apply ((h (max m q)).and_eventually (not_frequently.mp d)).mono
  rintro n ⟨⟨z,a,y⟩,w⟩
  have X : ¬Early c n q (16*T) := fun e ↦ w ⟨z,a,y.mono (le_max_right _ _),e⟩
  have A := y.mono (le_max_left _ _)
  refine ⟨z,a,A,?_⟩
  obtain ⟨_,i,e⟩ := A
  exact (F s a i u e).resolve_left X

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
