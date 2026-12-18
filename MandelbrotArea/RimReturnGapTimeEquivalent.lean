module

public import MandelbrotArea.RimReturnGapTimeUniform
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
# An equivalence for vanishing relative gaps at one radius factor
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

@[expose] public def Often (P : ℕ → Prop) (c : ℂ) (B : ℝ)
    (A : ℂ → ℕ → ℕ → ℝ → Prop) : Prop :=
  ∃ L : ℝ, 1 ≤ L ∧ ∀ m : ℕ, 0 < m →
    ∃ᶠ n in atTop, P n ∧ Shielded c n B ∧ A c n m L

variable {P : ℕ → Prop}

public theorem Often.last (h : Often P c B Early) (s : c ∉ attracting) (b : 1 ≤ B) :
    Often P c B Last := by
  obtain ⟨T,t,H⟩ := h
  obtain ⟨L,l,F⟩ := forward b t
  refine ⟨L,l,?_⟩
  intro m p
  exact (H m p).mono (fun _ w ↦ ⟨w.1,w.2.1,F s w.2.1 p w.2.2⟩)

public theorem Often.neighbors (h : Often P c B Last) :
    Often P c B Neighbors := by
  obtain ⟨T,t,H⟩ := h
  exact ⟨T,t,fun m p ↦ (H m p).mono (fun _ w ↦ ⟨w.1,w.2.1,w.2.2.neighbors t⟩)⟩

public theorem Often.early (h : Often P c B Neighbors) (s : c ∉ attracting) (b : 1 ≤ B) :
    Often P c B Early := by
  obtain ⟨T,t,H⟩ := h
  by_contra k
  obtain ⟨q,p,e⟩ : ∃ q : ℕ, 0 < q ∧ ∀ᶠ n in atTop,
      ¬(P n ∧ Shielded c n B ∧ Early c n q (16*T)) := by
    by_contra! a
    apply k
    refine ⟨16*T,by linarith only [t],?_⟩
    intro m p
    simpa only [not_eventually,not_not] using a m p
  obtain ⟨L,l,F⟩ := backward b t p
  apply k
  refine ⟨L,l,?_⟩
  intro m u
  apply ((H m u).and_eventually e).mono
  rintro n ⟨⟨w,a,z⟩,v⟩
  exact ⟨w,a,(F s a z).resolve_left (fun x ↦ v ⟨w,a,x⟩)⟩

public theorem Often.iff (s : c ∉ attracting) (b : 1 ≤ B) :
    Often P c B Early ↔ Often P c B Neighbors :=
  ⟨fun h ↦ (h.last s b).neighbors,fun h ↦ h.early s b⟩

public theorem Often.of_many (h : Often P c B Many) (s : c ∉ attracting) (b : 1 ≤ B) :
    Often P c B Early := by
  obtain ⟨T,t,H⟩ := h
  apply Often.early _ s b
  refine ⟨T,t,?_⟩
  intro m u
  apply (H m u).mono
  rintro n ⟨w,a,I,R,l⟩
  obtain ⟨i,x,j,y,o,k⟩ := bins (fun i e ↦ (R i e).1) u l
  exact ⟨w,a,i,j,o,(R _ y).1,k,(R _ x).2,(R _ y).2⟩

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
