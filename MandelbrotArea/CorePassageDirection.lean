module

public import MandelbrotArea.CorePassageMatch
public import MandelbrotArea.CorePassageChoice
public import MandelbrotArea.CorePassageRel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

public import Ray.Schwarz.Mobius
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Convex.Contractible

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.AbsMax
public import Ray.Analytic.ConjConj
public import Mathlib.Topology.Piecewise

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

public import Ray.Schwarz.SchwarzPick

public import Mathlib.MeasureTheory.Function.Jacobian

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Both directions of distinct unoriented passages can be counted
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

  {R ε : ℝ} {C u v : ℂ → ℂ}

  {δ : ℝ} {A J : Set ℂ}

  {l h₀ α β : ℝ}

  {L₀ R₀ : ℂ}

  {k a₀ : ℝ}

  {p η : ℝ}

  {L₁ R₁ L₂ R₂ : ℂ} {q p₁ q₁ : ℝ}

  {Idx : Type} {𝒞 : Idx → ℂ → ℂ} {Rₛ eₛ : Idx → ℝ} {i j : Idx}


  {H₀ H₁ : ℂ → ℝ} {A₀ : ℂ}
  {J₀ Lₛ : ℂ → ℂ}

  {G B₀ : ℂ → ℂ}
  {N T : Set ℂ} {χ : ℂ → ℝ}
  {S : Layout Idx}

namespace Passage

variable {E F G₀ : Passage S}

/-- Equivalence with both orientations allowed. -/
@[expose] public def paired (E F : Passage S) := E.related F ∨ E.related F.flip

public theorem related_refl (E : Passage S) : E.related E :=
  ⟨id,ClosedDeck.identity _,image_id _,image_id _⟩

public theorem related.symm (e : E.related F) : F.related E := by
  obtain ⟨g,b,s,t⟩ := e
  obtain ⟨f,c,v₀⟩ := b.inverse
  refine ⟨f,c,?_,?_⟩
  · rw [← s]
    exact congrArg Side.arc (E.start.back b c v₀.1)
  · rw [← t]
    exact congrArg Side.arc (E.finish.back b c v₀.1)

public theorem related.trans (e : E.related F) (l : F.related G₀) : E.related G₀ := by
  obtain ⟨g,d,s,t⟩ := e
  obtain ⟨f,b,p,q⟩ := l
  exact ⟨f ∘ g,b.comp d,by rw [image_comp,s,p],by rw [image_comp,t,q]⟩

public theorem related.flip (e : E.related F) : E.flip.related F.flip := by
  obtain ⟨g,d,s,t⟩ := e
  exact ⟨g,d,t,s⟩

public theorem paired.span (e : E.paired F) : E.span = F.span := by
  rcases e with e|e
  · exact span_eq e
  · exact (span_eq e).trans (flip_span _)

/-- The two directions of one representative of each unoriented class. -/
@[expose] public def direct (E : Passage S) (t : Bool) := if t then E.flip else E

public theorem direct_span (E : Passage S) (t : Bool) : (E.direct t).span = E.span := by
  cases t <;> simp [direct,flip_span]

public theorem direct_apart {Λ : Type} (e : Λ → Passage S)
    (h : Pairwise fun i j => ¬ (e i).paired (e j)) :
    Pairwise fun i j : Λ × Bool => ¬ ((e i.1).direct i.2).related ((e j.1).direct j.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ n r
  change ((e i).direct b).related ((e j).direct c) at r
  by_cases a : i = j
  · subst j
    cases b <;> cases c
    · exact n rfl
    · exact (e i).no_flip r
    · exact (e i).no_flip r.symm
    · exact n rfl
  apply h a
  cases b <;> cases c
  · exact Or.inl r
  · exact Or.inr r
  · exact Or.inr (by simpa [direct,flip_flip] using r.flip)
  · exact Or.inl (by simpa [direct,flip_flip] using r.flip)

end Passage

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
