module

public import MandelbrotArea.HalfCylinderBasic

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

/-!
# Matching two preimages by one deck change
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

/-- A physical coincidence is implemented by a single automorphism
of the closed disk. -/
public theorem Projection.closed_transitive (p₀ : Projection U P) (o : IsOpen U)
    (m : x ∈ disk) (n : y ∈ disk) (e : P y = P x) :
    ∃ g : ℂ → ℂ, ClosedDeck P g ∧ g x = y := by
  obtain ⟨g,w,d⟩ := p₀.transitive o m n e
  obtain ⟨h,v₀,f₀⟩ := w.extend
  exact ⟨h,v₀,(f₀ m).trans d⟩

public theorem Ends.exchange (d : Ends L₀ R₀) (e : Ends L₁ R₁)
    (p₀ : Projection U P) (o : IsOpen U) (m : x ∈ band 1) (n : y ∈ band 1)
    (s₀ : projectStrip P L₁ R₁ y = projectStrip P L₀ R₀ x) :
    ∃ g : ℂ → ℂ, ClosedDeck P g ∧ g (unchannel L₀ R₀ x) = unchannel L₁ R₁ y := by
  rw [e.project p₀ n,d.project p₀ m] at s₀
  exact p₀.closed_transitive o (d.to_disk m) (e.to_disk n) s₀

public theorem Collars.invariant (d : Collars U 𝒞 Rₛ eₛ) (p₀ : Projection U P)
    (w₀ : ClosedDeck P g) (m : A ∈ ideals P 𝒞 eₛ) :
    g '' A ∈ ideals P 𝒞 eₛ := by
  obtain ⟨i,u,a,rfl⟩ := m
  obtain ⟨v,t,_,h⟩ := a.move (d.port i) p₀ w₀
  exact ⟨i,v,t,h.symm⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
