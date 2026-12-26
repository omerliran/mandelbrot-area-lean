module

public import MandelbrotArea.HalfCylinderApart
public import MandelbrotArea.HalfCylinderShift
public import MandelbrotArea.HalfCylinderRatio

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
# Positive ratios distinguish the lower half-cylinders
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

/-- Two strictly positive ranks above the same physical point have
the same label and their intervals agree after the deck change. -/
public theorem Collars.positive_match (s₀ : Collars U 𝒞 Rₛ eₛ)
    (p₀ : Projection U P) (o : IsOpen U)
    (a : EndLift P (𝒞 i) (eₛ i) u) (b₀ : EndLift P (𝒞 j) (eₛ j) v)
    (d : Oriented (shore u) L₀ R₀) (e : Oriented (shore v) L₁ R₁)
    (w₀ : ClosedDeck P g) (m : z ∈ disk)
    (v₀ : 0 < rankAt L₀ R₀ z) (v₁ : 0 < rankAt L₁ R₁ (g z)) :
    i = j ∧ g '' shore u = shore v := by
  obtain ⟨v',a',_,h'⟩ := a.move (s₀.port i) p₀ w₀
  rcases s₀.apart p₀ o a' b₀ with h|h
  · exact ⟨h.1,h'.symm.trans h.2⟩
  rw [h'] at h
  obtain ⟨_,_,_,r₀⟩ := (w₀.orient a.toBank d).opposed e h
  have p : 0 < rankAt (g L₀) (g R₀) (g z) := (w₀.rank d.toEnds m).symm ▸ v₀
  exact ((r₀.lower (w₀.map.bij.mapsTo m) p.le).not_ge v₁.le).elim

/-- The open lower half-cylinders of different ends have disjoint
physical images. -/
public theorem Collars.disjoint (s₀ : Collars U 𝒞 Rₛ eₛ)
    (p₀ : Projection U P) (o : IsOpen U)
    (a : EndLift P (𝒞 i) (eₛ i) u) (b₀ : EndLift P (𝒞 j) (eₛ j) v)
    (d : Oriented (shore u) L₀ R₀) (e : Oriented (shore v) L₁ R₁)
    (r₀ : i ≠ j) :
    Disjoint (funnel P L₀ R₀) (funnel P L₁ R₁) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,h,rfl⟩ ⟨y,m,h'⟩
  have t₀ : (1:ℝ)/2 ≤ 1 := by norm_num
  have x₀ := band_thin t₀ h
  obtain ⟨g,w₀,l₀⟩ := d.exchange e.toEnds p₀ o x₀ (band_thin t₀ m) h'
  exact r₀ (s₀.positive_match p₀ o a b₀ d e w₀ (d.to_disk x₀) (d.low_pos h)
    (by rw [l₀]; exact e.low_pos m)).1

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
