module

public import MandelbrotArea.OppositeSpanSlide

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
# Families of separated ideal intervals and strip windows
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

/-- A collection of analytic holes with disjoint collars. The third
index gives an additional lifted interval for any pair of chosen ends. -/
public structure Collars (U : Set ℂ) (𝒞 : Idx → ℂ → ℂ) (Rₛ eₛ : Idx → ℝ) : Prop where
  port : ∀ i, Port U (𝒞 i) (Rₛ i) (eₛ i)
  separate : ∀ ⦃i j⦄, i ≠ j →
    Disjoint ((𝒞 i ∘ wind) '' band (eₛ i)) ((𝒞 j ∘ wind) '' band (eₛ j))
  third : ∀ i j : Idx, ∃ m : Idx, i ≠ m ∧ j ≠ m

/-- All ideal intervals of a collection, labelled only by their subsets
of the boundary circle. -/
@[expose] public def ideals (P : ℂ → ℂ) (𝒞 : Idx → ℂ → ℂ) (eₛ : Idx → ℝ) : Set (Set ℂ) :=
  {A | ∃ i u, EndLift P (𝒞 i) (eₛ i) u ∧ A = shore u}

/-- A half-open fundamental region in a horizontal band. -/
@[expose] public def window (p η : ℝ) : Set ℂ := {z | z ∈ band η ∧ z.re ∈ Ico 0 p}

/-- Open part of the physical exterior corresponding to the lower
half of a strip. -/
@[expose] public def funnel (P : ℂ → ℂ) (L R : ℂ) : Set ℂ :=
  projectStrip P L R '' band (1/2)

public theorem EndLift.ideal (a : EndLift P (𝒞 i) (eₛ i) u) :
    shore u ∈ ideals P 𝒞 eₛ := ⟨i,u,a,rfl⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
