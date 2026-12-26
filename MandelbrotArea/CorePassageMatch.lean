module

public import MandelbrotArea.CorePassageCore
public import MandelbrotArea.CorePassageFoot
public import MandelbrotArea.CorePassageFree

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
# Each selected region embeds and distinct ordered classes are disjoint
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

variable {E F : Passage S}

/-- Coinciding projected points force both ordered endpoints to match
by one and the same deck transformation. -/
public theorem coincide (h : E.selects x) (j : F.selects y)
    (e : E.start.chart x = F.start.chart y) :
    ∃ g : ℂ → ℂ, ClosedDeck S.proj g ∧
      g (E.start.lift x) = F.start.lift y ∧
      g '' E.start.arc = F.start.arc ∧ g '' E.finish.arc = F.finish.arc := by
  obtain ⟨g,d,k⟩ := E.start.orient.exchange F.start.orient.toEnds S.cover S.domain h.1 j.1 e.symm
  change g (E.start.lift x) = F.start.lift y at k
  have l := E.start.into h.1
  have b := Side.move_wins d l h.2.1
  rw [k] at b
  have c := Side.win_unique b j.2.1
  have e₁ : (E.start.move d).foot (g (E.start.lift x)) ∈ (E.finish.move d).arc := by
    rw [E.start.foot_move d l]
    exact mem_image_of_mem g h.2.2.2
  rw [c,k] at e₁
  exact ⟨g,d,k,congrArg Side.arc c,congrArg Side.arc (Side.arc_meet e₁ j.2.2.2)⟩

public theorem related_of_eq (h : E.selects x) (j : F.selects y)
    (e : E.start.chart x = F.start.chart y) : E.related F := by
  obtain ⟨g,d,-,a,b⟩ := coincide h j e
  exact ⟨g,d,a,b⟩

/-- Even two lifts of a single physical hole have no multiplicity in
this strip region. -/
public theorem injective (E : Passage S) : InjOn E.start.chart {z | E.selects z} := by
  intro x h y j e
  obtain ⟨g,d,k,a,b⟩ := coincide h j e
  have t : g (E.start.lift x) = E.start.lift x :=
    E.free d (.inl ⟨a,b⟩) (ball_subset_closedBall (E.start.into h.1))
  exact E.start.orient.inverse.2.injOn h.1 j.1 (t.symm.trans k)

public theorem apart (h : ¬ E.related F) :
    Disjoint (E.start.chart '' {z | E.selects z}) (F.start.chart '' {z | F.selects z}) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,j,rfl⟩ ⟨y,m,e⟩
  exact h (related_of_eq j m e.symm)

end Passage

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
