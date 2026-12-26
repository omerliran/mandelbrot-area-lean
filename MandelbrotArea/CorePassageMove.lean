module

public import MandelbrotArea.CorePassageBasic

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
# Ideal intervals determine sides and carry the deck action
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

namespace Side

variable {X Y : Side S}

/-- A side is determined by its ideal interval. -/
public theorem arc_ext (e : X.arc = Y.arc) : X = Y := by
  obtain ⟨b,h,m⟩ := X.outside
  obtain ⟨i,u,a,r⟩ := X.ideal
  have l := X.orient
  have k := Y.orient
  rw [r] at l m
  rw [← e,r] at k
  obtain ⟨s,t⟩ := a.toBank.ordered_unique l k h m
  cases X
  cases Y
  simp only at e s t
  subst_vars
  rfl

public theorem arc_meet (i : z ∈ X.arc) (j : z ∈ Y.arc) : X = Y := by
  apply arc_ext
  by_contra d
  exact disjoint_left.mp (X.apart Y d) (subset_closure i) (subset_closure j)

public theorem action (X : Side S) (d : ClosedDeck S.proj g) :
    Oriented (g '' X.arc) (g X.left) (g X.right) := by
  obtain ⟨i,u,a,r⟩ := X.ideal
  have l := X.orient
  rw [r] at l ⊢
  exact d.orient a.toBank l

/-- Action of a deck transformation on an oriented lifted end. -/
@[expose] public def move (X : Side S) (d : ClosedDeck S.proj g) : Side S :=
  ⟨g '' X.arc,g X.left,g X.right,S.collars.invariant S.cover d X.ideal,X.action d⟩

public theorem move_rank (X : Side S) (d : ClosedDeck S.proj g) (m : z ∈ disk) :
    (X.move d).rank (g z) = X.rank z := d.rank X.orient.toEnds m

public theorem back (X : Side S) (d : ClosedDeck S.proj g) (k : ClosedDeck S.proj f)
    (a : LeftInvOn f g (closedBall (0:ℂ) 1)) : (X.move d).move k = X := by
  apply arc_ext
  change f '' (g '' X.arc) = X.arc
  rw [← image_comp]
  exact (image_congr (show EqOn (f ∘ g) id X.arc from fun _ i => a (X.bound i))).trans (image_id _)

end Side

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
