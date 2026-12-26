module

public import MandelbrotArea.CoreCutoffMain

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
# Choosing the closest lifted end and identifying its opposite arc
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

/-- One lifted end of the surface with its oriented ideal interval. -/
public structure Side (S : Layout Idx) where
  arc : Set ℂ
  left : ℂ
  right : ℂ
  ideal : arc ∈ ideals S.proj S.chart S.height
  orient : Oriented arc left right

@[expose] public def Layout.side (S : Layout Idx) (i : Idx) : Side S :=
  ⟨shore (S.lift i),S.left i,S.right i,(S.endLift i).ideal,(S.turn i).ordered⟩

namespace Side

variable (X : Side S)

@[expose] public def coord := target X.left X.right
@[expose] public def rank := rankAt X.left X.right
@[expose] public def lift := unchannel X.left X.right
@[expose] public def chart := projectStrip S.proj X.left X.right

/-- Unique maximal rank at a given point of the covering disk. -/
@[expose] public def wins (z : ℂ) : Prop :=
  ∀ Y : Side S, Y.arc ≠ X.arc → Y.rank z < X.rank z

/-- The endpoint on the opposite half-axis at the same radius. -/
@[expose] public def foot (z : ℂ) : ℂ := source X.left X.right (-(‖X.coord z‖:ℂ))

public theorem apart (Y : Side S) (d : X.arc ≠ Y.arc) :
    Disjoint (closure X.arc) (closure Y.arc) :=
  S.collars.closed_apart S.cover S.domain X.ideal Y.ideal d

public theorem cover (a : z ∈ band 1) : X.chart z = S.proj (X.lift z) :=
  X.orient.project S.cover a

public theorem into : MapsTo X.lift (band 1) disk := X.orient.to_disk

public theorem lifted (a : z ∈ band 1) : X.coord (X.lift z) = unfoldLevel z :=
  X.orient.back (unfold_up a).le

public theorem outside : ∃ b : ℂ, ‖b‖ = 1 ∧ b ∉ closure X.arc := by
  obtain ⟨i,u,a,r⟩ := X.ideal
  obtain ⟨j,h,-⟩ := S.collars.third i i
  have d := (S.collars.apart S.cover S.domain a (S.endLift j)).resolve_left (fun e => h e.1)
  refine ⟨S.right j,(S.turn j).ordered.right,?_⟩
  rw [r]
  exact fun m => disjoint_left.mp d m (S.turn j).ordered.right_mem.1

public theorem bound : X.arc ⊆ closedBall (0:ℂ) 1 := by
  obtain ⟨_,_,a,r⟩ := X.ideal
  rw [r]
  exact a.toBank.bound.trans sphere_subset_closedBall

end Side

/-- An ordered pair of distinct lifted ends and its opposite interval.
The same physical hole is allowed at both ends. -/
public structure Passage (S : Layout Idx) where
  start : Side S
  finish : Side S
  different : start.arc ≠ finish.arc
  near : ℝ
  far : ℝ
  factor : ℝ
  data : Opposite start.left start.right finish.left finish.right near far factor

namespace Passage

@[expose] public def span (E : Passage S) := reach E.near E.far

@[expose] public def flip (E : Passage S) : Passage S :=
  ⟨E.finish,E.start,Ne.symm E.different,E.factor,E.factor*E.far/E.near,E.near,E.data.swap⟩

@[expose] public def related (E F : Passage S) : Prop :=
  ∃ g : ℂ → ℂ, ClosedDeck S.proj g ∧
    g '' E.start.arc = F.start.arc ∧ g '' E.finish.arc = F.finish.arc

/-- The starting arc wins, while the opposite foot belongs to the
specified second arc. -/
@[expose] public def selects (E : Passage S) (z : ℂ) : Prop :=
  z ∈ band 1 ∧ E.start.wins (E.start.lift z) ∧
    E.start.rank (E.start.lift z) < 0 ∧ E.start.foot (E.start.lift z) ∈ E.finish.arc

public theorem flip_span (E : Passage S) : E.flip.span = E.span := E.data.symmetry

end Passage

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
