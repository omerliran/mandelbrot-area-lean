module

public import MandelbrotArea.LiftedArcConnected
public import MandelbrotArea.LiftedArcAgree
public import MandelbrotArea.LiftedArcMeet
public import MandelbrotArea.LiftedArcReverse
public import MandelbrotArea.LiftedArcSeam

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

/-!
# The boundary arcs of lifted analytic collars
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

/-- A lifted annular collar, with its continuation to its boundary arc. -/
public structure EndLift (P C : ℂ → ℂ) (ε : ℝ) (u : ℂ → ℂ) : Prop
    extends Raises P (C ∘ wind) (band ε) u, Bank ε u

public theorem Port.sewn (k : Port U C R ε) (p : Projection U P)
    (l : Raises P (C ∘ wind) (band ε) u) : EndLift P C ε (seam ε u) := by
  have e := seam_eq u ε
  refine ⟨⟨?_,l.into.congr e.symm,fun z i =>
    (congrArg P (e i)).trans (l.over z i)⟩,k.bank p l⟩
  intro z i
  exact (l.analytic z i).congr
    (e.symm.eventuallyEq_of_mem ((band_open ε).mem_nhds i))

public theorem Port.has_lift (k : Port U C R ε) (p : Projection U P) (o : IsOpen U) :
    ∃ u : ℂ → ℂ, EndLift P C ε u := by
  obtain ⟨u,l⟩ := k.unroll p o
  exact ⟨_,k.sewn p l⟩

/-- Any chosen point above the annulus lies in one of the lifts. -/
public theorem Port.at_point (k : Port U C R ε) (p : Projection U P) (o : IsOpen U)
    (i : x ∈ band ε) (j : y ∈ disk) (e : P y = C (wind x)) :
    ∃ u : ℂ → ℂ, EndLift P C ε u ∧ u x = y := by
  obtain ⟨u,l,f⟩ := k.lift p o i j e
  exact ⟨_,k.sewn p l,(seam_eq _ _ i).trans f⟩

public theorem EndLift.axis_inj (l : EndLift P C ε u) (k : Port U C R ε) (p : Projection U P) :
    InjOn u axis :=
  l.inj (k.injective p l.toRaises)

public theorem EndLift.axis_deriv (l : EndLift P C ε u) (k : Port U C R ε) (p : Projection U P)
    (i : x ∈ axis) : deriv u x ≠ 0 :=
  l.simple i (k.injective p l.toRaises) (l.axis_inj k p)

/-- A deck translate of the arc is the boundary arc of a lift of the same end. -/
public theorem EndLift.move (l : EndLift P C ε u) (k : Port U C R ε) (p : Projection U P)
    (w : ClosedDeck P g) :
    ∃ v : ℂ → ℂ, EndLift P C ε v ∧ EqOn v (g ∘ u) (band ε) ∧ shore v = g '' shore u := by
  have q := k.sewn p (w.act l.toRaises)
  have e : ∀ z ∈ band ε, g (u z) = seam ε (g ∘ u) (z + ((0:ℤ):ℂ)) := by
    intro z j
    rw [Int.cast_zero,add_zero,seam_eq _ _ j]
    rfl
  exact ⟨_,q,seam_eq _ _,(l.push q.toBank w 0 e).symm⟩

public theorem EndLift.different {D : ℂ → ℂ} (l : EndLift P C ε u) (m : EndLift P D δ v)
    (b : Disjoint ((C ∘ wind) '' band ε) ((D ∘ wind) '' band δ)) :
    Disjoint (shore u) (shore v) := by
  apply l.disjoint m.toBank
  apply disjoint_left.mpr
  rintro _ ⟨x,i,rfl⟩ ⟨y,j,e⟩
  exact disjoint_left.mp b ⟨x,i,(l.over x i).symm⟩
    ⟨y,j,((m.over y j).symm.trans (congrArg P e))⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
