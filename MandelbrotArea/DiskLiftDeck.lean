module

public import MandelbrotArea.DiskLiftRaise
public import MandelbrotArea.DiskLiftUnique
public import MandelbrotArea.DiskLiftInverse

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

/-!
# The action is free, transitive on fibers and discrete
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

/-- Any lift of the projection back to its own disk is automatically
a deck transformation. -/
public theorem Raises.deck (v : Raises P P disk g) (p : Projection U P) (o : IsOpen U) :
    Deck P g := by
  obtain ⟨h,k,e⟩ := p.lift o open_disk disk_simple p.analytic p.into (v.into center_disk)
    center_disk (v.over _ center_disk).symm
  have l := (k.compose v).unique (Raises.trivial P) p o open_disk
    disk_simple.isPathConnected.isConnected.isPreconnected center_disk e
  have r := (v.compose k).unique (Raises.trivial P) p o open_disk
    disk_simple.isPathConnected.isConnected.isPreconnected (v.into center_disk) (congrArg g e)
  have d : LeftInvOn h g disk := fun _ i => l i
  have b : BijOn g disk disk :=
    ⟨v.into,d.injOn,fun y i => ⟨h y,k.into i,r i⟩⟩
  exact ⟨⟨v.analytic,b,fun _ j s => chart_open j (v.analytic.mono s) (b.injOn.mono s)⟩,v.over⟩

/-- Deck transformations act transitively on each fiber. -/
public theorem Projection.transitive (p : Projection U P) (o : IsOpen U)
    (i : x ∈ disk) (a : y ∈ disk) (e : P y = P x) :
    ∃ g : ℂ → ℂ, Deck P g ∧ g x = y := by
  obtain ⟨g,d,k⟩ := p.lift o open_disk disk_simple p.analytic p.into i a e
  exact ⟨g,d.deck p o,k⟩

/-- Small displacement of even one point forces a deck transformation
to be the identity on the whole disk. -/
public theorem Projection.discrete (p : Projection U P) (o : IsOpen U) (i : x ∈ disk) :
    ∃ r > 0, ∀ ⦃g⦄, Deck P g → dist (g x) x < r → EqOn g id disk := by
  obtain ⟨W,k,j⟩ := p.local_inj o i
  obtain ⟨r,b,v⟩ := Metric.mem_nhds_iff.mp k
  refine ⟨r,b,fun g d h => ?_⟩
  exact d.raises.unique (Raises.trivial P) p o open_disk
    disk_simple.isPathConnected.isConnected.isPreconnected i
    (j (v (mem_ball.mpr h)) (mem_of_mem_nhds k) (d.over _ i))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
