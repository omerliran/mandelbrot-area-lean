module

public import MandelbrotArea.DiskCoverPatch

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
# Disjoint analytic sections over a common patch
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

/-- The projected function on the open unit disk as a topological space. -/
@[expose] public def onDisk (P : ℂ → ℂ) : disk → ℂ := fun z => P z

/-- One sheet in the disk subtype. -/
@[expose] public def sheet (h : ℂ → ℂ) (V : Set ℂ) : Set disk :=
  Subtype.val ⁻¹' (h '' V)

public theorem Branch.left (v : Branch P V h) : LeftInvOn P h V :=
  fun _ e => v.right _ e

public theorem Branch.univalent (v : Branch P V h) : InjOn h V := v.left.injOn

public theorem Branch.open_sheet (v : Branch P V h) (o : IsOpen V) :
    IsOpen (h '' V) := chart_open o v.analytic v.univalent

public theorem Branch.left_on (v : Branch P V h) (e : z ∈ h '' V) : h (P z) = z := by
  obtain ⟨y,u,rfl⟩ := e
  rw [v.right y u]

/-- Any sheet meeting another over a connected patch agrees with it. -/
public theorem Branch.meet (v : Branch P V h) (w : Branch P V g) (o : IsOpen V)
    (s : IsPreconnected V) (y : z ∈ h '' V) (b : z ∈ g '' V) : EqOn h g V := by
  obtain ⟨x,u,rfl⟩ := b
  apply v.analytic.eqOn_of_preconnected_of_eventuallyEq w.analytic s u
  filter_upwards [o.eventually_mem u,(w.analytic x u).continuousAt.eventually
    ((v.open_sheet o).eventually_mem y)] with a i j
  simpa only [w.right a i] using v.left_on j

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
