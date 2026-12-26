module

public import MandelbrotArea.DiskCoverMain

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
# Lifts and deck maps on the disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

/-- A holomorphic lift of a specified map on its open domain. -/
public structure Raises (P f : ℂ → ℂ) (V : Set ℂ) (g : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g V
  into : MapsTo g V disk
  over : ∀ z ∈ V, P (g z) = f z

/-- A deck transformation of a disk projection. Only its values on
the open disk are specified here. -/
public structure Deck (P g : ℂ → ℂ) : Prop where
  map : DiskMap g disk
  over : ∀ z ∈ disk, P (g z) = P z

public theorem disk_simple : IsSimplyConnected disk := by
  have := (convex_ball (0:ℂ) 1).contractibleSpace ⟨0,center_disk⟩
  unfold IsSimplyConnected disk
  infer_instance

public theorem Deck.raises (g₀ : Deck P g) : Raises P P disk g :=
  ⟨g₀.map.analytic,g₀.map.bij.mapsTo,g₀.over⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
