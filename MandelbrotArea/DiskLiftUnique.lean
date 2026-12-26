module

public import MandelbrotArea.DiskLiftAnalytic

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
# Holomorphic lifts are determined at one point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

/-- Holomorphic lifts over a connected patch are determined at a point. -/
public theorem Raises.unique (v : Raises P f V g) (w : Raises P f V h)
    (p : Projection U P) (o : IsOpen U) (k : IsOpen V) (s : IsPreconnected V)
    (i : x ∈ V) (e : g x = h x) : EqOn g h V := by
  obtain ⟨W,b,d⟩ := p.local_inj o (v.into i)
  have a : W ∈ 𝓝 (h x) := by rwa [← e]
  apply v.analytic.eqOn_of_preconnected_of_eventuallyEq w.analytic s i
  filter_upwards [k.mem_nhds i,(v.analytic _ i).continuousAt b,
    (w.analytic _ i).continuousAt a] with z j r t
  exact d r t ((v.over z j).trans (w.over z j).symm)

/-- Deck maps act freely. -/
public theorem Deck.same (v : Deck P g) (w : Deck P h)
    (p : Projection U P) (o : IsOpen U) (i : x ∈ disk) (e : g x = h x) :
    EqOn g h disk :=
  v.raises.unique w.raises p o open_disk disk_simple.isPathConnected.isConnected.isPreconnected i e

public theorem Raises.trivial (P : ℂ → ℂ) : Raises P P disk id :=
  ⟨fun _ _ => analyticAt_id,fun _ i => i,fun _ _ => rfl⟩

public theorem Raises.compose (v : Raises P P disk g) (w : Raises P P disk h) :
    Raises P P disk (g ∘ h) :=
  ⟨v.analytic.comp w.analytic w.into,v.into.comp w.into,
    fun z i => (v.over _ (w.into i)).trans (w.over z i)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
