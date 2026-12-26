module

public import MandelbrotArea.DiskLiftAnalytic
public import MandelbrotArea.DiskLiftContinuous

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
# Holomorphic lifting with the initial value prescribed
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

/-- Prescribe one inverse image in the disk and lift a holomorphic
map on a simply connected domain to that sheet. -/
public theorem Projection.lift (p : Projection U P) (o : IsOpen U)
    (d : IsOpen V) (s : IsSimplyConnected V) (c : AnalyticOnNhd ℂ f V)
    (k : MapsTo f V U) (i : x ∈ V) (a : y ∈ disk) (e : P y = f x) :
    ∃ g : ℂ → ℂ, Raises P f V g ∧ g x = y := by
  obtain ⟨g,u,b,m,q⟩ := p.cont_lift o d s c.continuousOn k i a e
  refine ⟨g,⟨?_,b,m⟩,q⟩
  intro z l
  exact p.through o (b l) (u.continuousAt (d.mem_nhds l))
    ((c z l).congr ((d.eventually_mem l).mono fun _ w => (m _ w).symm))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
