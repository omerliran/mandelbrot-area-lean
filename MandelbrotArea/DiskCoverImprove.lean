module

public import MandelbrotArea.DiskCoverSquare
public import MandelbrotArea.DiskCoverDegree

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
# Removing a forbidden value by a ramified change of variable
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

/-- A trial going outside U improves by inserting a degree-two map
ramified over a point that no section visits. -/
public theorem Trial.improve (h : Trial U P) (l : c ∈ disk) (q : P (c^2) ∉ U) :
    Trial U (P ∘ twin c) := by
  obtain ⟨d,v,w⟩ := twin.basic l
  refine ⟨h.analytic.comp d v,h.into.comp v,by rw [comp_apply,w,h.fix],?_⟩
  intro V o s k x p y
  obtain ⟨u,j,e⟩ := h.sections o s k (v p) y
  have outside (z : ℂ) (m : z ∈ V) : u z ≠ c^2 := by
    intro b
    apply q
    rw [← b,j.right z m]
    exact k m
  obtain ⟨g,a,b,f,i⟩ := twin.lift l o s j.analytic j.into outside p y e
  refine ⟨g,⟨a,b,?_⟩,i⟩
  exact fun z m => by rw [comp_apply,f z m,j.right z m]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
