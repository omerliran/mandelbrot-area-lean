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
# Undoing the bounded coordinate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

/-- Projecting onto a bounded coordinate image suffices. Every simply
connected open test transfers through the coordinate. -/
public theorem Projection.undo (h : Projection (φ '' U) P) (o : IsOpen U)
    (d : AnalyticOnNhd ℂ φ U) (k : InjOn φ U) :
    Projection U (invFunOn φ U ∘ P) := by
  let ψ := invFunOn φ U
  have b : BijOn φ U (φ '' U) := k.bijOn_image
  have q : MapsTo ψ (φ '' U) U := b.surjOn.mapsTo_invFunOn
  have z : LeftInvOn ψ φ U := k.leftInvOn_invFunOn
  have t : RightInvOn ψ φ (φ '' U) := b.invOn_invFunOn.2
  refine ⟨(chart_inverse o d k).comp h.analytic h.into,?_,?_⟩
  · rw [image_comp,h.onto]
    refine Subset.antisymm q.image_subset ?_
    exact fun x i => ⟨φ x,mem_image_of_mem _ i,z i⟩
  intro V a s j x i l
  have y : P x ∈ φ '' V := ⟨ψ (P x),l,t (h.into i)⟩
  obtain ⟨g,u,r⟩ := h.sections (chart_open a (d.mono j) (k.mono j))
    (chart_simple a (d.mono j) (k.mono j) s) (image_mono j) i y
  have m : MapsTo φ V (φ '' V) := mapsTo_image _ _
  refine ⟨g ∘ φ,⟨u.analytic.comp (d.mono j) m,u.into.comp m,?_⟩,?_⟩
  · intro w hw
    change ψ (P (g (φ w))) = w
    rw [u.right _ (m hw),z (j hw)]
  change g (φ (ψ (P x))) = x
  rw [t (h.into i),r]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
