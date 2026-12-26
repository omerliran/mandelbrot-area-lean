module

public import MandelbrotArea.DiskCoverSheet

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
# Trivialization by the actual disjoint sections
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

/-- Every simply connected open patch in the target is evenly
covered. Index by the actual open images of the sections. -/
public theorem Projection.even (p : Projection U P)
    (o : IsOpen V) (s : IsSimplyConnected V) (b : V ⊆ U) (y : z ∈ V) :
    IsEvenlyCovered (onDisk P) z ((onDisk P) ⁻¹' {z}) := by
  let J := {T : Set disk // ∃ h, Branch P V h ∧ T = sheet h V}
  let A : J → Set disk := Subtype.val
  have cover : onDisk P ⁻¹' V ⊆ ⋃ i, A i := by
    intro x i
    obtain ⟨h,w,k⟩ := p.sections o s b x.property i
    exact mem_iUnion.mpr ⟨⟨_,h,w,rfl⟩,P x,i,k⟩
  have disj : ∀ ⦃i j : J⦄, i ≠ j → Disjoint (A i) (A j) := by
    intro i j e
    apply disjoint_left.mpr
    obtain ⟨h,d,a⟩ := i.property
    obtain ⟨g,r,c⟩ := j.property
    change A i = _ at a
    change A j = _ at c
    rw [a,c]
    intro x u v
    have q := d.meet r o s.isPathConnected.isConnected.isPreconnected u v
    apply e
    apply Subtype.ext
    exact a.trans ((congrArg (fun t : Set ℂ => Subtype.val ⁻¹' t)
      (q.image_eq)).trans c.symm)
  obtain ⟨w,m,n⟩ := show z ∈ P '' disk by rw [p.onto]; exact b y
  obtain ⟨j,_⟩ := mem_iUnion.mp (cover (show (⟨w,m⟩ : disk) ∈ onDisk P ⁻¹' V
    from (show P w ∈ V by rw [n]; exact y)))
  let _ : Nonempty J := ⟨j⟩
  let _ : TopologicalSpace J := ⊥
  let _ : DiscreteTopology J := ⟨rfl⟩
  let _ : Nonempty (ℂ → disk) := ⟨fun _ => ⟨0,center_disk⟩⟩
  have op (j : J) {W} (l : W ⊆ V) : IsOpen W ↔ IsOpen (onDisk P ⁻¹' W ∩ A j) := by
    obtain ⟨h,d,a⟩ := j.property
    change A j = _ at a
    rw [a]
    exact d.sheet_open_iff o l
  have bij (j : J) : BijOn (onDisk P) (A j) V := by
    obtain ⟨h,d,a⟩ := j.property
    change A j = _ at a
    rw [a]
    exact d.sheet_bij
  let t := IsOpen.trivializationDiscrete (f := onDisk P) A V o op
    (fun i => (bij i).injOn) (fun i => (bij i).surjOn) disj cover
  exact (IsEvenlyCovered.of_trivialization (t := t) (x := z) y).to_isEvenlyCovered_preimage

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
