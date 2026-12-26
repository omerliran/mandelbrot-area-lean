module

public import MandelbrotArea.DiskCoverBranches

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
# The open sets on a single sheet
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

public theorem Branch.sheet_bij (v : Branch P V h) : BijOn (onDisk P) (sheet h V) V := by
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨z,p,u⟩
    change P x.val ∈ V
    rwa [← u,v.right z p]
  · intro x p y q e
    apply Subtype.ext
    exact (v.left_on p).symm.trans ((congrArg h e).trans (v.left_on q))
  exact fun y i => ⟨⟨h y,v.into i⟩,⟨y,i,rfl⟩,v.right y i⟩

public theorem Branch.sheet_open_iff (v : Branch P V h) (o : IsOpen V) (t : W ⊆ V) :
    IsOpen W ↔ IsOpen (onDisk P ⁻¹' W ∩ sheet h V) := by
  have eq : onDisk P ⁻¹' W ∩ sheet h V = sheet h W := by
    ext x
    constructor
    · exact fun e => ⟨P x,e.1,v.left_on e.2⟩
    rintro ⟨y,i,p⟩
    refine ⟨?_,y,t i,p⟩
    change P x.val ∈ W
    rwa [← p,v.right y (t i)]
  rw [eq]
  constructor
  · intro q
    exact (chart_open q (v.analytic.mono t) (v.univalent.mono t)).preimage continuous_subtype_val
  intro p
  have e : Subtype.val '' sheet h W = h '' W := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x,i,rfl⟩
      exact i
    rintro _ ⟨y,i,rfl⟩
    exact ⟨⟨_,v.into (t i)⟩,⟨y,i,rfl⟩,rfl⟩
  have w : IsOpen (h '' W) := e ▸ open_disk.isOpenMap_subtype_val _ p
  have u : V ∩ h ⁻¹' (h '' W) = W := by
    refine Subset.antisymm ?_ (fun _ i => ⟨t i,mem_image_of_mem _ i⟩)
    rintro x ⟨i,y,d,l⟩
    exact v.univalent (t d) i l ▸ d
  exact u ▸ (continuousOn_open_iff o).mp v.analytic.continuousOn _ w

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
