module

public import MandelbrotArea.CommonReturnBasic

/-!
# Backward invariance on the common filled set

The image of the common filled set is compact. Inside that set it
coincides with the image of the open overlap of the two sources.
When the intersection is connected this gives a common preimage of
every point there. Symmetry supplies the other preimage.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {E V U W : Set ℂ} {g f : ℂ → ℂ}

/-- Openness holds on the source even in the absence of any regularity
of the model outside this disk. -/
public theorem Model.open_image (h : Model f E V) (o : IsOpen W) (v : W ⊆ E) :
    IsOpen (f '' W) := by
  obtain ⟨ψ,φ,s,t,_,e⟩ := h.quad.degree_two
  let A := disk ∩ ψ ⁻¹' W
  have a : IsOpen A := s.analytic.continuousOn.isOpen_inter_preimage isOpen_ball o
  have sq : IsOpenMap (fun z : ℂ ↦ z^2) := by
    simpa only [iterate_one,show MandelbrotArea.quad (0:ℂ) = fun z : ℂ ↦ z^2 by funext z; simp [MandelbrotArea.quad]]
      using iterate_open 0 1
  have eq : f '' W = φ '' ((fun z : ℂ ↦ z^2) '' A) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨z,hz,rfl⟩ := s.bij.surjOn (v hx)
      exact ⟨z^2,⟨z,⟨hz,hx⟩,rfl⟩,(e z hz).symm⟩
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨ψ z,hz.2,e z hz.1⟩
  rw [eq]
  exact t.openImage _ (sq A a) (image_subset_iff.mpr fun _ hz ↦ disk_square hz.1)

/-- Every inverse branch in the first filled set takes the intersection
back into the second filled set. -/
public theorem Model.common_back (h : Model f E V) (k : Model g U W) (a : EqOn f g (E ∩ U))
    (p : IsPreconnected (filled f E ∩ filled g U)) :
    ∀ x ∈ filled f E, f x ∈ filled g U → x ∈ filled g U := by
  let L := filled f E ∩ filled g U
  have sub : L ⊆ E ∩ U := inter_subset_inter h.inside k.inside
  have closed : IsClosed (f '' L) :=
    ((h.compact.inter k.compact).image_of_continuousOn
      (h.quad.analytic.continuousOn.mono (sub.trans inter_subset_left))).isClosed
  have hit : f 0 ∈ L := ⟨h.value,by rw [a ⟨h.mem,k.mem⟩]; exact k.value⟩
  have onto : L ⊆ f '' L := by
    intro y hy
    by_contra miss
    have cover : L ⊆ f '' (E ∩ U) ∪ (f '' L)ᶜ := by
      intro w _
      by_cases m : w ∈ f '' L
      · exact Or.inl (image_mono sub m)
      exact Or.inr m
    have op := h.open_image (h.quad.open_source.inter k.quad.open_source) inter_subset_left
    obtain ⟨_,hv,⟨z,hz,rfl⟩,bad⟩ := p _ _ op closed.isOpen_compl cover
      ⟨f 0,hit,0,⟨h.mem,k.mem⟩,rfl⟩ ⟨y,hy,miss⟩
    exact bad ⟨z,⟨h.back hz.1 hv.1,k.back hz.2 (by rw [← a hz]; exact hv.2)⟩,rfl⟩
  intro x hx hy
  obtain ⟨z,hz,e⟩ := onto ⟨h.forward hx,hy⟩
  rcases h.fiber x (h.inside hx) z (h.inside hz.1) e.symm with rfl|rfl
  · exact hz.2
  obtain ⟨u,v⟩ := k.neg z (k.inside hz.2)
  exact k.back u (by rw [v]; exact k.forward hz.2)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
