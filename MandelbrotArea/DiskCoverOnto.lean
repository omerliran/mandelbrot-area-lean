module

public import MandelbrotArea.DiskCoverBasic
import Mathlib.Topology.Connected.Clopen

/-!
# Sections give surjectivity onto a connected target
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {U : Set ℂ} {P : ℂ → ℂ}

/-- Each small ball in the target that meets the image is contained in the image. -/
public theorem Sections.onto (q : Sections U P) (o : IsOpen U) (s : IsPreconnected U)
    (v : MapsTo P disk U) : P '' disk = U := by
  refine Subset.antisymm v.image_subset ?_
  intro z hz
  refine s.induction₂' (fun x y => x ∈ P '' disk → y ∈ P '' disk) ?_
    (fun _ _ _ _ _ _ a b => b ∘ a) (v center_disk) hz ⟨_,center_disk,rfl⟩
  intro y hy
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp o y hy
  have m : y ∈ ball y r := mem_ball_self pos
  have := (convex_ball y r).contractibleSpace ⟨_,m⟩
  have fill : ∀ {u w}, u ∈ ball y r → w ∈ ball y r → u ∈ P '' disk → w ∈ P '' disk := by
    rintro _ w hu hw ⟨x,p,rfl⟩
    obtain ⟨g,b,_⟩ := q isOpen_ball (by unfold IsSimplyConnected; infer_instance) sub p hu
    exact ⟨g w,b.into hw,b.right w hw⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y pos)] with w hw
  exact ⟨fill m hw,fill hw m⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
