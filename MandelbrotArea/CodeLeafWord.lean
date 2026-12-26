module

public import MandelbrotArea.CodeLeafBasic

/-!
# Recording a complete leaf at an earlier level of marks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a b : ℂ} {P : ℂ ≃ₜ ℂ} {m n h j k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {ω : List C(I,ℂ)} {d : DiskFrames (markSet m x P h) D χ}

public theorem CodeLeaf.refine_marks (v : CodeLeaf d a b ω L)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (u : j ≤ h) (l : a ∈ labels m x) (r : b ∈ labels m x) :
    ∃ ω', PhysicalWord d (markSet_mono z.cycle u) v.continuous 0 a 1 b ω' := by
  obtain ⟨_,w,_⟩ := v.choose_spec
  obtain ⟨left,right,le⟩ := w.ends
  exact record_word d (markSet_mono z.cycle u) (z.cycle.count z.pos j).1 v.continuous
    ⟨left.time,labels_subset_markSet z.cycle j l,left.point⟩
    ⟨right.time,labels_subset_markSet z.cycle j r,right.point⟩ le

end MandelbrotArea.Periods.Renorm.Coverage.Surface
