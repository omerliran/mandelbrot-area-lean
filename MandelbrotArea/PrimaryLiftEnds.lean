module

public import MandelbrotArea.PrimaryLiftMarked
public import MandelbrotArea.PrimaryLiftClip
import MandelbrotArea.PrimaryLiftLabel
import MandelbrotArea.PrimaryLiftDisks
import MandelbrotArea.DiskSystemCompact
import MandelbrotArea.SimpleSeparate
import Mathlib.Topology.Order.Basic

/-!
# Tails of marked paths in the initial pieces

Continuity places each end of the path in the piece of its mark.
Distinctness of the labels makes the choice valid for every presentation
of the endpoint, including paths that begin and end at the same mark.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m i : ℕ} {c : ℂ} {s : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ : C(I,ℂ)}

public theorem Tower.ends (h : Tower b m c ψ φ s G) (v : Horizontal (labels m c) γ) :
    ∃ t u : I, 0 < t ∧ t ≤ u ∧ u < 1 ∧ Tails m c ψ φ s G γ t u (fun _ => 0) := by
  obtain ⟨i,p,e⟩ := v.1
  obtain ⟨j,q,f⟩ := v.2.1
  have left := γ.continuous.continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (e ▸ h.marked p 0 :
      γ 0 ∈ interior (piece m c ψ φ s G i 0)))
  have right := γ.continuous.continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (f ▸ h.marked q 0 :
      γ 1 ∈ interior (piece m c ψ φ s G j 0)))
  obtain ⟨a,ha,sa⟩ := exists_Ico_subset_of_mem_nhds' left (show (0:I) < 1 from zero_lt_one)
  obtain ⟨t,pt,lt⟩ := exists_between ha.1
  obtain ⟨b,hb,sb⟩ := exists_Ioc_subset_of_mem_nhds' right (lt.trans_le ha.2)
  obtain ⟨u,lu,pu⟩ := exists_between hb.2
  refine ⟨t,u,pt,hb.1.trans lu.le,pu,⟨?_,?_⟩⟩
  · intro k r g y hy
    rw [← h.distinct p r (e.trans g)]
    exact sa ⟨bot_le,lt_of_le_of_lt hy lt⟩
  · intro k r g y hy
    rw [← h.distinct q r (f.trans g)]
    exact sb ⟨lt_of_lt_of_le lu hy,le_top⟩

public theorem Tower.disk_center (h : Tower b m c ψ φ s G) (p : i ≤ m) :
    ∃ χ, DiskMap χ (interior (piece m c ψ φ s G i 0)) ∧ χ 0 = (quad c)^[i] 0 := by
  have d := h.round p 0
  have k := h.legs.piece_compact (h.full.weak 0) h.slice p 0
  refine riemann isOpen_interior d.connected (k.isBounded.subset interior_subset)
    (h.marked p 0) ?_
  obtain ⟨χ,a⟩ := d
  exact disk_hull a

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
