module

public import MandelbrotArea.HullArcBasic

/-!
# A closed subarc inside a prescribed open neighborhood
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open Visits.Rescaling.Span

variable {U : Set ℂ} {a b s : ℝ} {L : ℝ → ℂ}

public theorem aroundArc_local (c : ContinuousOn L (Icc a b)) (t : s ∈ Ioo a b)
    (o : IsOpen U) (h : L s ∈ U) :
    ∃ α β, a ≤ α ∧ α < s ∧ s < β ∧ β ≤ b ∧ L '' Icc α β ⊆ U := by
  have dom := Icc_mem_nhds t.1 t.2
  have pre : L ⁻¹' U ∈ 𝓝 s := c.continuousAt dom (o.mem_nhds h)
  obtain ⟨α, β, hs, nh, sub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem dom pre)
  have mid : s ∈ Ioo α β := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr nh
  have ab := hs.1.trans hs.2
  exact ⟨α, β, (sub (left_mem_Icc.mpr ab)).1.1, mid.1, mid.2,
    (sub (right_mem_Icc.mpr ab)).1.2, image_subset_iff.mpr (sub.trans inter_subset_right)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
