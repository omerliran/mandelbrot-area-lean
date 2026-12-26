module

public import MandelbrotArea.DiskShortBasic

/-!
# A uniform time bound for remaining in a disk collar
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a : ℂ} {C : ℂ → ℂ} {M U : Set ℂ} {D : ℂ → Set ℂ} {L : ℝ → ℂ}

public theorem DiskCollar.short (d : DiskCollar M D a U C)
    (k : IsCompact (D a)) (c : ContinuousOn L (Icc 0 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 1 → L α ∈ D a →
      β-α < ε → ∀ t ∈ Icc α β, L t ∈ U := by
  have op : IsOpen U := by
    rw [← d.chart.diskMap.bij.image_eq]
    exact d.chart.diskMap.openImage disk isOpen_ball Subset.rfl
  obtain ⟨δ,p,sub⟩ := k.exists_thickening_subset_open op d.contains
  obtain ⟨ε,e,b⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous c) δ p
  refine ⟨ε,e,?_⟩
  intro α β l h r m v t w
  apply sub
  refine mem_thickening_iff.mpr ⟨L α,m,b t (Icc_subset_Icc l r w) α ⟨l,h.trans r⟩ ?_⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr w.1)]
  exact lt_of_le_of_lt (sub_le_sub_right w.2 α) v

end MandelbrotArea.Periods.Renorm.Coverage.Surface
