module

public import KB.PhasePrefix
public import KB.Residual

/-!
# Phase partitions in the original plane for the residual parameters

The argument needs only one fixed hybrid restriction. No parameter
coordinate or measure estimate is transported through that restriction.
-/

public section

open Set MeasureTheory
open MandelbrotArea.Kurik.Rate

namespace MandelbrotArea.Periods.Renorm.Coverage

theorem BoundedSatellite.physical {c : ℂ} (h : BoundedSatellite c) :
    Nonempty (Phases c) := by
  obtain ⟨_, _, _, _, _, hp, ⟨_, _, _, _, _, D⟩, _, _, _, _, _, _, _, F⟩ := h.geometry
  exact phases_of_prefix hp D F

theorem uncovered_physical {c : ℂ} (h : InfiniteReturns c) (hc : ¬ Ample c) :
    c ∈ frontier M ∧ Nonempty (Phases c) := by
  have b := remaining_bounded_satellites h hc
  exact ⟨b.geometry.1, b.physical⟩

theorem infinite_volume_eq_physical :
    volume {c : ℂ | InfiniteReturns c} =
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ frontier M ∧ Nonempty (Phases c)} := by
  apply le_antisymm
  · have sub : {c : ℂ | InfiniteReturns c} ⊆
        {c : ℂ | InfiniteReturns c ∧ c ∈ frontier M ∧ Nonempty (Phases c)} ∪
        {c : ℂ | c ∈ M ∧ Ample c} := by
      intro c hc
      change InfiniteReturns c at hc
      by_cases he : Ample c
      · exact Or.inr ⟨hc.exceptional_mem.1, he⟩
      · exact Or.inl ⟨hc, uncovered_physical hc he⟩
    exact (measure_mono sub).trans ((measure_union_le _ _).trans (by rw [ample_null, add_zero]))
  · exact measure_mono (fun _ h => h.1)

end MandelbrotArea.Periods.Renorm.Coverage
