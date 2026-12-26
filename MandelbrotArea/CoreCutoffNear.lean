module

public import MandelbrotArea.CoreCutoffBasic
import MandelbrotArea.DiskCoverPatch
import MandelbrotArea.StripCollarMain
import MandelbrotArea.StripCollarWind

/-!
# An open neighborhood of each closed hole misses the core
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {z : ℂ}

public theorem Layout.holes_near (S : Layout Idx) (m : z ∈ S.regionᶜ) : S.coreᶜ ∈ 𝓝 z := by
  rw [S.holes] at m
  obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp m
  have port := S.collars.port i
  obtain ⟨δ, pos, le, low⟩ := (S.turn i).thin (S.endLift i).toBank (half_pos one_pos)
  let r := Real.exp (2 * π * δ)
  have p : 0 < 2 * π := mul_pos zero_lt_two Real.pi_pos
  have large : 1 < r := Real.one_lt_exp_iff.mpr (mul_pos p pos)
  have sub : ball (0:ℂ) r ⊆ ball 0 (S.radius i) :=
    ball_subset_ball ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left le p.le)).trans port.room)
  have op := chart_open isOpen_ball (port.analytic.mono sub) (port.inj.mono sub)
  refine mem_of_superset (op.mem_nhds ⟨x, closedBall_subset_ball large hx, rfl⟩) ?_
  rintro _ ⟨y, hy, rfl⟩ core
  have out : 1 < ‖y‖ := lt_of_not_ge fun j => port.missing y j core.1
  obtain ⟨t, ht, rfl⟩ := wind_band out (mem_ball_zero_iff.mp hy)
  exact core.2 (mem_iUnion.mpr ⟨i, _, low ht,
    (S.turn i).project_adjust S.cover (S.endLift i) (band_thin le ht)⟩)

public theorem Layout.core_closed (S : Layout Idx) : IsClosed S.core := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro z m
  by_cases a : z ∈ S.region
  · have u : z ∈ ⋃ i, S.lower i := by_contra fun n => m ⟨a, n⟩
    exact mem_of_superset ((isOpen_iUnion S.lower_open).mem_nhds u) fun _ j h => h.2 j
  exact S.holes_near a

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
