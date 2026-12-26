module

public import KB.AttractingDisks
public import KB.Physical

/-!
# Coverage and nullity for every infinitely returning parameter

A failure of the pointwise inequality would give a physical phase
family at the same parameter. Its attracting disks have a fixed
relative size. The uniform regularity theorem gives coverage.
-/

public section

open Set Metric MeasureTheory
open MandelbrotArea.Kurik.Rate

namespace MandelbrotArea.Periods.Renorm.Coverage

theorem ample_of_phases {c : ℂ} (h : InfiniteReturns c) (P : Phases c) : Ample c := by
  obtain ⟨k, hk, hd⟩ := P.attracting_disks
  apply Stationary.ample_of_disks h hk
  intro ε he
  obtain ⟨r, hr, hr', y, n, _, hsub, ha⟩ := hd ε he
  have hin : ball y (k*r) ⊆ attracting := by
    intro u hu
    obtain ⟨z, hz, he⟩ := ha u hu
    change ‖deriv (quad u)^[n] z‖ < 1 at he
    rw [(state u z n).2.deriv] at he
    exact mem_iUnion.mpr ⟨n, z, (state u z n).1.trans hz, he⟩
  have hy := mem_ball_self (x := y) (mul_pos hk hr)
  let U : ↑components := ⟨connectedComponentIn attracting y, y, hin hy, rfl⟩
  exact ⟨r, hr, hr', U, y, subset_inter
    ((convex_ball _ _).isPreconnected.subset_connectedComponentIn hy hin) hsub⟩

theorem bounded_satellite_coverage {c : ℂ} (h : BoundedSatellite c) : Ample c := by
  obtain ⟨P⟩ := h.physical
  obtain ⟨_, _, _, _, s, _⟩ := h
  exact ample_of_phases s.infinite P

theorem infinite_returns_coverage : ∀ c : ℂ, InfiniteReturns c → Ample c := by
  intro c h
  by_contra hn
  exact hn (bounded_satellite_coverage (remaining_bounded_satellites h hn))

theorem infinite_returns_null : volume {c : ℂ | InfiniteReturns c} = 0 := by
  apply measure_mono_null _ ample_null
  intro c hc
  change InfiniteReturns c at hc
  exact ⟨hc.exceptional_mem.1, infinite_returns_coverage c hc⟩

end MandelbrotArea.Periods.Renorm.Coverage
