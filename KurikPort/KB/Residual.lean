module

public import KB.Bounded
public import KB.Coverage

/-!
# Bounded-ratio geometry at an uncovered parameter

The initial period is the first child of the satellite nest. The estimates
on the shifted bushes are at the straightened parameter. The fixed hybrid
restriction connects it to the original parameter.
-/

public section

open Set Filter Function MeasureTheory Metric
open scoped Classical

namespace MandelbrotArea.Periods.Renorm.Coverage

private lemma kurik_set : MLC.M = M := by
  ext c
  change Bornology.IsBounded (Set.range fun n : ℕ => (MLC.f c)^[n] 0) ↔ _
  rw [isBounded_iff_forall_norm_le]
  simp only [Set.forall_mem_range]
  rfl

/-- The bounded case occurs on the frontier, with a fixed hybrid map
and the exact phases used in the bounded width theorem. -/
theorem BoundedSatellite.geometry {c : ℂ} (h : BoundedSatellite c) :
    c ∈ frontier M ∧
    ∃ (P b : ℕ) (d : MLC.M) (n : ℕ → ℕ), 1 < P ∧
      (∃ U V N ψ β, MLC.Tn.HDat c P d U V N ψ β) ∧
      (d : ℂ) ∈ frontier M ∧ MLC.PBw.BddW d ∧
      ∃ K t t' ρ y, MLC.Pt.Fam K b d n t t' ρ y := by
  obtain ⟨Q, Y, Z, b, u, hu⟩ := h
  let a : MLC.M := ⟨c, kurik_mem u.infinite⟩
  obtain ⟨_, _, d, n, _, _, _, _, D, _, _, _, hc, hd, hw, F⟩ :=
    Kurik.bounded_contact_family (b := b) (c := a) (Q := fun j => Q (j+1))
      (fun _ _ e => u.strict (Nat.add_lt_add_right e 1))
      (kurik_all_rep u.infinite) u.kurik_period (fun j => u.kurik_contact (j+1))
      (fun j => hu (j+1))
  rw [← kurik_set]
  exact ⟨hc, Q 1, b, d, n, (u.level 1).period, D, hd, hw, F⟩

/-- An infinite-return parameter in the interior already satisfies the
coverage inequality. -/
theorem interior_infinite_coverage {c : ℂ} (h : InfiniteReturns c)
    (hi : c ∈ interior M) : Ample c := by
  by_contra hc
  exact (remaining_bounded_satellites h hc).geometry.1.2 hi

/-- The only contribution to infinite-return area comes from bounded
satellites on the frontier. -/
theorem infinite_volume_eq_frontier_bounded :
    volume {c : ℂ | InfiniteReturns c} =
      volume (frontier M ∩ {c : ℂ | BoundedSatellite c}) := by
  rw [infinite_volume_eq_bounded_satellite]
  exact congrArg volume (Set.inter_eq_self_of_subset_right
    (show {c : ℂ | BoundedSatellite c} ⊆ frontier M from
      fun _ h => BoundedSatellite.geometry h |>.1)).symm

end MandelbrotArea.Periods.Renorm.Coverage
