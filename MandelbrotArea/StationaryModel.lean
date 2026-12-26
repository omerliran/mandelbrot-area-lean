module

public import MandelbrotArea.StationaryMarks
public import MandelbrotArea.StationaryMontel
public import MandelbrotArea.StationaryZoomProfile
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.NormNum

/-!
# A nonzero analytic limit away from the limiting marks

The moving peak stays in a fixed compact annulus disjoint from all
limiting marks. Local uniform convergence therefore preserves its lower
bound at an ultrafilter limit of the peak locations.
-/

open Set Filter Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus
noncomputable section

private lemma peak_limit {ι : Type} {U : Ultrafilter ι} {K V : Set ℂ}
    {F : ι → ℂ → ℂ} {q : ℂ → ℂ}
    (k : IsCompact K) (sub : K ⊆ V) (a : ContinuousOn q V)
    (lim : TendstoLocallyUniformlyOn F q (U : Filter ι) V)
    (peak : ∀ i, ∃ x ∈ K, 1 ≤ ‖F i x‖) :
    ∃ x ∈ V, 1 ≤ ‖q x‖ := by
  choose b hb lower using peak
  have mem : K ∈ U.map b := Ultrafilter.mem_map.mpr (Eventually.of_forall hb)
  obtain ⟨x, hx, t⟩ := k.ultrafilter_le_nhds' _ mem
  rw [Ultrafilter.coe_map] at t
  have v : Tendsto b (U : Filter ι) (𝓝[V] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨t, Eventually.of_forall fun i ↦ sub (hb i)⟩
  have h := lim.tendsto_comp (a x (sub hx)) (sub hx) v
  exact ⟨x, sub hx, ge_of_tendsto h.norm (Eventually.of_forall lower)⟩

/-- The normalized differentials and their derivatives converge locally
uniformly off the limiting marks, with a nonzero limit differential. -/
public theorem model {ι : Type} (A : ι → Focus) (U : Ultrafilter ι) :
    ∃ q : ℂ → ℂ, AnalyticOnNhd ℂ q (E A U)ᶜ ∧
      TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ ∧
      TendstoLocallyUniformlyOn (fun i ↦ deriv (A i).q) (deriv q) (U : Filter ι) (E A U)ᶜ ∧
      ∃ x ∈ (E A U)ᶜ, 1 ≤ ‖q x‖ := by
  have data (K : Set ℂ) (hk : IsCompact K) (sub : K ⊆ (E A U)ᶜ) :
      ∃ C : ℝ, ∀ᶠ i in (U : Filter ι), AnalyticOnNhd ℂ (A i).q K ∧
        ∀ x ∈ K, ‖(A i).q x‖ ≤ C := by
    obtain ⟨δ, dp, clear⟩ := E_clear hk sub
    obtain ⟨R, size⟩ := hk.exists_bound_of_continuousOn (f := id) continuousOn_id
    obtain ⟨C, bound⟩ := q_bound R dp
    refine ⟨C, ?_⟩
    filter_upwards [clear] with i hi
    refine ⟨fun x hx ↦ (A i).q_local ?_, fun x hx ↦ bound (A i) x (size x hx) (hi x hx)⟩
    intro m
    exact dp.not_ge ((hi x hx x m).trans_eq (dist_self _))
  obtain ⟨q, a, t, d⟩ := montel U (E_closed A U).isOpen_compl data
  refine ⟨q, a, t, d, ?_⟩
  have k := (isCompact_closedBall (0:ℂ) (1/4)).diff (isOpen_ball (x := (0:ℂ)) (ε := 1/64))
  refine peak_limit k ?_ a.continuousOn t ?_
  · intro x hx m
    have l : 1/64 ≤ ‖x‖ := le_of_not_gt (fun y ↦ hx.2 (mem_ball_zero_iff.mpr y))
    have ne := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/64).trans_le l)
    exact (by norm_num : (1/4:ℝ) < 1).not_ge
      ((E_unit m ne).trans (mem_closedBall_zero_iff.mp hx.1))
  intro i
  obtain ⟨x, lo, hi, hit⟩ := (A i).q_peak
  exact ⟨x, ⟨mem_closedBall_zero_iff.mpr hi, fun y ↦ lo.not_gt (mem_ball_zero_iff.mp y)⟩, hit⟩

end
end MandelbrotArea.Periods.Stationary.Focus
