module

public import MandelbrotArea.StationaryLocalPole
import MandelbrotArea.StationaryMovingPole
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The central pole before controlling the displacement

Multiplication by the square of the coordinate removes the only
possible pole in the half disk. The fixed-circle argument for moving
poles then applies with both principal coefficients zero.
-/

open Set Filter Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

private lemma clear_center (S : Focus) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (ball 0 (1/2)) ∧
      ∀ z : ℂ, z ≠ 0 → z^2 * S.q z = H z := by
  let R := fun z ↦ ∑ i ∈ (Finset.range S.p).erase S.h, pole (S.B i) (S.ℓ * S.b i) z
  have an : AnalyticOnNhd ℂ R (ball 0 (1/2)) := by
    intro z hz
    refine Finset.analyticAt_fun_sum (f := fun i ↦ pole (S.B i) (S.ℓ * S.b i)) _
      fun i hi ↦ ?_
    obtain ⟨diff,mem⟩ := Finset.mem_erase.mp hi
    have sep := S.separated (Finset.mem_range.mp mem) S.hh diff
    rw [S.B_zero,dist_zero_right] at sep
    have long := S.unit (show S.B i ∈ S.Z from ⟨i,Finset.mem_range.mp mem,rfl⟩)
      (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) sep))
    have n : z - S.B i ≠ 0 := sub_ne_zero.mpr fun e ↦
      long.not_gt ((e ▸ mem_ball_zero_iff.mp hz : ‖S.B i‖ < 1/2).trans (by norm_num))
    unfold pole
    exact (analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow _) (pow_ne_zero _ n)).add
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) n)
  refine ⟨fun z ↦ (1 + S.ℓ * S.b S.h * z + z^2 * R z) * (S.α : ℂ),?_,?_⟩
  · exact fun z hz ↦ ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add
      ((analyticAt_id.pow 2).mul (an z hz))).mul analyticAt_const
  intro z nz
  have term : z^2 * pole 0 (S.ℓ * S.b S.h) z = 1 + S.ℓ * S.b S.h * z := by
    rw [pole,sub_zero]
    field_simp
  rw [S.q_poles,← mul_assoc,← Finset.add_sum_erase _ _ (Finset.mem_range.mpr S.hh),
    S.B_zero,mul_add,term]

/-- No displacement bound or coefficient convergence is needed for a
pole of order at most two at the fixed central mark. -/
public theorem central {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {q : ℂ → ℂ}
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), H z = z^2*q z := by
  let V := ball (0:ℂ) (1/2) \ {0}
  have sub : V ⊆ (E A U)ᶜ := fun _ hz m ↦
    (E_unit m hz.2).not_gt ((mem_ball_zero_iff.mp hz.1).trans (by norm_num))
  have c : ContinuousOn q V := by
    apply (t.mono sub).continuousOn
    refine (Eventually.of_forall fun i z hz ↦ ?_).frequently
    apply ((A i).q_local ?_).continuousAt.continuousWithinAt
    exact fun m ↦ ((A i).unit m hz.2).not_gt ((mem_ball_zero_iff.mp hz.1).trans (by norm_num))
  have u : TendstoUniformlyOn (fun _ : ι ↦ fun z : ℂ ↦ z^2) (fun z ↦ z^2) (U : Filter ι) V :=
    Metric.tendstoUniformlyOn_iff.mpr fun _ ep ↦
      Eventually.of_forall fun _ _ _ ↦ by simpa only [dist_self] using ep
  have lim := u.tendstoLocallyUniformlyOn.fun_mul₀ (t.mono sub) (continuousOn_id.fun_pow 2) c
  have rp : (0:ℝ) < 1/2 := by norm_num
  have zt : Tendsto (fun _ : ι ↦ (0:ℂ)) (U : Filter ι) (𝓝 0) := tendsto_const_nhds
  obtain ⟨H,an,eq⟩ := moving_pole rp zt zt zt lim (by
    refine Eventually.of_forall fun i ↦ ?_
    obtain ⟨g,d,h⟩ := (A i).clear_center
    exact ⟨g,d,fun z _ nz ↦ by simpa only [zero_div,add_zero] using h z nz⟩)
  refine ⟨H,an 0 (mem_ball_self (half_pos rp)),?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (half_pos rp)),
    self_mem_nhdsWithin] with z hz nz
  simpa only [zero_div,add_zero] using (eq z hz nz).symm

end MandelbrotArea.Periods.Stationary.Focus
