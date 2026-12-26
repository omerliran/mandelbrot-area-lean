module

public import MandelbrotArea.StationaryMarks
public import MandelbrotArea.StationaryZoomLimit
public import MandelbrotArea.StationaryZoomProfile
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A full return in the normalized chart

The endpoint pullback factors through the first return, whose values
and derivatives approach those of the identity. On compact sets away
from the limiting marks, each prefix is injective and the endpoint
avoids the original cycle.
-/

open Set Filter Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus
noncomputable section

/-- Factor the pullback along any prefix through the normalized chart. -/
public theorem prefix_pull (S : Focus) (j : ℕ) (w : ℂ) :
    pull S.Q (S.Y j) w / (S.M:ℂ) = pull S.q (S.G j) w := by
  have eq : S.Ψ ∘ S.G j = S.Y j := funext fun x ↦ S.psi_back _
  have a : Differentiable ℂ S.Ψ := fun x ↦
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id) : AnalyticAt ℂ S.Ψ x).differentiableAt
  have d := deriv_comp w (a (S.G j w)) (S.G_entire j w)
  rw [eq] at d
  rw [pull, pull, q, pull, d, show S.Ψ (S.G j w) = S.Y j w from congrFun eq w, mul_pow]
  ring

/-- The normalized pullback through a full lap factors through the chart return. -/
public theorem full_pull (S : Focus) (w : ℂ) :
    pull S.Q (S.Y S.p) w / (S.M:ℂ) = pull S.q S.Hret w := S.prefix_pull S.p w

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι}
  (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))

include mu in
/-- On a compact set away from the limiting marks, prefixes are eventually
injective and the endpoint avoids every cycle mark. -/
public theorem full_safe (K : Set ℂ) (c : IsCompact K) (sub : K ⊆ (E A U)ᶜ) :
    ∀ᶠ i in (U : Filter ι), (∀ j ≤ (A i).p, InjOn ((A i).Y j) K) ∧
      (∀ w ∈ K, ∀ j < (A i).p, (A i).Y (A i).p w ≠ (A i).X j) := by
  obtain ⟨δ, dp, clear⟩ := E_clear c sub
  obtain ⟨R, bound⟩ := c.isBounded.subset_closedBall (0:ℂ)
  filter_upwards [clear, zoom_inj mu (R+1), return_close mu R (half_pos dp)] with i gap inj close
  constructor
  · have inside := bound.trans (closedBall_subset_ball (lt_add_one R))
    intro j hj x hx y hy e
    exact inj j hj (inside hx) (inside hy) (congrArg (A i).back e)
  intro w hw j hj e
  have g := gap w hw ((A i).B j) ⟨j, hj, rfl⟩
  have v : (A i).B j = (A i).Hret w := congrArg (A i).back e.symm
  rw [v, dist_comm, dist_eq_norm] at g
  exact (half_lt_self dp).not_ge (g.trans (close w (bound hw)).1)

include mu in
/-- The normalized endpoint pullbacks converge to the same differential
uniformly on compact sets avoiding the limiting marks. -/
public theorem full_limit {q : ℂ → ℂ} (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (K : Set ℂ) (c : IsCompact K) (sub : K ⊆ (E A U)ᶜ) :
    TendstoUniformlyOn (fun i w ↦ pull (A i).Q ((A i).Y (A i).p) w / ((A i).M:ℂ))
      q (U : Filter ι) K := by
  obtain ⟨R, bound⟩ := c.isBounded.subset_closedBall (0:ℂ)
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact c,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  let l := (U : Filter ι) ×ˢ 𝓝[K] x
  have snd : Tendsto Prod.snd l (𝓝 x) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have step (ε : ℝ) (ep : 0 < ε) : ∀ᶠ y in l,
      ‖(A y.1).Hret y.2 - y.2‖ < ε ∧ ‖deriv (A y.1).Hret y.2 - 1‖ < ε := by
    filter_upwards [(return_close mu R (half_pos ep)).prod_mk
      (show ∀ᶠ z in 𝓝[K] x, z ∈ K from eventually_mem_nhdsWithin)] with y h
    obtain ⟨a, b⟩ := h.1 y.2 (bound h.2)
    exact ⟨a.trans_lt (half_lt_self ep), b.trans_lt (half_lt_self ep)⟩
  have move : Tendsto (fun y ↦ (A y.1).Hret y.2) l (𝓝 x) := by
    apply snd.congr_dist
    refine Metric.tendsto_nhds.mpr fun ε ep ↦ ?_
    filter_upwards [step ε ep] with y h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
    exact h.1
  have d : Tendsto (fun y ↦ deriv (A y.1).Hret y.2) l (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε ep ↦ ?_
    filter_upwards [step ε ep] with y h
    rw [dist_eq_norm]
    exact h.2
  have atx := (an x (sub hx)).continuousAt.tendsto
  have comp : Tendsto (fun y ↦ (A y.1).q ((A y.1).Hret y.2)) l (𝓝 (q x)) := by
    apply (atx.comp move).congr_uniformity
    exact ((E_closed A U).isOpen_compl.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp
      t x (sub hx)).comp (tendsto_fst.prodMk move)
  have p := (d.pow 2).mul comp
  rw [one_pow, one_mul] at p
  simp only [full_pull]
  exact ((atx.comp snd).prodMk_nhds p).mono_right (nhds_le_uniformity _)

end
end MandelbrotArea.Periods.Stationary.Focus
