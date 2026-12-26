module

public import MandelbrotArea.StationaryBase
public import MandelbrotArea.StationaryVariation
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# First variations of the normalized return

For the one-point scale we divide by the moving coefficient only
where the limit is nonzero. At the multiplier scale the undivided
first variation is valid across the zeros of the limit coefficient.
-/

open Set Filter
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {q v : ℂ → ℂ}

private lemma coefficient_analytic (K : Set ℂ) (hc : IsCompact K) (sub : K ⊆ (E A U)ᶜ) :
    ∀ᶠ i in (U : Filter ι), AnalyticOnNhd ℂ (A i).q K := by
  obtain ⟨δ,dp,clear⟩ := E_clear hc sub
  filter_upwards [clear] with i gap x hx
  exact (A i).q_local fun m ↦ dp.not_ge ((gap x hx x m).trans_eq (dist_self _))

/-- The one-point normalization gives the relative first variation
locally uniformly away from the marks and the zeros of the limit. -/
public theorem relative_variation (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    {a : ℂ} {w : ℂ → ℂ}
    (small : Tendsto (fun i ↦ (A i).scale a) (U : Filter ι) (𝓝 0))
    (aw : Differentiable ℂ w)
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).rescale a) w (U : Filter ι) univ) :
    TendstoLocallyUniformlyOn (fun i z ↦ (A i).φ z / ((A i).scale a : ℂ))
      (fun z ↦ (2 * deriv w z * q z + w z * deriv q z) / q z)
      (U : Filter ι) {z : ℂ | z ∉ E A U ∧ q z ≠ 0} := by
  have op := (E_closed A U).isOpen_compl
  have time : Tendsto (fun i ↦ ((A i).scale a : ℂ)) (U : Filter ι) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using small.ofReal
  have h := variation (F := fun i ↦ (A i).Hret) op t (conv.mono (subset_univ _))
    coefficient_analytic
    (fun _ _ _ ↦ Eventually.of_forall fun i z _ ↦ ((A i).rescale_diff a).analyticAt z)
    time (Eventually.of_forall fun i ↦ (A i).scale_ne_zero a)
    (Eventually.of_forall fun i z _ ↦ (A i).rescale_eq a z)
  let D := {z : ℂ | z ∉ E A U ∧ q z ≠ 0}
  have reg : IsOpen D := an.continuousOn.isOpen_inter_preimage op
    (isOpen_compl_singleton (x := (0:ℂ)))
  have sub : D ⊆ (E A U)ᶜ := fun _ m ↦ m.1
  have cont : ContinuousOn (fun z ↦ 2 * deriv w z * q z + w z * deriv q z) (E A U)ᶜ :=
    ((continuousOn_const.mul aw.deriv.continuous.continuousOn).mul an.continuousOn).add
      (aw.continuous.continuousOn.mul an.deriv.continuousOn)
  have quotient := (h.mono sub).div₀ (t.mono sub) (cont.mono sub)
    (an.continuousOn.mono sub) (fun _ m ↦ m.2)
  refine reg.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun x hx ↦ ?_
  have den : Tendsto (fun y : ι × ℂ ↦ (A y.1).q y.2) ((U : Filter ι) ×ˢ 𝓝 x)
      (𝓝 (q x)) := by
    apply ((an x hx.1).continuousAt.tendsto.comp tendsto_snd).congr_uniformity
    exact op.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp t x hx.1
  refine (reg.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp quotient x hx).congr' ?_
  filter_upwards [den.eventually_ne hx.2] with y ne
  simp only [Pi.div_apply, φ, relative, div_sub_one ne, div_right_comm _ ((A y.1).q y.2)]

/-- With the multiplier excess as time, the absolute first variation
holds at every point off the limiting marks. -/
public theorem first_variation
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (_an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v (U : Filter ι) univ) :
    TendstoLocallyUniformlyOn
      (fun i z ↦ (pull (A i).q (A i).Hret z - (A i).q z) / (A i).τ)
      (fun z ↦ 2 * deriv v z * q z + v z * deriv q z) (U : Filter ι) (E A U)ᶜ := by
  have time : Tendsto (fun i ↦ (A i).τ) (U : Filter ι) (𝓝 0) := by
    have h := Sample.complex_limit (A := fun i ↦ (A i).toSample) mu
    simpa only [sub_self] using h.sub_const 1
  refine variation (E_closed A U).isOpen_compl t (conv.mono (subset_univ _))
    coefficient_analytic
    (fun _ _ _ ↦ Eventually.of_forall fun i z _ ↦ (A i).v_entire.analyticAt z)
    time (Eventually.of_forall fun i ↦ (A i).tau_ne) (Eventually.of_forall ?_)
  intro i z _
  change _ = z + (A i).τ * (A i).v z
  rw [(A i).v_eq, mul_div_cancel₀ _ (A i).tau_ne, add_sub_cancel]

end MandelbrotArea.Periods.Stationary.Focus
