module

public import MandelbrotArea.StationaryGlobal
public import MandelbrotArea.StationaryRelativeReal
public import MandelbrotArea.StationaryRelativeVariation
public import MandelbrotArea.StationaryInfinitesimal
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination

/-!
# Existence of the entire limiting displacement
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
namespace Focus

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {q : ℂ → ℂ} {a : ℂ}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (dt : TendstoLocallyUniformlyOn (fun i ↦ deriv (A i).q) (deriv q) (U : Filter ι) (E A U)ᶜ)
    (peak : ∃ x ∈ (E A U)ᶜ, 1 ≤ ‖q x‖)
    (ha : a ∈ {z : ℂ | z ∉ E A U ∧ q z ≠ 0})

include mu an t peak ha in
/-- The auxiliary scale and the true multiplier excess cannot separate.
If the rescaled slope vanished, the relative change would be a real
constant in the limit. The central pole forces that constant and the
entire displacement to vanish, contradicting normalization at a. -/
public theorem slope_survives {w : ℂ → ℂ} (aw : Differentiable ℂ w)
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).rescale a) w (U : Filter ι) univ)
    (dw : Tendsto (fun i ↦ (A i).τ / ((A i).scale a : ℂ)) (U : Filter ι) (𝓝 (deriv w 0)))
    (zero : w 0 = 0) : deriv w 0 ≠ 0 := by
  intro d
  rw [d] at dw
  have van : Tendsto (fun i ↦ ‖(A i).τ‖/(A i).scale a) (U : Filter ι) (𝓝 0) := by
    have v := dw.norm
    rw [norm_zero] at v
    exact v.congr fun i ↦ by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ((A i).scale_pos a).le]
  let g (z : ℂ) := (2 * deriv w z * q z + w z * deriv q z) / q z
  have ag : AnalyticOnNhd ℂ g {z : ℂ | z ∉ E A U ∧ q z ≠ 0} := by
    intro z h
    have u := aw.analyticAt z
    have b := an z h.1
    exact (((analyticAt_const.mul u.deriv).mul b).add (u.mul b.deriv)).div b h.2
  have lim := relative_variation an t (scale_zero mu an t ha) aw conv
  obtain ⟨c,e⟩ := real_limit mu an t peak van ag lim
  obtain ⟨c0,w0⟩ := infinitesimal_zero an t peak aw zero d e
  have r := (dw.norm.add (conv.tendsto_at (mem_univ a)).norm).add (lim.tendsto_at ha).norm
  change Tendsto _ _ (𝓝 (‖(0:ℂ)‖ + ‖w a‖ + ‖g a‖)) at r
  rw [w0,e a ha,c0,norm_zero,add_zero,add_zero] at r
  have o : Tendsto (fun _ : ι ↦ (1:ℝ)) (U : Filter ι) (𝓝 0) :=
    r.congr fun i ↦ (A i).normalized_sum a
  exact zero_ne_one (tendsto_nhds_unique o tendsto_const_nhds)

/-- Return to the actual multiplier excess after compactness at the
auxiliary scale. -/
public theorem slope_restore {w : ℂ → ℂ} (aw : Differentiable ℂ w)
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).rescale a) w (U : Filter ι) univ)
    (dw : Tendsto (fun i ↦ (A i).τ / ((A i).scale a : ℂ)) (U : Filter ι) (𝓝 (deriv w 0)))
    (ne : deriv w 0 ≠ 0) :
    TendstoLocallyUniformlyOn (fun i ↦ (A i).v) (fun z ↦ w z / deriv w 0)
      (U : Filter ι) univ := by
  apply isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  let l := (U : Filter ι) ×ˢ 𝓝 x
  have base : Tendsto (fun y : ι × ℂ ↦ w y.2) l (𝓝 (w x)) :=
    (aw.continuous.continuousAt.tendsto).comp tendsto_snd
  have n := isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp conv x hx
  have r := base.congr_uniformity n
  have s : Tendsto (fun y : ι × ℂ ↦ (A y.1).τ / ((A y.1).scale a:ℂ))
      l (𝓝 (deriv w 0)) := dw.comp tendsto_fst
  have f : Tendsto (fun y : ι × ℂ ↦ (A y.1).v y.2) l (𝓝 (w x / deriv w 0)) := by
    refine (r.div s ne).congr fun y ↦ ?_
    change (A y.1).rescale a y.2 / ((A y.1).τ / ((A y.1).scale a:ℂ)) = _
    rw [rescale,div_div_div_cancel_right₀ ((A y.1).scale_ne_zero _),(A y.1).v_eq]
  exact ((base.div_const _).prodMk_nhds f).mono_right (nhds_le_uniformity _)

include mu an t dt peak in
/-- The displacement divided by μ−1 has an entire limit, along the same
ultrafilter as the marked points and the normalized differential. -/
public theorem displacement :
    ∃ v : ℂ → ℂ, TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v (U : Filter ι) univ ∧
      Differentiable ℂ v := by
  obtain ⟨x,h,b⟩ := peak
  have reg : x ∈ {z : ℂ | z ∉ E A U ∧ q z ≠ 0} :=
    ⟨h,norm_pos_iff.mp (zero_lt_one.trans_le b)⟩
  obtain ⟨w,aw,c,d,z⟩ := rescaled_limit mu an t dt ⟨x,h,b⟩ reg
  have nz := slope_survives mu an t ⟨x,h,b⟩ reg aw c d z
  exact ⟨_,slope_restore aw c d nz,aw.div_const _⟩

end Focus

end
end MandelbrotArea.Periods.Stationary
