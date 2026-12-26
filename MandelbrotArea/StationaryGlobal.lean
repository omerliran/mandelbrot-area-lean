module

public import MandelbrotArea.StationaryControl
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
# Entire compactness of the displacement at the auxiliary scale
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

include mu an t ha in
public lemma scale_zero :
    Tendsto (fun i ↦ (A i).scale a) (U : Filter ι) (𝓝 0) := by
  have m := (Sample.complex_limit (A := fun i ↦ (A i).toSample) mu).sub_const (1:ℂ)
  have d := (home mu (tendsto_const_nhds (x := a))).1.sub_const a
  have f := (relative_limit mu an t).tendsto_at ha
  rw [sub_self] at m d
  simpa only [scale,size,τ,displ,φ,norm_zero,zero_add] using m.norm.add (d.norm.add f.norm)

include mu an t dt peak ha

/-- A single regular circle enclosing a given compact suffices. The
rescaled displacement is entire even through the excluded points. -/
public theorem global_control (K : Set ℂ) (c : IsCompact K) :
    ∃ C : ℝ, ∀ᶠ i in (U : Filter ι), ∀ z ∈ K, ‖(A i).rescale a z‖ ≤ C := by
  obtain ⟨R,sub⟩ := c.isBounded.subset_closedBall (0:ℂ)
  obtain ⟨r,b,p,s⟩ := regular_circle an peak R
  obtain ⟨C,_,h⟩ := control mu an t dt peak ha _ (isCompact_sphere _ _) s
  refine ⟨C,?_⟩
  filter_upwards [h] with i d z hz
  have m : z ∈ closure (ball (0:ℂ) r) := subset_closure (closedBall_subset_ball b (sub hz))
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((A i).rescale_diff a).diffContOnCl ?_ m
  rw [frontier_ball _ p.ne']
  intro x hx
  rw [(A i).rescale_norm,div_le_iff₀ ((A i).scale_pos a)]
  exact ((A i).norm_u x).trans (d x hx)

/-- The rescaling at one point yields an entire limit. We keep the
derivative convergence to read the slope at zero. -/
public theorem rescaled_limit :
    ∃ w : ℂ → ℂ, Differentiable ℂ w ∧
      TendstoLocallyUniformlyOn (fun i ↦ (A i).rescale a) w (U : Filter ι) univ ∧
      Tendsto (fun i ↦ (A i).τ / ((A i).scale a:ℂ)) (U : Filter ι) (𝓝 (deriv w 0)) ∧
      w 0 = 0 := by
  obtain ⟨w,aw,c,d⟩ := montel (F := fun i ↦ (A i).rescale a) U isOpen_univ (by
    intro K k _
    obtain ⟨C,h⟩ := global_control mu an t dt peak ha K k
    exact ⟨C,h.mono fun i g ↦ ⟨fun x _ ↦ ((A i).rescale_diff a).analyticAt x,g⟩⟩)
  refine ⟨w,fun x ↦ (aw _ (mem_univ x)).differentiableAt,c,?_,?_⟩
  · exact (d.tendsto_at (mem_univ 0)).congr fun i ↦ (A i).rescale_deriv a
  have t0 := (c.tendsto_at (mem_univ 0)).congr fun i ↦ (A i).rescale_zero a
  exact tendsto_nhds_unique t0 tendsto_const_nhds

end Focus

end
end MandelbrotArea.Periods.Stationary
