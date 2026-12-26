module

public import MandelbrotArea.StationaryNormal
public import MandelbrotArea.StationarySlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Simultaneous limits of a return, a coefficient and its pullback

The lower growth estimate keeps the limiting return nonzero away
from the origin. The coefficient converges on a larger disk, so it
can be evaluated along the moving images of each fixed point.
-/

open Set Filter Function Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {ι : Type} {T H : ι → ℂ → ℂ}

private lemma moving_value {l : Filter ι} {U : Set ℂ} {g : ℂ → ℂ} {x : ℂ} {X : ι → ℂ}
    (t : TendstoLocallyUniformlyOn H g l U) (op : IsOpen U) (hx : x ∈ U)
    (a : ContinuousAt g x) (v : Tendsto X l (𝓝 x)) :
    Tendsto (fun i ↦ H i (X i)) l (𝓝 (g x)) := by
  have close := op.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp t x hx
  exact (a.tendsto.comp v).congr_uniformity (close.comp (tendsto_id.prodMk v))

/-- The three analytic limits obey the pullback identity on a punctured
neighborhood of the fixed point, even if the coefficient vanishes there. -/
public theorem limits (L : Ultrafilter ι)
    (a : ∀ i, AnalyticOnNhd ℂ (T i) (ball 0 (1/16)))
    (inj : ∀ i, InjOn (T i) (ball 0 (1/16))) (fix : ∀ i, T i 0 = 0)
    (lo : ∀ i, 1/4 ≤ ‖deriv (T i) 0‖) (hi : ∀ i, ‖deriv (T i) 0‖ ≤ 1)
    (h : ∀ i, AnalyticOnNhd ℂ (H i) (ball 0 (1/4)))
    (bound : ∀ i, ∀ v ∈ ball (0:ℂ) (1/4), ‖H i v‖ ≤ 1)
    (slope : Tendsto (fun i ↦ ‖deriv (T i) 0‖) (L : Filter ι) (𝓝 1)) :
    ∃ f g b : ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 (1/256)) ∧
      AnalyticOnNhd ℂ g (ball 0 (1/256)) ∧ AnalyticOnNhd ℂ b (ball 0 (1/256)) ∧
      TendstoLocallyUniformlyOn T f (L : Filter ι) (ball 0 (1/256)) ∧
      TendstoLocallyUniformlyOn H g (L : Filter ι) (ball 0 (1/256)) ∧
      TendstoLocallyUniformlyOn (fun i ↦ weighted (H i) (T i)) b (L : Filter ι)
        (ball 0 (1/256)) ∧ f 0 = 0 ∧ ‖deriv f 0‖ = 1 ∧
      ∀ᶠ w in 𝓝[≠] (0:ℂ), b w = (w * deriv f w / f w)^2 * g (f w) := by
  have control (i : ι) := weighted_control (a i) (inj i) (fix i) (lo i) (hi i) (h i) (bound i)
  have pos : (0:ℝ) < 1/256 := by norm_num
  have small : ball (0:ℂ) (1/256) ⊆ ball 0 (1/16) := ball_subset_ball (by norm_num)
  have sub : ball (0:ℂ) (1/256) ⊆ ball 0 (1/4) := ball_subset_ball (by norm_num)
  have tb : ∀ i, ∀ w ∈ ball (0:ℂ) (1/256), ‖T i w‖ ≤ 1/4 :=
    fun i w hw ↦ (mem_ball_zero_iff.mp ((control i).2.2 w hw).2.2).le
  obtain ⟨f,af,tf,df⟩ := normal L pos (fun i ↦ (a i).mono small) tb
  obtain ⟨g,ag,tg,_⟩ := normal L (by norm_num : (0:ℝ) < 1/4) h bound
  obtain ⟨b,ab,tw,_⟩ := normal L pos (fun i ↦ (control i).1) (fun i ↦ (control i).2.1)
  have zero := mem_ball_self (x := (0:ℂ)) pos
  refine ⟨f,g,b,af,ag.mono sub,ab,tf,tg.mono sub,tw,?_,
    tendsto_nhds_unique (df.tendsto_at zero).norm slope,?_⟩
  · exact tendsto_nhds_unique (tf.tendsto_at zero)
      (tendsto_const_nhds.congr fun i ↦ (fix i).symm)
  have near : ∀ᶠ w in 𝓝[≠] (0:ℂ), w ∈ ball 0 (1/256) :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ pos)
  filter_upwards [near,self_mem_nhdsWithin] with w hw ne
  have wpos := norm_pos_iff.mpr (show w ≠ 0 from ne)
  have val := tf.tendsto_at hw
  have lower : ‖w‖/16 ≤ ‖f w‖ := ge_of_tendsto' val.norm fun i ↦ ((control i).2.2 w hw).1
  have upper : ‖f w‖ ≤ 2*‖w‖ := le_of_tendsto' val.norm fun i ↦ ((control i).2.2 w hw).2.1
  have nz : f w ≠ 0 := norm_pos_iff.mp (by linarith only [wpos,lower])
  have inside : f w ∈ ball (0:ℂ) (1/4) :=
    mem_ball_zero_iff.mpr (by linarith only [upper,mem_ball_zero_iff.mp hw])
  have ev := moving_value tg isOpen_ball inside (ag _ inside).continuousAt val
  have q := ((((df.tendsto_at hw).const_mul w).div val nz).pow 2).mul ev
  exact tendsto_nhds_unique (tw.tendsto_at hw) (q.congr fun i ↦ (weighted_eq (H i) (fix i) ne).symm)

end
end MandelbrotArea.Periods.Stationary
