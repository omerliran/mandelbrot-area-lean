module

public import MandelbrotArea.StationaryLimits
public import MandelbrotArea.StationaryEquality
public import MandelbrotArea.StationaryDefect
import Mathlib.Tactic.NormNum

/-!
# Saturation of the normalized pullback

Vanishing integrated triangle defect on compact subsets off zero
gives equality of the analytic limits. This controls the weighted
difference uniformly on each of those compact sets.
-/

open Set Filter Metric MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {ι : Type} {T H : ι → ℂ → ℂ}

/-- A limiting return with unit slope modulus preserves the coefficient
in the limit, uniformly on compact sets avoiding the central pole. -/
public theorem saturate (L : Ultrafilter ι)
    (a : ∀ i, AnalyticOnNhd ℂ (T i) (ball 0 (1/16)))
    (inj : ∀ i, InjOn (T i) (ball 0 (1/16))) (fix : ∀ i, T i 0 = 0)
    (lo : ∀ i, 1/4 ≤ ‖deriv (T i) 0‖) (hi : ∀ i, ‖deriv (T i) 0‖ ≤ 1)
    (h : ∀ i, AnalyticOnNhd ℂ (H i) (ball 0 (1/4)))
    (bound : ∀ i, ∀ v ∈ ball (0:ℂ) (1/4), ‖H i v‖ ≤ 1)
    (slope : Tendsto (fun i ↦ ‖deriv (T i) 0‖) (L : Filter ι) (𝓝 1))
    (vanish : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 (1/256) → 0 ∉ K →
      Tendsto (fun i ↦ ∫ w in K, (‖weighted (H i) (T i) w‖ +
        ‖H i w - weighted (H i) (T i) w‖ - ‖H i w‖) / ‖w‖^2) (L : Filter ι) (𝓝 0))
    (K : Set ℂ) (hk : IsCompact K) (sub : K ⊆ ball 0 (1/256)) (off : 0 ∉ K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (L : Filter ι), ∀ w ∈ K,
      ‖H i w - weighted (H i) (T i) w‖ / ‖w‖^2 ≤ ε := by
  obtain ⟨f,g,b,af,ag,ab,_,tg,tb,zero,unit,q⟩ := limits L a inj fix lo hi h bound slope
  have pos : (0:ℝ) < 1/256 := by norm_num
  have small : ball (0:ℂ) (1/256) ⊆ ball 0 (1/4) := ball_subset_ball (by norm_num)
  have m := defect_limit pos tg tb
    (Eventually.of_forall fun i ↦ ((h i).mono small).continuousOn)
    (Eventually.of_forall fun i ↦
      (weighted_control (a i) (inj i) (fix i) (lo i) (hi i) (h i) (bound i)).1.continuousOn)
    vanish
  have eq := saturation_eq pos ag ab (af 0 (mem_ball_self pos)) zero unit m q
  exact fun _ e ↦ weighted_close tg tb hk sub off (eq.symm.mono sub) e

end
end MandelbrotArea.Periods.Stationary
