module

public import MandelbrotArea.DiskPropagation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Uniform lower mass on interior disks

Propagate a lower bound at one point to a smaller disk twice. A divided
difference bound then gives a whole disk on which the function stays large.
-/

open Set Filter Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Stationary
noncomputable section

private lemma inner_peak {R r C c : ℝ} (p : 0 < r) (l : r ≤ R)
    (b : 0 < C) (h : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ (w : ℂ) (U : ℂ → ℂ) (M : ℝ), 0 < M →
      AnalyticOnNhd ℂ U (ball w R) → (∀ y ∈ ball w R, ‖U y‖ ≤ C*M) →
      ∀ x ∈ ball w (R/4), c*M ≤ ‖U x‖ → ∃ z ∈ ball w r, d*M ≤ ‖U z‖ := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2*C/c) (by norm_num : (1:ℝ) < 2)
  let K := (1+R/(2*r))^j
  have hp := p.trans_le l
  have hk : 0 < K := by unfold K; positivity
  refine ⟨c/(2*K), by positivity, ?_⟩
  intro w U M m a v x u e
  by_contra! small
  obtain ⟨k, _, cost, prop⟩ := CenterCount.propagation_cost w p l j
  have est := prop U (C*M) (c/(2*K)*M) (by positivity) (by positivity) a v
    (fun z hz ↦ (small z hz).le) x u
  have t : C*M/2^j < c*M/2 := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2^j)]
    have g := mul_lt_mul_of_pos_right ((div_lt_iff₀ h).mp hj) m
    linarith only [g]
  have s : k * (c/(2*K)*M) ≤ c*M/2 := by
    refine (mul_le_mul_of_nonneg_right (show k ≤ K from cost) (by positivity :
      0 ≤ c/(2*K)*M)).trans_eq ?_
    field_simp
  linarith only [est, t, s, e]

/-- A bounded analytic function with a prescribed lower bound somewhere in
the unit disk has a uniform positive integral of its norm on each test disk. -/
public theorem positive {R σ C c : ℝ} (r : 1 ≤ R) (s : 0 < σ) (t : σ ≤ 1)
    (b : 1 ≤ C) (p : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (U : ℂ → ℂ) (M : ℝ), 0 < M →
      AnalyticOnNhd ℂ U (ball 0 (8*R)) → (∀ y ∈ ball (0:ℂ) (8*R), ‖U y‖ ≤ C*M) →
      (∃ x : ℂ, ‖x‖ ≤ 1 ∧ c*M ≤ ‖U x‖) → ∀ w : ℂ, ‖w‖ ≤ R →
      ε*M ≤ ∫ y in ball w σ, ‖U y‖ := by
  have hr := zero_lt_one.trans_le r
  have hc := zero_lt_one.trans_le b
  obtain ⟨d, hd, first⟩ := inner_peak (show 0 < R/4 by positivity)
    (show R/4 ≤ 8*R by linarith) hc p
  obtain ⟨e, he, second⟩ := inner_peak (half_pos s)
    (show σ/2 ≤ 6*R by linarith) hc hd
  let ρ := min (σ/2) (e/(4*C))
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ^2*π*(e/2), by positivity, ?_⟩
  rintro U M m a v ⟨x, hx, px⟩ w hw
  obtain ⟨y, hy, py⟩ := first 0 U M m a v x (mem_ball_zero_iff.mpr (by linarith)) px
  have big : ball w (6*R) ⊆ ball (0:ℂ) (8*R) := ball_subset_ball' (by
    rw [dist_zero_right]; linarith)
  have near : y ∈ ball w (6*R/4) := by
    rw [mem_ball, dist_eq_norm]
    linarith only [norm_sub_le y w, mem_ball_zero_iff.mp hy, hw, hr]
  obtain ⟨z, hz, pz⟩ := second w U M m (a.mono big) (fun _ h ↦ v _ (big h)) y near py
  have small : ball z ρ ⊆ ball w σ := ball_subset_ball' (by
    linarith only [mem_ball.mp hz, show ρ ≤ σ/2 from min_le_left _ _])
  have unit : ball z 1 ⊆ ball (0:ℂ) (8*R) :=
    (ball_subset_ball' (by linarith only [mem_ball.mp hz, t, r] :
      1 + dist z w ≤ 6*R)).trans big
  have low (u) (hu : u ∈ ball z ρ) : e/2*M ≤ ‖U u‖ := by
    have h : dist u z ≤ e/(4*C) := (mem_ball.mp hu).le.trans (min_le_right _ _)
    have h₁ : u ∈ ball z 1 := mem_ball.mpr ((mem_ball.mp hu).trans_le
      ((min_le_left _ _).trans (by linarith)))
    have slope := CenterCount.slope_bound (a.mono unit) one_pos (fun _ l ↦ v _ (unit l)) h₁
    rw [div_one] at slope
    have change : ‖U u - U z‖ ≤ e/2*M := by
      rw [← sub_smul_dslope, norm_smul, ← dist_eq_norm]
      refine (mul_le_mul h slope (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp
      norm_num
    linarith only [change, pz, norm_sub_norm_le (U z) (U u), norm_sub_rev (U z) (U u)]
  have whole : closedBall w σ ⊆ ball (0:ℂ) (8*R) :=
    (closedBall_subset_ball (by linarith : σ < 6*R)).trans big
  have i : IntegrableOn (fun u ↦ ‖U u‖) (ball w σ) :=
    (((a.mono whole).continuousOn.norm.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  calc
    _ = ∫ _ in ball z ρ, e/2*M := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Complex.volume_ball,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le,
        ENNReal.coe_toReal, NNReal.coe_real_pi, mul_assoc]
    _ ≤ ∫ u in ball z ρ, ‖U u‖ := setIntegral_mono_on
      (integrableOn_const measure_ball_lt_top.ne) (i.mono_set small) measurableSet_ball low
    _ ≤ ∫ u in ball w σ, ‖U u‖ := setIntegral_mono_set i
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ↦ @small _)

end
end MandelbrotArea.Periods.Stationary
