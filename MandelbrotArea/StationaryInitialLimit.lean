module

public import MandelbrotArea.StationaryModel
public import MandelbrotArea.StationaryZoomOverlap
public import MandelbrotArea.StationaryForward
public import MandelbrotArea.StationaryFull
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Vanishing integral error for intermediate pullbacks

The error at any intermediate time is bounded by twice the error of a
full return and the total triangle loss counted with image multiplicity.
Both terms tend to zero on each compact set away from the limiting marks.
-/

open Set Filter Metric MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus
noncomputable section

private lemma uniform_error_zero {ι : Type} {l : Filter ι} {F G : ι → ℂ → ℂ}
    {q : ℂ → ℂ} {K : Set ℂ} (c : IsCompact K)
    (f : TendstoUniformlyOn F q l K) (g : TendstoUniformlyOn G q l K) :
    Tendsto (fun i ↦ ∫ w in K, ‖F i w - G i w‖) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε ep ↦ ?_
  let δ := ε / (volume.real K + 1)
  have p : 0 < volume.real K + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  have dp : 0 < δ := div_pos ep p
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp f _ (half_pos dp),
    Metric.tendstoUniformlyOn_iff.mp g _ (half_pos dp)] with i hf hg
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const (C := δ) c.measure_lt_top ?_) ?_
  · intro w hw
    rw [norm_norm, ← dist_eq_norm]
    exact (dist_triangle_left _ _ (q w)).trans
      ((add_le_add (hf w hw).le (hg w hw).le).trans_eq (add_halves δ))
  exact (mul_lt_mul_of_pos_left (lt_add_one _) dp).trans_eq (div_mul_cancel₀ _ p.ne')

private lemma compare_integrals {K : Set ℂ} {A B T : ℂ → ℂ} {D : ℝ}
    (a : IntegrableOn A K) (b : IntegrableOn B K) (t : IntegrableOn T K)
    (bound : (∫ w in K, ‖A w‖) + (∫ w in K, ‖T w - B w‖) ≤ (∫ w in K, ‖T w‖) + D) :
    (∫ w in K, ‖B w - A w‖) ≤ 2 * (∫ w in K, ‖T w - A w‖) + D := by
  have last := integral_mono t.norm ((t.sub a).norm.add a.norm)
    (fun x ↦ norm_le_norm_sub_add (T x) (A x))
  have mid := integral_mono (b.sub a).norm ((t.sub b).norm.add (t.sub a).norm)
    (fun x ↦ by
      simpa only [Pi.add_apply, Pi.sub_apply, dist_eq_norm] using
        dist_triangle_left (B x) (A x) (T x))
  simp only [Pi.add_apply] at last mid
  rw [integral_add (t.sub a).norm a.norm] at last
  rw [integral_add (t.sub b).norm (t.sub a).norm] at mid
  simp only [Pi.sub_apply] at last mid
  linarith only [last, mid, bound]

private lemma normalized_error (S : Focus) (j : ℕ) (K : Set ℂ) :
    (∫ w in K, ‖pull S.Q (S.Y j) w / (S.M:ℂ) - S.q w‖) = error S.Q (S.Y j) S.Ψ K / S.M := by
  simp_rw [q, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg S.mp.le]
  rw [integral_div, error]

private lemma initial_bound (S : Focus) {j N : ℕ} {K : Set ℂ} (c : IsCompact K)
    (inj : ∀ i ≤ S.p, InjOn (S.Y i) K)
    (safe : ∀ w ∈ K, ∀ i < S.p, S.Y S.p w ≠ S.X i)
    (ov : ForwardMultiplicity S.c S.p S.Ψ K N) (hj : j ≤ S.p) :
    (∫ w in K, ‖pull S.Q (S.Y j) w / (S.M:ℂ) - S.q w‖) ≤
      2 * (∫ w in K, ‖pull S.Q (S.Y S.p) w / (S.M:ℂ) - S.q w‖) +
      (N:ℝ) * ∫ x, loss S.Q x := by
  have an : AnalyticOnNhd ℂ S.Ψ K :=
    fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have it (i) (hi : i ≤ S.p) : IntegrableOn (pull S.Q (S.Y i)) K :=
    forward_integrable S.inv c an safe hi
  have bd := forward_initial S.inv c an inj safe ov hj
  have nn : 0 ≤ (N:ℝ) * ∫ x, loss S.Q x := mul_nonneg (by positivity)
    (integral_nonneg (loss_nn _))
  have raw : error S.Q (S.Y j) S.Ψ K ≤
      2 * error S.Q (S.Y S.p) S.Ψ K + (N:ℝ) * ∫ x, loss S.Q x :=
    compare_integrals (A := pull S.Q S.Ψ) (it 0 (Nat.zero_le _)) (it j hj) (it S.p le_rfl) bd
  rw [normalized_error, normalized_error]
  refine (div_le_div_of_nonneg_right raw S.mp.le).trans ?_
  rw [add_div, mul_div_assoc]
  exact add_le_add le_rfl (div_le_self nn S.prof.one)

/-- Normalized pullbacks approach the starting differential in integral
norm on compact subsets, even when the intermediate time varies. -/
public theorem initial_limit {ι : Type} {A : ι → Focus} {U : Ultrafilter ι}
    {q : ℂ → ℂ} (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    {k : ι → ℕ} (hk : ∀ᶠ i in (U : Filter ι), k i ≤ (A i).p)
    (K : Set ℂ) (c : IsCompact K) (sub : K ⊆ (E A U)ᶜ) :
    Tendsto (fun i ↦ ∫ w in K,
      ‖pull (A i).Q ((A i).Y (k i)) w / ((A i).M:ℂ) - (A i).q w‖) (U : Filter ι) (𝓝 0) := by
  obtain ⟨N, ov⟩ := zoom_overlap mu K c
  have chart := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact c).mp (t.mono sub)
  have ret := uniform_error_zero c (full_limit mu an t K c sub) chart
  have defect := Sample.loss_zero (A := fun i ↦ (A i).toSample) mu
  have lim := (ret.const_mul 2).add (defect.const_mul (N:ℝ))
  rw [mul_zero, mul_zero, add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hk, ov, full_safe mu K c sub] with i le multi h
  exact initial_bound (A i) c h.1 h.2 multi le

end
end MandelbrotArea.Periods.Stationary.Focus
