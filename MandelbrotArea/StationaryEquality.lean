module

public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Analytic.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigidity in the equality case of the transport estimate

Remove the order of vanishing of the differential at zero. The quotient of
the pullback by the original coefficient becomes analytic there, with norm
one at the center. The pointwise mass inequality gives a local maximum,
so equality of norms holds nearby. The remaining mass is then zero.
-/

open Set Filter Function Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {R : ℝ} {H B T : ℂ → ℂ}

/-- At a possible zero of the original coefficient the quotient still
extends analytically. Its value is the corresponding power of the slope. -/
private lemma pull_ratio (a : AnalyticAt ℂ H 0) (n : ¬ ∀ᶠ w in 𝓝 (0:ℂ), H w = 0)
    (t : AnalyticAt ℂ T 0) (e : T 0 = 0) (s : ‖deriv T 0‖ = 1)
    (q : ∀ᶠ w in 𝓝[≠] (0:ℂ), B w = (w*deriv T w/T w)^2 * H (T w)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ‖F 0‖ = 1 ∧
      ∀ᶠ w in 𝓝[≠] (0:ℂ), H w ≠ 0 ∧ B w = F w * H w := by
  obtain ⟨j,u,d,r,v⟩ := a.exists_eventuallyEq_pow_smul_nonzero_iff.mpr n
  simp only [sub_zero,smul_eq_mul] at v
  let D := dslope T 0
  have da : AnalyticAt ℂ D 0 := t.dslope
  have z : deriv T 0 ≠ 0 := norm_ne_zero_iff.mp (s.trans_ne one_ne_zero)
  have dn : D 0 ≠ 0 := (dslope_same T 0).trans_ne z
  have dx (w : ℂ) : w * D w = T w := by
    simpa only [sub_zero,e,smul_eq_mul] using sub_smul_dslope T 0 w
  let F := fun w ↦ (deriv T w / D w)^2 * D w^j * (u (T w) / u w)
  have du : AnalyticAt ℂ u (T 0) := by rwa [e]
  refine ⟨F,(((t.deriv.fun_div da dn).fun_pow 2).fun_mul (da.fun_pow j)).fun_mul
    ((du.fun_comp t).fun_div d r),?_,?_⟩
  · simp only [F,D,dslope_same,e,div_self z,div_self r,one_pow,one_mul,mul_one,norm_pow,s]
  have l : Tendsto T (𝓝 (0:ℂ)) (𝓝 0) := by simpa only [e] using t.continuousAt.tendsto
  have i := ((v.and (l.eventually v)).and (d.continuousAt.eventually_ne r)).filter_mono
    (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
  filter_upwards [q,i,self_mem_nhdsWithin] with w y h hw
  have ne : w ≠ 0 := hw
  obtain ⟨⟨hu,ht⟩,hn⟩ := h
  refine ⟨hu.trans_ne (mul_ne_zero (pow_ne_zero j ne) hn),?_⟩
  rw [y,ht,hu,← dx w,mul_div_mul_left _ _ ne,mul_pow]
  unfold F
  rw [dx w,mul_assoc _ (u (T w) / u w) (w^j*u w),mul_comm (w^j) (u w),
    ← mul_assoc (u (T w) / u w) (u w) (w^j),div_mul_cancel₀ _ hn]
  ring

/-- Equality of the pulled and original coefficients for a limiting return
with unit slope modulus. This also covers a coefficient vanishing identically. -/
public theorem saturation_eq (p : 0 < R)
    (a : AnalyticOnNhd ℂ H (ball 0 R)) (b : AnalyticOnNhd ℂ B (ball 0 R))
    (t : AnalyticAt ℂ T 0) (e : T 0 = 0) (s : ‖deriv T 0‖ = 1)
    (h : ∀ w ∈ ball 0 R, ‖B w‖ + ‖H w - B w‖ ≤ ‖H w‖)
    (q : ∀ᶠ w in 𝓝[≠] (0:ℂ), B w = (w*deriv T w/T w)^2 * H (T w)) :
    EqOn B H (ball 0 R) := by
  refine b.eqOn_of_preconnected_of_frequently_eq a (convex_ball _ _).isPreconnected
    (mem_ball_self p) (Eventually.frequently ?_)
  have m : ∀ᶠ w in 𝓝[≠] (0:ℂ), w ∈ ball 0 R :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 p)
  by_cases z : ∀ᶠ w in 𝓝 (0:ℂ), H w = 0
  · filter_upwards [m,z.filter_mono nhdsWithin_le_nhds] with w hw hz
    have l := h w hw
    rw [hz,norm_zero] at l
    exact (norm_le_zero_iff.mp ((le_add_of_nonneg_right (norm_nonneg _)).trans l)).trans hz.symm
  obtain ⟨F,d,v,k⟩ := pull_ratio (a _ (mem_ball_self p)) z t e s q
  have j : IsLocalMax (norm ∘ F) 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp (m.and k)] with w hw
    rcases eq_or_ne w 0 with rfl | ne
    · exact le_rfl
    obtain ⟨l,n,u⟩ := hw ne
    simp only [comp_apply,v]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr n)
    rw [← norm_mul,← u,one_mul]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (h w l)
  have eq := Complex.norm_eventually_eq_of_isLocalMax
    (d.eventually_analyticAt.mono (fun _ y ↦ y.differentiableAt)) j
  filter_upwards [m,k,eq.filter_mono nhdsWithin_le_nhds] with w hw u y
  have same : ‖B w‖ = ‖H w‖ := by rw [u.2,norm_mul,y,v,one_mul]
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [same,h w hw]))).symm

end
end MandelbrotArea.Periods.Stationary
