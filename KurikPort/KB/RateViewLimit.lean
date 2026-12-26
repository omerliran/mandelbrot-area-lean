module

public import KB.RateView

/-!
# A nondegenerate limit for regular inverse branches

Koebe estimates on the half disk give an upper bound for Montel.
On the quarter disk the same estimates control every secant from
below. These inequalities survive in the holomorphic limit.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

theorem inverse_lower_secant {R : ℝ} (hR : 0 < R) {a w v : ℂ} {U : ℂ → ℂ}
    (hd : DifferentiableOn ℂ U (ball a R)) (hi : InjOn U (ball a R))
    (hw : w ∈ ball a (R/4)) (hv : v ∈ ball a (R/4)) :
    dist w v * ‖deriv U a‖ / 256 ≤ dist (U w) (U v) := by
  have hs : ball v (R/2) ⊆ ball a R :=
    ball_subset_ball' (by linarith [mem_ball.mp hv])
  have hw' : w ∈ ball v (R/2) := mem_ball.mpr
    (by linarith [mem_ball.mp hw, mem_ball.mp hv, dist_triangle_right w v a])
  have h := (MLC.koebe.dist hR hd hi (ρ := 1/2) (by norm_num) (w := v)
    (by rw [mem_ball_iff_norm] at hv; linarith)).2
  norm_num at h
  refine le_trans ?_ (inverse_lower_growth (hd.mono hs) (hi.mono hs) hw')
  linarith only [mul_le_mul_of_nonneg_left h (dist_nonneg (x := w) (y := v))]

theorem inverse_chart_limit {R A B D : ℝ} (hR : 0 < R) (hA : 0 < A)
    {U : ℕ → ℂ → ℂ} {a : ℂ}
    (hd : ∀ n, DifferentiableOn ℂ (U n) (ball a R))
    (hi : ∀ n, InjOn (U n) (ball a R))
    (hb : ∀ n, ‖U n a‖ ≤ B)
    (hlo : ∀ n, A ≤ ‖deriv (U n) a‖)
    (hhi : ∀ n, ‖deriv (U n) a‖ ≤ D) :
    ∃ (φ : ℕ → ℕ) (V : ℂ → ℂ), StrictMono φ ∧
      DifferentiableOn ℂ V (ball a (R/4)) ∧ InjOn V (ball a (R/4)) ∧
      TendstoLocallyUniformlyOn (U ∘ φ) V atTop (ball a (R/4)) := by
  have hD : 0 < D := (hA.trans_le (hlo 0)).trans_le (hhi 0)
  have ho : IsOpen (ball a (R/4)) := isOpen_ball
  have sub : ball a (R/4) ⊆ ball a R := ball_subset_ball (by linarith)
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  obtain ⟨V, hv, hl⟩ := MLC.Ident.montel (𝒰 := 𝒰) ho (F := U) (by
    intro x hx
    obtain ⟨r, hr, hs⟩ := isOpen_iff.mp ho _ hx
    refine ⟨r, hr, 64*D*R + B, Eventually.of_forall fun n =>
      ⟨(hd n).mono (hs.trans sub), fun w hw => ?_⟩⟩
    have hw' : w ∈ ball a (R/2) :=
      ball_subset_ball (by linarith : R/4 ≤ R/2) (hs hw)
    have hu := inverse_upper_growth hR (hd n) (hi n) hw' (mem_ball_self (by positivity))
    have he := hu.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hhi n) (by norm_num))
      (mem_ball.mp (sub (hs hw))).le dist_nonneg (by positivity))
    have htri := dist_triangle (U n w) (U n a) 0
    rw [dist_zero_right, dist_zero_right] at htri
    exact htri.trans (add_le_add he (hb n)))
  obtain ⟨φ, hp, ht⟩ := subseq_of_locallyUniformlyOn ho h𝒰 hl
  refine ⟨φ, V, hp, hv, ?_, ht⟩
  intro w hw v hv' he
  have hlower : dist w v * A / 256 ≤ dist (V w) (V v) :=
    ge_of_tendsto ((ht.tendsto_at hw).dist (ht.tendsto_at hv'))
      (Eventually.of_forall fun n => le_trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hlo (φ n))
          dist_nonneg) (by norm_num))
        (inverse_lower_secant hR (hd (φ n)) (hi (φ n)) hw hv'))
  rw [he, dist_self] at hlower
  by_contra ne
  exact (div_pos (mul_pos (dist_pos.mpr ne) hA) (by norm_num : (0:ℝ)<256)).not_ge hlower

end MandelbrotArea.Kurik.Rate
