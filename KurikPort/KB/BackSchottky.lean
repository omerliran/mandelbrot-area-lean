module

public import MLC.SlodD
public import MLC.SchottkyProof
public import MLC.UzD

/-!
# Schottky estimates on concentric parameter disks

Constants are independent of the center and radius. The exceptional
constant functions correspond to marks equal to a reference point.
-/

@[expose] public section
noncomputable section
open Set Metric Function
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

def Avoids (g : ℂ → ℂ) (B : Set ℂ) : Prop :=
  (∀ z ∈ B, g z = 0) ∨ (∀ z ∈ B, g z = 1) ∨ (∀ z ∈ B, g z ≠ 0 ∧ g z ≠ 1)

theorem schottky_rescale {K S θ : ℝ}
    (h : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      (∀ z ∈ ball (0:ℂ) 1, f z ≠ 0 ∧ f z ≠ 1) → ‖f 0‖ ≤ K →
      ∀ s : ℂ, ‖s‖ ≤ θ → ‖f s‖ ≤ S)
    {c u : ℂ} {D : ℝ} {g : ℂ → ℂ} (hd : 0 < D) (hg : DifferentiableOn ℂ g (ball c D))
    (ha : ∀ z ∈ ball c D, g z ≠ 0 ∧ g z ≠ 1) (hk : ‖g c‖ ≤ K)
    (hu : dist u c ≤ θ * D) : ‖g u‖ ≤ S := by
  let e := fun z : ℂ => c + (D:ℂ)*z
  have he : MapsTo e (ball (0:ℂ) 1) (ball c D) := by
    intro z hz
    rw [mem_ball_iff_norm, show e z = c + (D:ℂ)*z from rfl, add_sub_cancel_left,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
    exact mul_lt_of_lt_one_right hd (mem_ball_zero_iff.mp hz)
  have he0 : e 0 = c := by simp [e]
  have hu' : ‖(u-c)/(D:ℂ)‖ ≤ θ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, div_le_iff₀ hd, ← dist_eq_norm]
    exact hu
  have ht := h (g ∘ e) (hg.comp (by unfold e; fun_prop) he)
    (fun z hz => ha (e z) (he hz)) (by rwa [comp_apply, he0]) _ hu'
  have hd' : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simpa only [comp_apply, e, mul_div_cancel₀ _ hd', add_sub_cancel] using ht

theorem bounded_omitting (K : ℝ) {θ : ℝ} (ht : θ < 1) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ {c u : ℂ} {D : ℝ} {g : ℂ → ℂ},
      0 < D → DifferentiableOn ℂ g (ball c D) → Avoids g (ball c D) →
      ‖g c‖ ≤ K → dist u c ≤ θ * D → ‖g u‖ ≤ S := by
  obtain ⟨S, hs, h⟩ := MLC.Slod.schottky_disk (MLC.Near.schottky MLC.Uz.planeUnif) K ht
  refine ⟨S, hs, ?_⟩
  intro c u D g hd hg ha hk hu
  have hmem := mem_ball.mpr (hu.trans_lt (mul_lt_of_lt_one_left hd ht))
  rcases ha with ha | ha | ha
  · rw [ha _ hmem, norm_zero]
    exact zero_le_one.trans hs
  · rwa [ha _ hmem, norm_one]
  · exact schottky_rescale h hd hg ha hk hu

theorem small_omitting {θ ε : ℝ} (ht : θ < 1) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c u : ℂ} {D : ℝ} {g : ℂ → ℂ},
      0 < D → DifferentiableOn ℂ g (ball c D) →
      (∀ z ∈ ball c D, g z ≠ 0 ∧ g z ≠ 1) →
      ‖g c‖ ≤ δ → dist u c ≤ θ * D → ‖g u‖ ≤ ε := by
  obtain ⟨δ, hd, h⟩ := MLC.Slod.schottky_disk_small (MLC.Near.schottky MLC.Uz.planeUnif) ht he
  exact ⟨δ, hd, fun {_ _ _ _} => schottky_rescale h⟩

/-- Relative smallness propagates without needing a numerical Harnack exponent. -/
theorem small_nonzero {M θ ε : ℝ} (hm : 0 ≤ M) (ht : θ < 1) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c u : ℂ} {D r : ℝ} {f : ℂ → ℂ},
      0 < D → 0 < r → DifferentiableOn ℂ f (ball c D) →
      ((∀ z ∈ ball c D, f z = 0) ∨ (∀ z ∈ ball c D, f z ≠ 0)) →
      (∀ z ∈ ball c D, ‖f z‖ ≤ M * r) →
      ‖f c‖ ≤ δ * r → dist u c ≤ θ * D → ‖f u‖ ≤ ε * r := by
  have hp : 0 < M + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := small_omitting ht (div_pos he hp)
  refine ⟨δ * (M + 1), by positivity, ?_⟩
  intro c u D r f hd hr hf hn hb hc hu
  rcases hn with hn | hn
  · rw [hn u (mem_ball.mpr (hu.trans_lt (mul_lt_of_lt_one_left hd ht))), norm_zero]
    exact (mul_pos he hr).le
  let A := (M + 1) * r
  have ha : 0 < A := mul_pos hp hr
  have ha' : (A:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have eq : ‖(A:ℂ)‖ = A := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hs : ∀ z ∈ ball c D, f z / (A:ℂ) ≠ 0 ∧ f z / (A:ℂ) ≠ 1 := by
    intro z hz
    refine ⟨div_ne_zero (hn _ hz) ha', fun heq => ?_⟩
    have hx : ‖f z‖ < A := (hb z hz).trans_lt (mul_lt_mul_of_pos_right
      (lt_add_one M) hr)
    rw [(div_eq_one_iff_eq ha').mp heq, eq] at hx
    exact lt_irrefl _ hx
  have h0 : ‖f c / (A:ℂ)‖ ≤ δ := by
    rw [norm_div, eq, div_le_iff₀ ha]
    exact hc.trans_eq (mul_assoc _ _ _)
  have hu' := h hd (hf.div_const (A:ℂ)) hs h0 hu
  rw [norm_div, eq, div_le_iff₀ ha] at hu'
  rwa [show ε / (M+1) * A = ε*r by rw [show A = (M+1)*r from rfl, ← mul_assoc,
    div_mul_cancel₀ _ hp.ne']] at hu'

end MandelbrotArea.Kurik.Rate
