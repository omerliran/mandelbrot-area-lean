module

public import MandelbrotArea.QuadTransferPrecriticalLandingsHiddenBridge

/-!
# Pass 82: Koebe 1/4-Disks, Uniform Forward-Derivative Bounds, and Zero Separation on Hidden Precritical Landings

Applies `koebe_quarter'` and `koebe_deriv_lower` to Pass 81's `Hidden` inverse branches:

1. `hidden_injOn`: every `Hidden` inverse branch `G` of `(quad c)^[m]` on `ball 0 R`
   is automatically univalent (`InjOn G (ball 0 R)`).
2. `hidden_koebe_quarter_disk`: given `Hidden c m z R` (`R > 0`) and
   `‖deriv ((quad c)^[m]) z‖ ≤ A` (`A > 0`), `koebe_quarter'` produces an explicit
   round disk `ball z (R / (4 * A)) ⊆ G '' ball 0 R` omitting `c`, on which
   `(quad c)^[m]` is univalent and maps into `ball 0 R`.
3. `hidden_koebe_half_disk_forward_deriv_upper`: scaling `koebe_deriv_lower` to
   `ball 0 (R / 2)` yields the uniform derivative lower bound `(4 / 27) / A ≤ ‖deriv G w‖`
   on `ball 0 (R / 2)`, hence the universal forward-derivative upper bound
   `‖deriv ((quad c)^[m]) x‖ ≤ (27 / 4) * A` everywhere on the explicit Koebe disk
   `ball z (R / (8 * A))`.
4. `infiniteReturns_missing_koebe_landing_disks`: combines Pass 81's uniform
   precritical landings with #2 and #3 to obtain arbitrarily deep (`N < m`) and small
   (`0 < ‖z‖ < ε`) scale-proportional univalent Koebe disks
   `ball z (r * ‖z‖ / (8 * A * B))` omitting `c` with uniform derivative `≤ (27 / 4) * A`
   for every `InfiniteReturns c` parameter with `Missing c`.
5. `hidden_koebe_disk_area_lower`: explicit planar Lebesgue area lower bound
   `ENNReal.ofReal ((R / (4 * A)) ^ 2 * π) ≤ volume (G '' ball 0 R)`.
6. `hidden_koebe_zero_separation`: every other zero `y ≠ z` of `(quad c)^[m]` is
   separated from `z` by at least `R / (4 * A)` (`R / (4 * A) ≤ dist y z`).
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferKoebeHiddenLandingDiskBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Ramified.Landing.FullPull
open MandelbrotArea.Periods.QuadTransferPrecriticalLandingsHiddenBridge

private lemma quad_iter_differentiable (c : ℂ) (m : ℕ) : Differentiable ℂ ((quad c)^[m]) :=
  (show Differentiable ℂ (quad c) from fun w ↦ (quad_deriv c w).differentiableAt).iterate m

/-- Every `Hidden` inverse branch `G` of `(quad c)^[m]` on `ball 0 R` is univalent. -/
public theorem hidden_injOn {c : ℂ} {m : ℕ} {R : ℝ} {G : ℂ → ℂ}
    (hG : ∀ w ∈ ball (0 : ℂ) R, (quad c)^[m] (G w) = w ∧ G w ≠ c) :
    InjOn G (ball 0 R) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have h1 := (hG w₁ hw₁).1
  have h2 := (hG w₂ hw₂).1
  rw [← h1, heq, h2]

/-- **Explicit Koebe 1/4-disk for `Hidden` inverse branches:**
Given `Hidden c m z R` (`R > 0`) and `‖deriv ((quad c)^[m]) z‖ ≤ A` (`A > 0`),
`ball z (R / (4 * A))` lies inside `G '' ball 0 R`, omits `c`, is mapped into
`ball 0 R` by `(quad c)^[m]`, and `(quad c)^[m]` is univalent on `ball z (R / (4 * A))`. -/
public theorem hidden_koebe_quarter_disk {c z : ℂ} {m : ℕ} {R A : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hderiv : ‖deriv ((quad c)^[m]) z‖ ≤ A)
    (hhid : Hidden c m z R) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 R) ∧ InjOn G (ball 0 R) ∧ G 0 = z ∧
      (∀ w ∈ ball 0 R, (quad c)^[m] (G w) = w ∧ G w ≠ c) ∧
      ball z (R / (4 * A)) ⊆ G '' ball 0 R ∧
      c ∉ ball z (R / (4 * A)) ∧
      MapsTo ((quad c)^[m]) (ball z (R / (4 * A))) (ball 0 R) ∧
      InjOn ((quad c)^[m]) (ball z (R / (4 * A))) := by
  obtain ⟨G, hGa, hG0, hGspec, hGderiv⟩ := hidden_inverse_deriv_lower_of_deriv_le hR hA hderiv hhid
  have hinj : InjOn G (ball 0 R) := hidden_injOn hGspec
  have hkq : ball z (R * ‖deriv G 0‖ / 4) ⊆ G '' ball 0 R := by
    simpa only [hG0] using koebe_quarter' hGa hinj
  have hrad : R / (4 * A) ≤ R * ‖deriv G 0‖ / 4 := by
    have hmul : R * (1 / A) ≤ R * ‖deriv G 0‖ := mul_le_mul_of_nonneg_left hGderiv hR.le
    have hdiv : R * (1 / A) / 4 ≤ R * ‖deriv G 0‖ / 4 := div_le_div_of_nonneg_right hmul (by norm_num)
    calc
      R / (4 * A) = R * (1 / A) / 4 := by field_simp [hA.ne']
      _ ≤ R * ‖deriv G 0‖ / 4 := hdiv
  have hsub : ball z (R / (4 * A)) ⊆ G '' ball 0 R := (ball_subset_ball hrad).trans hkq
  refine ⟨G, hGa, hinj, hG0, hGspec, hsub, ?_, ?_, ?_⟩
  · intro hc
    obtain ⟨w, hw, hGw⟩ := hsub hc
    exact (hGspec w hw).2 hGw
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := hsub hx
    rwa [(hGspec w hw).1]
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨w₁, hw₁, rfl⟩ := hsub hx₁
    obtain ⟨w₂, hw₂, rfl⟩ := hsub hx₂
    rw [(hGspec w₁ hw₁).1, (hGspec w₂ hw₂).1] at heq
    rw [heq]

/-- **Uniform `(27 / 4) * A` forward-derivative ceiling on the Koebe half-disk `ball z (R / (8 * A))`:**
Scaling `koebe_deriv_lower` to `ball 0 (R / 2)` yields `(4 / 27) / A ≤ ‖deriv G w‖` on
`ball 0 (R / 2)`, hence `‖deriv ((quad c)^[m]) x‖ ≤ (27 / 4) * A` everywhere on
`ball z (R / (8 * A))`. -/
public theorem hidden_koebe_half_disk_forward_deriv_upper {c z : ℂ} {m : ℕ} {R A : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hderiv : ‖deriv ((quad c)^[m]) z‖ ≤ A)
    (hhid : Hidden c m z R) :
    c ∉ ball z (R / (8 * A)) ∧
    MapsTo ((quad c)^[m]) (ball z (R / (8 * A))) (ball 0 (R / 2)) ∧
    InjOn ((quad c)^[m]) (ball z (R / (8 * A))) ∧
    ∀ x ∈ ball z (R / (8 * A)), ‖deriv ((quad c)^[m]) x‖ ≤ (27 / 4) * A := by
  obtain ⟨G, hGa, hG0, hGspec, hGderiv⟩ := hidden_inverse_deriv_lower_of_deriv_le hR hA hderiv hhid
  have hinj : InjOn G (ball 0 R) := hidden_injOn hGspec
  have hR2 : 0 < R / 2 := half_pos hR
  have hGa2 : AnalyticOnNhd ℂ G (ball 0 (R / 2)) :=
    hGa.mono (ball_subset_ball (half_le_self hR.le))
  have hinj2 : InjOn G (ball 0 (R / 2)) :=
    hinj.mono (ball_subset_ball (half_le_self hR.le))
  have hkq2 : ball z ((R / 2) * ‖deriv G 0‖ / 4) ⊆ G '' ball 0 (R / 2) := by
    simpa only [hG0] using koebe_quarter' hGa2 hinj2
  have hrad2 : R / (8 * A) ≤ (R / 2) * ‖deriv G 0‖ / 4 := by
    have hmul : (R / 2) * (1 / A) ≤ (R / 2) * ‖deriv G 0‖ := mul_le_mul_of_nonneg_left hGderiv hR2.le
    have hdiv : (R / 2) * (1 / A) / 4 ≤ (R / 2) * ‖deriv G 0‖ / 4 :=
      div_le_div_of_nonneg_right hmul (by norm_num)
    calc
      R / (8 * A) = (R / 2) * (1 / A) / 4 := by field_simp [hA.ne']; ring
      _ ≤ (R / 2) * ‖deriv G 0‖ / 4 := hdiv
  have hsub2 : ball z (R / (8 * A)) ⊆ G '' ball 0 (R / 2) := (ball_subset_ball hrad2).trans hkq2
  -- Rescale G to the unit disk to apply `koebe_deriv_lower`
  let g : ℂ → ℂ := fun u ↦ G ((R : ℂ) * u)
  have hg_ana : AnalyticOnNhd ℂ g (ball 0 1) := by
    intro u hu
    have hRu : (R : ℂ) * u ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
      have hu' : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
      nlinarith
    exact (hGa _ hRu).comp (analyticAt_const.mul analyticAt_id)
  have hg_inj : InjOn g (ball 0 1) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have h1 : (R : ℂ) * u₁ ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
      nlinarith [mem_ball_zero_iff.mp hu₁]
    have h2 : (R : ℂ) * u₂ ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
      nlinarith [mem_ball_zero_iff.mp hu₂]
    exact mul_left_cancel₀ hRne (hinj h1 h2 heq)
  have hdg : ∀ u ∈ ball (0 : ℂ) 1, deriv g u = deriv G ((R : ℂ) * u) * (R : ℂ) := by
    intro u hu
    have hRu : (R : ℂ) * u ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
      nlinarith [mem_ball_zero_iff.mp hu]
    have h1 : HasDerivAt (fun t : ℂ ↦ (R : ℂ) * t) (R : ℂ) u := by
      simpa using (hasDerivAt_id u).const_mul (R : ℂ)
    have h2 : HasDerivAt G (deriv G ((R : ℂ) * u)) ((R : ℂ) * u) :=
      (hGa _ hRu).differentiableAt.hasDerivAt
    exact (h2.comp u h1).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc
    obtain ⟨w, hw, hGw⟩ := hsub2 hc
    exact (hGspec w (ball_subset_ball (half_le_self hR.le) hw)).2 hGw
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := hsub2 hx
    rwa [(hGspec w (ball_subset_ball (half_le_self hR.le) hw)).1]
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨w₁, hw₁, rfl⟩ := hsub2 hx₁
    obtain ⟨w₂, hw₂, rfl⟩ := hsub2 hx₂
    rw [(hGspec w₁ (ball_subset_ball (half_le_self hR.le) hw₁)).1,
      (hGspec w₂ (ball_subset_ball (half_le_self hR.le) hw₂)).1] at heq
    rw [heq]
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := hsub2 hx
    have hwR : w ∈ ball (0 : ℂ) R := ball_subset_ball (half_le_self hR.le) hw
    have hwnorm : ‖w‖ < R / 2 := mem_ball_zero_iff.mp hw
    let u : ℂ := w / (R : ℂ)
    have hunorm : ‖u‖ < 1 / 2 := by
      dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_iff₀ hR]
      linarith
    have hu1 : ‖u‖ < 1 := hunorm.trans (by norm_num)
    have hRu : (R : ℂ) * u = w := mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hR.ne')
    have hk := koebe_deriv_lower hg_ana hg_inj hu1
    have hdg0 : ‖deriv g 0‖ = ‖deriv G 0‖ * R := by
      rw [hdg 0 (mem_ball_self one_pos), mul_zero, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hR.le]
    have hdgu : ‖deriv g u‖ = ‖deriv G w‖ * R := by
      rw [hdg u (mem_ball_zero_iff.mpr hu1), hRu, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hR.le]
    rw [hdg0, hdgu] at hk
    have hfrac : (4 : ℝ) / 27 ≤ (1 - ‖u‖) / (1 + ‖u‖) ^ 3 := by
      have hnum : (1 : ℝ) / 2 ≤ 1 - ‖u‖ := by linarith
      have hden_pos : 0 < (1 + ‖u‖) ^ 3 := by positivity
      have hden_le : (1 + ‖u‖) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := by
        exact pow_le_pow_left₀ (by positivity) (by linarith) 3
      rw [div_le_div_iff₀ (by norm_num) hden_pos]
      nlinarith
    have hG_lo : (4 / 27 : ℝ) * (1 / A) ≤ ‖deriv G w‖ := by
      have h1 : (4 / 27 : ℝ) * ‖deriv G 0‖ * R ≤ ‖deriv G w‖ * R := by
        calc
          (4 / 27 : ℝ) * ‖deriv G 0‖ * R = ‖deriv G 0‖ * R * (4 / 27) := by ring
          _ ≤ ‖deriv G 0‖ * R * ((1 - ‖u‖) / (1 + ‖u‖) ^ 3) := by
            exact mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = ‖deriv G 0‖ * R * (1 - ‖u‖) / (1 + ‖u‖) ^ 3 := by ring
          _ ≤ ‖deriv G w‖ * R := hk
      have h2 : (4 / 27 : ℝ) * ‖deriv G 0‖ ≤ ‖deriv G w‖ := le_of_mul_le_mul_right h1 hR
      exact (mul_le_mul_of_nonneg_left hGderiv (by norm_num)).trans h2
    -- Chain rule: deriv ((quad c)^[m]) (G w) * deriv G w = 1
    have hev : ((quad c)^[m] ∘ G) =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ball.mem_nhds hwR] with t ht
      exact (hGspec t ht).1
    have hchain : deriv ((quad c)^[m]) (G w) * deriv G w = 1 := by
      have hc := deriv_comp w (quad_iter_differentiable c m (G w)) (hGa w hwR).differentiableAt
      have hcomp : deriv ((quad c)^[m] ∘ G) w = 1 := by simp [hev.deriv_eq]
      exact hc.symm.trans hcomp
    have hprod : ‖deriv ((quad c)^[m]) (G w)‖ * ‖deriv G w‖ = 1 := by
      rw [← norm_mul, hchain, norm_one]
    have hlo_pos : 0 < (4 / 27 : ℝ) * (1 / A) := by positivity
    have h1 : ‖deriv ((quad c)^[m]) (G w)‖ * ((4 / 27 : ℝ) * (1 / A)) ≤ 1 := by
      calc
        ‖deriv ((quad c)^[m]) (G w)‖ * ((4 / 27 : ℝ) * (1 / A))
            ≤ ‖deriv ((quad c)^[m]) (G w)‖ * ‖deriv G w‖ :=
              mul_le_mul_of_nonneg_left hG_lo (norm_nonneg _)
        _ = 1 := hprod
    have h2 : ‖deriv ((quad c)^[m]) (G w)‖ ≤ 1 / ((4 / 27 : ℝ) * (1 / A)) :=
      (le_div_iff₀ hlo_pos).mpr h1
    calc
      ‖deriv ((quad c)^[m]) (G w)‖ ≤ 1 / ((4 / 27 : ℝ) * (1 / A)) := h2
      _ = (27 / 4) * A := by field_simp [hA.ne']

/-- **Scale-proportional univalent Koebe landing disks for `InfiniteReturns + Missing`:**
For every `B > 1`, there exists a universal `A > 0` such that every `InfiniteReturns c`
with `Missing c` admits arbitrarily deep (`N < m`) and small (`0 < ‖z‖ < ε`) precritical
points `z` carrying an explicit univalent Koebe disk `ball z (r * ‖z‖ / (8 * A * B))`
omitting `c`, mapped into `ball 0 (r * ‖z‖ / (2 * B))`, with universal forward derivative
bound `‖deriv ((quad c)^[m]) x‖ ≤ (27 / 4) * A` everywhere on the disk. -/
public theorem infiniteReturns_missing_koebe_landing_disks {B : ℝ} (hB : 1 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ {c : ℂ} {r : ℝ},
      Renorm.InfiniteReturns c → Missing c → 0 < r → r < 1 →
      ∀ (N : ℕ) {ε : ℝ}, 0 < ε →
        ∃ (z : ℂ) (m : ℕ), N < m ∧ 0 < ‖z‖ ∧ ‖z‖ < ε ∧
          (quad c)^[m] z = 0 ∧ (∀ i < m, ‖z‖ ≤ B * ‖(quad c)^[i] z‖) ∧
          c ∉ ball z (r * ‖z‖ / (8 * A * B)) ∧
          MapsTo ((quad c)^[m]) (ball z (r * ‖z‖ / (8 * A * B))) (ball 0 (r * ‖z‖ / (2 * B))) ∧
          InjOn ((quad c)^[m]) (ball z (r * ‖z‖ / (8 * A * B))) ∧
          ∀ x ∈ ball z (r * ‖z‖ / (8 * A * B)), ‖deriv ((quad c)^[m]) x‖ ≤ (27 / 4) * A := by
  obtain ⟨A, hA, hall⟩ := infiniteReturns_missing_precritical_landing_with_hidden_inverse hB
  refine ⟨A, hA, fun {c r} hinf hmiss hr0 hr1 N {ε} hε ↦ ?_⟩
  obtain ⟨z, m, hm, hz0, hzε, hzero, hderiv, hcomp, hhid⟩ := hall hinf hmiss hr0 hr1 N hε
  have hBpos : 0 < B := zero_lt_one.trans hB
  have hRpos : 0 < r * (‖z‖ / B) := by positivity
  obtain ⟨hnc, hmaps, hinj, hbd⟩ := hidden_koebe_half_disk_forward_deriv_upper hRpos hA hderiv hhid
  have heq1 : r * (‖z‖ / B) / (8 * A) = r * ‖z‖ / (8 * A * B) := by
    field_simp [hA.ne', hBpos.ne']
  have heq2 : r * (‖z‖ / B) / 2 = r * ‖z‖ / (2 * B) := by
    field_simp [hBpos.ne']
  rw [heq1] at hnc hmaps hinj hbd
  rw [heq2] at hmaps
  exact ⟨z, m, hm, hz0, hzε, hzero, hcomp, hnc, hmaps, hinj, hbd⟩

/-- **Explicit planar Lebesgue area lower bound for the `Hidden` pullback domain:** -/
public theorem hidden_koebe_disk_area_lower {c z : ℂ} {m : ℕ} {R A : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hderiv : ‖deriv ((quad c)^[m]) z‖ ≤ A)
    (hhid : Hidden c m z R) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 R) ∧ InjOn G (ball 0 R) ∧ G 0 = z ∧
      ENNReal.ofReal ((R / (4 * A)) ^ 2 * Real.pi) ≤ volume (G '' ball 0 R) := by
  obtain ⟨G, hGa, hinj, hG0, _, hsub, _, _, _⟩ := hidden_koebe_quarter_disk hR hA hderiv hhid
  refine ⟨G, hGa, hinj, hG0, ?_⟩
  have hvol : volume (ball z (R / (4 * A))) = ENNReal.ofReal ((R / (4 * A)) ^ 2 * Real.pi) := by
    rw [Complex.volume_ball, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]
    rfl
  rw [← hvol]
  exact measure_mono hsub

/-- **Explicit precritical zero separation from Koebe 1/4-univalence:**
Every other zero `y ≠ z` of `(quad c)^[m]` satisfies `R / (4 * A) ≤ dist y z`. -/
public theorem hidden_koebe_zero_separation {c z y : ℂ} {m : ℕ} {R A : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hderiv : ‖deriv ((quad c)^[m]) z‖ ≤ A)
    (hhid : Hidden c m z R) (hz : (quad c)^[m] z = 0) (hy : (quad c)^[m] y = 0)
    (hne : y ≠ z) :
    R / (4 * A) ≤ dist y z := by
  obtain ⟨_, _, _, _, _, _, _, _, hinj⟩ := hidden_koebe_quarter_disk hR hA hderiv hhid
  by_contra! hlt
  have hy_mem : y ∈ ball z (R / (4 * A)) := mem_ball.mpr hlt
  have hz_mem : z ∈ ball z (R / (4 * A)) := mem_ball_self (by positivity)
  exact hne (hinj hy_mem hz_mem (hy.trans hz.symm))

end
end MandelbrotArea.Periods.QuadTransferKoebeHiddenLandingDiskBridge
