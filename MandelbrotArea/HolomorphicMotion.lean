module

public import MandelbrotArea.ConformalModulus
public import MandelbrotArea.PerturbHarnack
public import MandelbrotArea.Quasiconformal
import Ray.Analytic.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Holomorphic motions, the λ-lemma, and phase-parameter transfer (CPhPa1)

Provides the holomorphic-motion and phase-parameter transfer infrastructure for
Avila–Moreira (arXiv:math/0306156, §2.4, §3.4 Lemma 3.1 [CPhPa1], Appendix B):

* HolomorphicMotion c₀ R X h and BoundedHolomorphicMotion c₀ R X B h over a
  parameter disk ball c₀ R.
* Unconditional Mañé–Sad–Sullivan λ-lemma for bounded holomorphic motions over a
  parameter disk:
  - exact two-sided bi-Hölder distortion with the hyperbolic dilatation exponent
    motionHolderExp ρ = (1 - ρ) / (1 + ρ) = 1 / motionDilatation ρ
    (lambda_lemma_biHolder_raw, lambda_lemma_holder), proved via the Harnack
    logarithmic distortion inequality Perturbation.log_estimate,
  - uniform continuity on X (lambda_lemma_uniformContinuousOn),
  - canonical unique extension motionExt X h to closure X preserving basepoint,
    bound, exact two-sided bi-Hölder distortion, injectivity, uniform continuity,
    analyticity of every extended leaf w ↦ motionExt X h w z on ball c₀ R
    (via uniform_analytic_lim), joint continuity on ball c₀ R ×ˢ closure X,
    and real symmetry (lambda_lemma_boundedMotion, motionExt_continuousOn_prod,
    motionExt_realSymmetric).
* Transition / holonomy maps holonomy h X w₁ w₂ with groupoid laws
  (holonomy_self, holonomy_comp, holonomy_bijOn).
* Phase-parameter transfer ([CPhPa1]) wired into ConformalModulus,
  PuzzleSystem, AreaDensity, and Quasiconformal:
  - CPhPa1Transfer and straighteningWindow_of_CPhPa1,
  - null_of_CPhPa1_parapuzzle_chain connecting phase-space uniform area-density
    bounds to ParapuzzleChain.null_of_uniform_density,
  - curveModulus_le_volume_div_sq and volume_ge_of_qc_curveModulus giving
    unconditional general-annulus extremal-length modulus-to-area bounds.

What remains open beyond this module: Slodkowski's extension theorem (extending a
holomorphic motion on closure X to all of ℂ with quasiconformal transition maps)
and the concrete Yoccoz-puzzle modulus lower bounds feeding into CPhPa1.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real ComplexConjugate

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

/-! ### Holomorphic motions over a parameter disk -/

/-- A holomorphic motion of X ⊆ ℂ over the parameter disk ball c₀ R
(Avila–Moreira §2.4): normalized at c₀, holomorphic in the parameter for each
x ∈ X, and injective in the phase variable for each w ∈ ball c₀ R. -/
public structure HolomorphicMotion (c₀ : ℂ) (R : ℝ) (X : Set ℂ) (h : ℂ → ℂ → ℂ) : Prop where
  R_pos : 0 < R
  base : ∀ x ∈ X, h c₀ x = x
  analytic : ∀ x ∈ X, AnalyticOnNhd ℂ (fun w ↦ h w x) (ball c₀ R)
  inj : ∀ w ∈ ball c₀ R, InjOn (h w) X

/-- A uniformly bounded holomorphic motion of X ⊆ ℂ over ball c₀ R. -/
public structure BoundedHolomorphicMotion (c₀ : ℂ) (R : ℝ) (X : Set ℂ) (B : ℝ)
    (h : ℂ → ℂ → ℂ) : Prop extends HolomorphicMotion c₀ R X h where
  B_nonneg : 0 ≤ B
  bound : ∀ w ∈ ball c₀ R, ∀ x ∈ X, ‖h w x‖ ≤ B

public lemma HolomorphicMotion.mono_set {c₀ : ℂ} {R : ℝ} {X Y : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : HolomorphicMotion c₀ R Y h) (hXY : X ⊆ Y) : HolomorphicMotion c₀ R X h where
  R_pos := hm.R_pos
  base x hx := hm.base x (hXY hx)
  analytic x hx := hm.analytic x (hXY hx)
  inj w hw := (hm.inj w hw).mono hXY

public lemma HolomorphicMotion.mono_radius {c₀ : ℂ} {r R : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : HolomorphicMotion c₀ R X h) (hr : 0 < r) (hrR : r ≤ R) :
    HolomorphicMotion c₀ r X h where
  R_pos := hr
  base := hm.base
  analytic x hx := (hm.analytic x hx).mono (ball_subset_ball hrR)
  inj w hw := hm.inj w (ball_subset_ball hrR hw)

public lemma BoundedHolomorphicMotion.mono_set {c₀ : ℂ} {R B : ℝ} {X Y : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : BoundedHolomorphicMotion c₀ R Y B h) (hXY : X ⊆ Y) :
    BoundedHolomorphicMotion c₀ R X B h where
  toHolomorphicMotion := hm.toHolomorphicMotion.mono_set hXY
  B_nonneg := hm.B_nonneg
  bound w hw x hx := hm.bound w hw x (hXY hx)

public lemma BoundedHolomorphicMotion.mono_radius {c₀ : ℂ} {r R B : ℝ} {X : Set ℂ}
    {h : ℂ → ℂ → ℂ} (hm : BoundedHolomorphicMotion c₀ R X B h) (hr : 0 < r) (hrR : r ≤ R) :
    BoundedHolomorphicMotion c₀ r X B h where
  toHolomorphicMotion := hm.toHolomorphicMotion.mono_radius hr hrR
  B_nonneg := hm.B_nonneg
  bound w hw x hx := hm.bound w (ball_subset_ball hrR hw) x hx

/-- Hyperbolic dilatation bound K(ρ) = (1 + ρ) / (1 - ρ) from the λ-lemma
(Avila–Moreira §2.4). -/
@[expose] public def motionDilatation (ρ : ℝ) : ℝ := (1 + ρ) / (1 - ρ)

/-- Bi-Hölder exponent α(ρ) = (1 - ρ) / (1 + ρ) = 1 / K(ρ) from the λ-lemma. -/
@[expose] public def motionHolderExp (ρ : ℝ) : ℝ := (1 - ρ) / (1 + ρ)

public lemma motionHolderExp_pos {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    0 < motionHolderExp ρ :=
  div_pos (by linarith) (by linarith)

public lemma motionHolderExp_le_one {ρ : ℝ} (h0 : 0 ≤ ρ) :
    motionHolderExp ρ ≤ 1 := by
  unfold motionHolderExp
  rw [div_le_one (by linarith)]
  linarith

public lemma motionDilatation_ge_one {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    1 ≤ motionDilatation ρ := by
  unfold motionDilatation
  rw [one_le_div (by linarith)]
  linarith

public lemma motionHolderExp_mul_dilatation {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    motionHolderExp ρ * motionDilatation ρ = 1 := by
  unfold motionHolderExp motionDilatation
  have h1' : 1 - ρ ≠ 0 := by linarith
  have h2' : 1 + ρ ≠ 0 := by linarith
  field_simp [h1', h2']

/-! ### Unconditional Mañé–Sad–Sullivan λ-lemma: bi-Hölder distortion -/

/-- λ-lemma (raw two-sided logarithmic/power distortion) for any bounded holomorphic
motion over ball c₀ R: for w ∈ ball c₀ R with ρ = dist w c₀ / R < 1 and x, y ∈ X,
both (dist (h w x) (h w y) / (2B + 1))^(1+ρ) ≤ (dist x y / (2B + 1))^(1-ρ) and the
reverse inequality hold. Proved unconditionally via Perturbation.log_estimate. -/
public theorem lambda_lemma_biHolder_raw {c₀ : ℂ} {R B : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : BoundedHolomorphicMotion c₀ R X B h) {w : ℂ} (hw : w ∈ ball c₀ R)
    {x y : ℂ} (hx : x ∈ X) (hy : y ∈ X) :
    (dist (h w x) (h w y) / (2 * B + 1)) ^ (1 + dist w c₀ / R) ≤
      (dist x y / (2 * B + 1)) ^ (1 - dist w c₀ / R) ∧
    (dist x y / (2 * B + 1)) ^ (1 + dist w c₀ / R) ≤
      (dist (h w x) (h w y) / (2 * B + 1)) ^ (1 - dist w c₀ / R) := by
  have hR : 0 < R := hm.R_pos
  have hM : 0 < 2 * B + 1 := by linarith [hm.B_nonneg]
  have hρ0 : 0 ≤ dist w c₀ / R := div_nonneg dist_nonneg hR.le
  have hρ1 : dist w c₀ / R < 1 := (div_lt_one hR).mpr (mem_ball.mp hw)
  by_cases hxy : x = y
  · subst hxy
    simp only [dist_self, zero_div,
      Real.zero_rpow (by linarith : (1 + dist w c₀ / R) ≠ 0),
      Real.zero_rpow (by linarith : (1 - dist w c₀ / R) ≠ 0), le_refl, and_self]
  · let e : ℂ := (w - c₀) / (R : ℂ)
    have he_norm : ‖e‖ = dist w c₀ / R := by
      simp only [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, dist_eq_norm]
    have he_lt : ‖e‖ < 1 := by rwa [he_norm]
    let φ : ℂ → ℂ := fun z ↦ c₀ + (R : ℂ) * z
    have hφ_maps : MapsTo φ (ball 0 1) (ball c₀ R) := by
      intro z hz
      rw [mem_ball_zero_iff] at hz
      rw [mem_ball, dist_eq_norm]
      have hsub : φ z - c₀ = (R : ℂ) * z := by simp [φ]
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
      calc R * ‖z‖ < R * 1 := mul_lt_mul_of_pos_left hz hR
        _ = R := mul_one R
    have hφ_ana : AnalyticOnNhd ℂ φ (ball 0 1) := fun z _ ↦
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have hφ_zero : φ 0 = c₀ := by simp [φ]
    have hφ_e : φ e = w := by
      simp only [φ, e]
      have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      field_simp [hRne]
      ring
    let diff : ℂ → ℂ := fun z ↦ h (φ z) x - h (φ z) y
    have hdiff_ne : ∀ z ∈ ball (0 : ℂ) 1, diff z ≠ 0 := by
      intro z hz
      exact sub_ne_zero.mpr ((hm.inj (φ z) (hφ_maps hz)).ne hx hy hxy)
    have hdiff_ana : AnalyticOnNhd ℂ diff (ball 0 1) := fun z hz ↦
      ((hm.analytic x hx (φ z) (hφ_maps hz)).comp (hφ_ana z hz)).sub
        ((hm.analytic y hy (φ z) (hφ_maps hz)).comp (hφ_ana z hz))
    let g : ℂ → ℂ := fun z ↦ (diff z)⁻¹
    have hg_ana : AnalyticOnNhd ℂ g (ball 0 1) := fun z hz ↦
      (hdiff_ana z hz).inv (hdiff_ne z hz)
    have hg_gt : ∀ z ∈ ball (0 : ℂ) 1, 1 < (2 * B + 1) * ‖g z‖ := by
      intro z hz
      have hpos : 0 < ‖diff z‖ := norm_pos_iff.mpr (hdiff_ne z hz)
      have hle : ‖diff z‖ ≤ 2 * B := by
        calc ‖diff z‖ ≤ ‖h (φ z) x‖ + ‖h (φ z) y‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add (hm.bound _ (hφ_maps hz) x hx) (hm.bound _ (hφ_maps hz) y hy)
          _ = 2 * B := by ring
      have hlt : ‖diff z‖ < 2 * B + 1 := by linarith
      unfold g
      rw [norm_inv, ← div_eq_mul_inv, one_lt_div hpos]
      exact hlt
    have hlog := Perturbation.log_estimate hg_ana hM hg_gt he_lt
    have hlog_eq : ∀ z ∈ ball (0 : ℂ) 1,
        Real.log ((2 * B + 1) * ‖g z‖) = -Real.log (‖diff z‖ / (2 * B + 1)) := by
      intro z hz
      unfold g
      rw [norm_inv, ← div_eq_mul_inv, ← Real.log_inv, inv_div]
    rw [hlog_eq e (mem_ball_zero_iff.mpr he_lt), hlog_eq 0 (mem_ball_self one_pos),
      he_norm] at hlog
    have hdiff_e : ‖diff e‖ = dist (h w x) (h w y) := by
      simp only [diff, hφ_e, dist_eq_norm]
    have hdiff_0 : ‖diff 0‖ = dist x y := by
      simp only [diff, hφ_zero, hm.base x hx, hm.base y hy, dist_eq_norm]
    rw [hdiff_e, hdiff_0] at hlog
    have hpos_e : 0 < dist (h w x) (h w y) / (2 * B + 1) := by
      rw [← hdiff_e]
      exact div_pos (norm_pos_iff.mpr (hdiff_ne e (mem_ball_zero_iff.mpr he_lt))) hM
    have hpos_0 : 0 < dist x y / (2 * B + 1) := by
      rw [← hdiff_0]
      exact div_pos (norm_pos_iff.mpr (hdiff_ne 0 (mem_ball_self one_pos))) hM
    simp only [Real.rpow_def_of_pos hpos_e, Real.rpow_def_of_pos hpos_0, Real.exp_le_exp]
    constructor <;> nlinarith [hlog.1, hlog.2]

/-- λ-lemma (explicit two-sided bi-Hölder bound) with exponent
motionHolderExp ρ = (1 - ρ) / (1 + ρ):
dist (h w x) (h w y) ≤ (2B + 1) · (dist x y / (2B + 1)) ^ ((1 - ρ) / (1 + ρ))
and symmetrically for dist x y. -/
public theorem lambda_lemma_holder {c₀ : ℂ} {R B : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : BoundedHolomorphicMotion c₀ R X B h) {w : ℂ} (hw : w ∈ ball c₀ R)
    {x y : ℂ} (hx : x ∈ X) (hy : y ∈ X) :
    dist (h w x) (h w y) ≤
      (2 * B + 1) * (dist x y / (2 * B + 1)) ^ motionHolderExp (dist w c₀ / R) ∧
    dist x y ≤
      (2 * B + 1) * (dist (h w x) (h w y) / (2 * B + 1)) ^ motionHolderExp (dist w c₀ / R) := by
  have hM : 0 < 2 * B + 1 := by linarith [hm.B_nonneg]
  have hR : 0 < R := hm.R_pos
  have hρ0 : 0 ≤ dist w c₀ / R := div_nonneg dist_nonneg hR.le
  have h1p : 0 < 1 + dist w c₀ / R := by linarith
  have hraw := lambda_lemma_biHolder_raw hm hw hx hy
  have step : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      (a / (2 * B + 1)) ^ (1 + dist w c₀ / R) ≤ (b / (2 * B + 1)) ^ (1 - dist w c₀ / R) →
      a ≤ (2 * B + 1) * (b / (2 * B + 1)) ^ motionHolderExp (dist w c₀ / R) := by
    intro a b ha hb hab
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg ha hM.le) _) hab
      (inv_nonneg.mpr h1p.le)
    rw [← Real.rpow_mul (div_nonneg ha hM.le), mul_inv_cancel₀ h1p.ne', Real.rpow_one,
      ← Real.rpow_mul (div_nonneg hb hM.le), ← div_eq_mul_inv] at h1
    change a / (2 * B + 1) ≤ (b / (2 * B + 1)) ^ motionHolderExp (dist w c₀ / R) at h1
    exact (div_le_iff₀' hM).mp h1
  exact ⟨step dist_nonneg dist_nonneg hraw.1, step dist_nonneg dist_nonneg hraw.2⟩

/-- Every fiber map h w of a bounded holomorphic motion over ball c₀ R is
uniformly continuous on X. -/
public theorem lambda_lemma_uniformContinuousOn {c₀ : ℂ} {R B : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : BoundedHolomorphicMotion c₀ R X B h) {w : ℂ} (hw : w ∈ ball c₀ R) :
    UniformContinuousOn (h w) X := by
  have hM : 0 < 2 * B + 1 := by linarith [hm.B_nonneg]
  have hR : 0 < R := hm.R_pos
  have hρ0 : 0 ≤ dist w c₀ / R := div_nonneg dist_nonneg hR.le
  have hρ1 : dist w c₀ / R < 1 := (div_lt_one hR).mpr (mem_ball.mp hw)
  set α := motionHolderExp (dist w c₀ / R)
  have hα : 0 < α := motionHolderExp_pos hρ0 hρ1
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  let δ : ℝ := (2 * B + 1) * (min (ε / (2 * (2 * B + 1))) 1) ^ (1 / α)
  have hmin_pos : 0 < min (ε / (2 * (2 * B + 1))) 1 :=
    lt_min (div_pos hε (by positivity)) zero_lt_one
  refine ⟨δ, by positivity, fun x hx y hy hxy ↦ ?_⟩
  have hbound := (lambda_lemma_holder hm hw hx hy).1
  have hdiv : dist x y / (2 * B + 1) < (min (ε / (2 * (2 * B + 1))) 1) ^ (1 / α) := by
    rwa [div_lt_iff₀' hM]
  have hrpow : (dist x y / (2 * B + 1)) ^ α ≤ min (ε / (2 * (2 * B + 1))) 1 := by
    calc (dist x y / (2 * B + 1)) ^ α
        ≤ ((min (ε / (2 * (2 * B + 1))) 1) ^ (1 / α)) ^ α :=
          Real.rpow_le_rpow (div_nonneg dist_nonneg hM.le) hdiv.le hα.le
      _ = min (ε / (2 * (2 * B + 1))) 1 := by
          rw [← Real.rpow_mul hmin_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  calc dist (h w x) (h w y)
      ≤ (2 * B + 1) * (dist x y / (2 * B + 1)) ^ α := hbound
    _ ≤ (2 * B + 1) * min (ε / (2 * (2 * B + 1))) 1 :=
        mul_le_mul_of_nonneg_left hrpow hM.le
    _ ≤ (2 * B + 1) * (ε / (2 * (2 * B + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hM.le
    _ = ε / 2 := by field_simp [hM.ne']
    _ < ε := half_lt_self hε

/-! ### Unconditional λ-lemma extension to closure X -/

/-- Canonical extension of a holomorphic motion h on X to closure X via
limit along 𝓝[X] z. -/
@[expose] public def motionExt (X : Set ℂ) (h : ℂ → ℂ → ℂ) (w z : ℂ) : ℂ :=
  limUnder (𝓝[X] z) (h w)

/-- For any bounded holomorphic motion over ball c₀ R, h w converges along 𝓝[X] z
to motionExt X h w z for every z ∈ closure X. -/
public theorem motionExt_tendsto {c₀ : ℂ} {R B : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : BoundedHolomorphicMotion c₀ R X B h) {w : ℂ} (hw : w ∈ ball c₀ R)
    {z : ℂ} (hz : z ∈ closure X) :
    Tendsto (h w) (𝓝[X] z) (𝓝 (motionExt X h w z)) := by
  have hne : (𝓝[X] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hcauchy_src : Cauchy (𝓝[X] z) :=
    (cauchy_nhds (a := z)).mono' hne inf_le_left
  have huc : UniformContinuousOn (h w) X := lambda_lemma_uniformContinuousOn hm hw
  have hcauchy_img : Cauchy (map (h w) (𝓝[X] z)) := by
    rw [Metric.cauchy_iff] at hcauchy_src ⊢
    refine ⟨hne.map (h w), fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    obtain ⟨t, ht, htdiam⟩ := hcauchy_src.2 δ hδ
    refine ⟨h w '' (t ∩ X), Filter.image_mem_map (Filter.inter_mem ht self_mem_nhdsWithin), ?_⟩
    rintro _ ⟨x, ⟨hxt, hxX⟩, rfl⟩ _ ⟨y, ⟨hyt, hyX⟩, rfl⟩
    exact hδ_uc x hxX y hyX (htdiam x hxt y hyt)
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy_img
  exact tendsto_nhds_limUnder ⟨L, hL⟩

public lemma motionExt_eq_on {c₀ : ℂ} {R B : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : BoundedHolomorphicMotion c₀ R X B h) {w : ℂ} (hw : w ∈ ball c₀ R)
    {x : ℂ} (hx : x ∈ X) :
    motionExt X h w x = h w x := by
  have : (𝓝[X] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hx)
  have hcont : ContinuousWithinAt (h w) X x :=
    (lambda_lemma_uniformContinuousOn hm hw).continuousOn x hx
  exact tendsto_nhds_unique (motionExt_tendsto hm hw (subset_closure hx)) hcont

public lemma motionExt_base {c₀ : ℂ} {R B : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : BoundedHolomorphicMotion c₀ R X B h) {z : ℂ} (hz : z ∈ closure X) :
    motionExt X h c₀ z = z := by
  have : (𝓝[X] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have h0 : c₀ ∈ ball c₀ R := mem_ball_self hm.R_pos
  have h1 : Tendsto (h c₀) (𝓝[X] z) (𝓝 (motionExt X h c₀ z)) :=
    motionExt_tendsto hm h0 hz
  have h2 : Tendsto (h c₀) (𝓝[X] z) (𝓝 z) := by
    have heq : h c₀ =ᶠ[𝓝[X] z] _root_.id :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ hm.base x hx
    exact (tendsto_id.mono_left inf_le_left).congr' heq.symm
  exact tendsto_nhds_unique h1 h2

public lemma motionExt_bound {c₀ : ℂ} {R B : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : BoundedHolomorphicMotion c₀ R X B h) {w : ℂ} (hw : w ∈ ball c₀ R)
    {z : ℂ} (hz : z ∈ closure X) :
    ‖motionExt X h w z‖ ≤ B := by
  have : (𝓝[X] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hlim : Tendsto (fun x ↦ ‖h w x‖) (𝓝[X] z) (𝓝 ‖motionExt X h w z‖) :=
    (motionExt_tendsto hm hw hz).norm
  exact le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦
    hm.bound w hw x hx)

/-- The canonical extension motionExt X h satisfies the exact same two-sided
bi-Hölder inequality on closure X. -/
public theorem motionExt_holder {c₀ : ℂ} {R B : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : BoundedHolomorphicMotion c₀ R X B h) {w : ℂ} (hw : w ∈ ball c₀ R)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ closure X) (hz₂ : z₂ ∈ closure X) :
    dist (motionExt X h w z₁) (motionExt X h w z₂) ≤
      (2 * B + 1) * (dist z₁ z₂ / (2 * B + 1)) ^ motionHolderExp (dist w c₀ / R) ∧
    dist z₁ z₂ ≤
      (2 * B + 1) *
        (dist (motionExt X h w z₁) (motionExt X h w z₂) / (2 * B + 1)) ^
          motionHolderExp (dist w c₀ / R) := by
  have hM : 0 < 2 * B + 1 := by linarith [hm.B_nonneg]
  have hR : 0 < R := hm.R_pos
  have hρ0 : 0 ≤ dist w c₀ / R := div_nonneg dist_nonneg hR.le
  have hρ1 : dist w c₀ / R < 1 := (div_lt_one hR).mpr (mem_ball.mp hw)
  set α := motionHolderExp (dist w c₀ / R)
  have hα : 0 < α := motionHolderExp_pos hρ0 hρ1
  obtain ⟨u, huX, hu⟩ := mem_closure_iff_seq_limit.mp hz₁
  obtain ⟨v, hvX, hv⟩ := mem_closure_iff_seq_limit.mp hz₂
  have htu : Tendsto (fun n ↦ h w (u n)) atTop (𝓝 (motionExt X h w z₁)) :=
    (motionExt_tendsto hm hw hz₁).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      u hu (.of_forall huX))
  have htv : Tendsto (fun n ↦ h w (v n)) atTop (𝓝 (motionExt X h w z₂)) :=
    (motionExt_tendsto hm hw hz₂).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      v hv (.of_forall hvX))
  have hdist_uv : Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 (dist z₁ z₂)) :=
    hu.dist hv
  have hdist_huv : Tendsto (fun n ↦ dist (h w (u n)) (h w (v n))) atTop
      (𝓝 (dist (motionExt X h w z₁) (motionExt X h w z₂))) :=
    htu.dist htv
  have hcont_rpow : Continuous fun t : ℝ ↦ (2 * B + 1) * (t / (2 * B + 1)) ^ α :=
    continuous_const.mul ((continuous_id.div_const _).rpow_const fun _ ↦ Or.inr hα.le)
  constructor
  · exact le_of_tendsto_of_tendsto hdist_huv ((hcont_rpow.tendsto _).comp hdist_uv)
      (.of_forall fun n ↦ (lambda_lemma_holder hm hw (huX n) (hvX n)).1)
  · exact le_of_tendsto_of_tendsto hdist_uv ((hcont_rpow.tendsto _).comp hdist_huv)
      (.of_forall fun n ↦ (lambda_lemma_holder hm hw (huX n) (hvX n)).2)

public theorem motionExt_injOn {c₀ : ℂ} {R B : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : BoundedHolomorphicMotion c₀ R X B h) {w : ℂ} (hw : w ∈ ball c₀ R) :
    InjOn (motionExt X h w) (closure X) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hR : 0 < R := hm.R_pos
  have hρ0 : 0 ≤ dist w c₀ / R := div_nonneg dist_nonneg hR.le
  have hρ1 : dist w c₀ / R < 1 := (div_lt_one hR).mpr (mem_ball.mp hw)
  have hα : 0 < motionHolderExp (dist w c₀ / R) := motionHolderExp_pos hρ0 hρ1
  have h2 := (motionExt_holder hm hw hz₁ hz₂).2
  rw [heq, dist_self, zero_div, Real.zero_rpow hα.ne', mul_zero] at h2
  exact dist_le_zero.mp h2

/-- Leaf analyticity in the λ-lemma: for every z ∈ closure X, the extended leaf
w ↦ motionExt X h w z is holomorphic (AnalyticOnNhd ℂ) on ball c₀ R.
Proved unconditionally via uniform_analytic_lim on compact subdisks ball c₀ r. -/
public theorem motionExt_analytic {c₀ : ℂ} {R B : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : BoundedHolomorphicMotion c₀ R X B h) {z : ℂ} (hz : z ∈ closure X) :
    AnalyticOnNhd ℂ (fun w ↦ motionExt X h w z) (ball c₀ R) := by
  intro w₀ hw₀
  have hR : 0 < R := hm.R_pos
  have hM : 0 < 2 * B + 1 := by linarith [hm.B_nonneg]
  set r : ℝ := (dist w₀ c₀ + R) / 2 with hr_def
  have hr_gt : dist w₀ c₀ < r := by
    have : dist w₀ c₀ < R := mem_ball.mp hw₀
    linarith [hr_def]
  have hr_pos : 0 < r := lt_of_le_of_lt dist_nonneg hr_gt
  have hr_lt : r < R := by
    have : dist w₀ c₀ < R := mem_ball.mp hw₀
    linarith [hr_def]
  obtain ⟨u, huX, hu⟩ := mem_closure_iff_seq_limit.mp hz
  set ρ_max := r / R
  have hρ_max0 : 0 ≤ ρ_max := div_nonneg hr_pos.le hR.le
  have hρ_max1 : ρ_max < 1 := (div_lt_one hR).mpr hr_lt
  set α_min := motionHolderExp ρ_max
  have hα_min : 0 < α_min := motionHolderExp_pos hρ_max0 hρ_max1
  have hunif : TendstoUniformlyOn (fun n w ↦ h w (u n)) (fun w ↦ motionExt X h w z)
      atTop (ball c₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcont : Continuous fun t : ℝ ↦ (2 * B + 1) * (t / (2 * B + 1)) ^ α_min :=
      continuous_const.mul ((continuous_id.div_const _).rpow_const fun _ ↦ Or.inr hα_min.le)
    have hlim : Tendsto (fun n ↦ (2 * B + 1) * (dist (u n) z / (2 * B + 1)) ^ α_min)
        atTop (𝓝 0) := by
      have h0 : (2 * B + 1) * (0 / (2 * B + 1)) ^ α_min = 0 := by
        rw [zero_div, Real.zero_rpow hα_min.ne', mul_zero]
      rw [← h0]
      exact (hcont.tendsto 0).comp (tendsto_iff_dist_tendsto_zero.mp hu)
    have hsmall_dist : ∀ᶠ n in atTop, dist (u n) z ≤ 2 * B + 1 :=
      (tendsto_iff_dist_tendsto_zero.mp hu).eventually (ge_mem_nhds hM)
    filter_upwards [hlim.eventually (gt_mem_nhds hε), hsmall_dist] with n hn hdu w hw
    have hwR : w ∈ ball c₀ R := ball_subset_ball hr_lt.le hw
    rw [dist_comm, ← motionExt_eq_on hm hwR (huX n)]
    have hhold := (motionExt_holder hm hwR (subset_closure (huX n)) hz).1
    have hρ_le : dist w c₀ / R ≤ ρ_max :=
      div_le_div_of_nonneg_right (mem_ball.mp hw).le hR.le
    have hα_ge : α_min ≤ motionHolderExp (dist w c₀ / R) := by
      unfold α_min motionHolderExp
      have h1 : 0 < 1 + dist w c₀ / R := by linarith [div_nonneg (dist_nonneg (x := w) (y := c₀)) hR.le]
      have h2 : 0 < 1 + ρ_max := by linarith
      rw [div_le_div_iff₀ h2 h1]
      nlinarith
    have hdiv_le_one : dist (u n) z / (2 * B + 1) ≤ 1 := (div_le_one hM).mpr hdu
    have hrpow_le : (dist (u n) z / (2 * B + 1)) ^ motionHolderExp (dist w c₀ / R) ≤
        (dist (u n) z / (2 * B + 1)) ^ α_min := by
      by_cases hd0 : dist (u n) z = 0
      · rw [hd0, zero_div, Real.zero_rpow (motionHolderExp_pos
          (div_nonneg dist_nonneg hR.le) ((div_lt_one hR).mpr (mem_ball.mp hwR))).ne',
          Real.zero_rpow hα_min.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge
          (div_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hd0)) hM) hdiv_le_one hα_ge
    calc dist (motionExt X h w (u n)) (motionExt X h w z)
        ≤ (2 * B + 1) * (dist (u n) z / (2 * B + 1)) ^ motionHolderExp (dist w c₀ / R) := hhold
      _ ≤ (2 * B + 1) * (dist (u n) z / (2 * B + 1)) ^ α_min :=
          mul_le_mul_of_nonneg_left hrpow_le hM.le
      _ < ε := hn
  have hana_sub : AnalyticOnNhd ℂ (fun w ↦ motionExt X h w z) (ball c₀ r) :=
    uniform_analytic_lim isOpen_ball
      (fun n ↦ (hm.analytic (u n) (huX n)).mono (ball_subset_ball hr_lt.le)) hunif
  exact hana_sub w₀ (mem_ball.mpr hr_gt)

/-- Full unconditional λ-lemma (closure extension): any bounded holomorphic motion
h of X over ball c₀ R extends canonically to a bounded holomorphic motion
motionExt X h of closure X over ball c₀ R with the same bound B. -/
public theorem lambda_lemma_boundedMotion {c₀ : ℂ} {R B : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : BoundedHolomorphicMotion c₀ R X B h) :
    BoundedHolomorphicMotion c₀ R (closure X) B (motionExt X h) where
  R_pos := hm.R_pos
  base _ hz := motionExt_base hm hz
  analytic _ hz := motionExt_analytic hm hz
  inj _ hw := motionExt_injOn hm hw
  B_nonneg := hm.B_nonneg
  bound _ hw _ hz := motionExt_bound hm hw hz

/-- Uniqueness of continuous extension to closure X for each fiber w ∈ ball c₀ R. -/
public theorem motionExt_unique {c₀ : ℂ} {R B : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : BoundedHolomorphicMotion c₀ R X B h) {w : ℂ} (hw : w ∈ ball c₀ R)
    {g : ℂ → ℂ} (hg : ContinuousOn g (closure X)) (heq : EqOn g (h w) X) :
    EqOn g (motionExt X h w) (closure X) := by
  intro z hz
  have : (𝓝[X] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have h1 : Tendsto g (𝓝[X] z) (𝓝 (g z)) :=
    (hg z hz).mono_left (nhdsWithin_mono z subset_closure)
  have h2 : Tendsto g (𝓝[X] z) (𝓝 (motionExt X h w z)) :=
    (motionExt_tendsto hm hw hz).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (heq hx).symm)
  exact tendsto_nhds_unique h1 h2

/-- Joint continuity in the λ-lemma: (w, z) ↦ motionExt X h w z is jointly
continuous on ball c₀ R ×ˢ closure X. -/
public theorem motionExt_continuousOn_prod {c₀ : ℂ} {R B : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : BoundedHolomorphicMotion c₀ R X B h) :
    ContinuousOn (fun p : ℂ × ℂ ↦ motionExt X h p.1 p.2) (ball c₀ R ×ˢ closure X) := by
  rintro ⟨w₀, z₀⟩ ⟨hw₀, hz₀⟩
  have hR : 0 < R := hm.R_pos
  have hM : 0 < 2 * B + 1 := by linarith [hm.B_nonneg]
  set r : ℝ := (dist w₀ c₀ + R) / 2 with hr_def
  have hr_gt : dist w₀ c₀ < r := by linarith [mem_ball.mp hw₀, hr_def]
  have hr_pos : 0 < r := lt_of_le_of_lt dist_nonneg hr_gt
  have hr_lt : r < R := by linarith [mem_ball.mp hw₀, hr_def]
  set α_min := motionHolderExp (r / R)
  have hα_min : 0 < α_min := motionHolderExp_pos (div_nonneg hr_pos.le hR.le) ((div_lt_one hR).mpr hr_lt)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcont_w : ContinuousAt (fun w ↦ motionExt X h w z₀) w₀ :=
    (motionExt_analytic hm hz₀ w₀ hw₀).continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp hcont_w (ε / 2) (half_pos hε)
  have hcont_rpow : Continuous fun t : ℝ ↦ (2 * B + 1) * (t / (2 * B + 1)) ^ α_min :=
    continuous_const.mul ((continuous_id.div_const _).rpow_const fun _ ↦ Or.inr hα_min.le)
  have h0_rpow : (2 * B + 1) * (0 / (2 * B + 1)) ^ α_min = 0 := by
    rw [zero_div, Real.zero_rpow hα_min.ne', mul_zero]
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.mp (hcont_rpow.continuousAt (x := 0))
    (ε / 2) (half_pos hε)
  let δ : ℝ := min (min δ₁ (r - dist w₀ c₀)) (min δ₂ (2 * B + 1))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ (by linarith)) (lt_min hδ₂ hM)
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨w, z⟩ ⟨hw, hz⟩ hp
  have hw_dist : dist w w₀ < δ := lt_of_le_of_lt (le_max_left _ _) hp
  have hz_dist : dist z z₀ < δ := lt_of_le_of_lt (le_max_right _ _) hp
  have hw_r : dist w c₀ < r := by
    have htri : dist w c₀ ≤ dist w w₀ + dist w₀ c₀ := dist_triangle _ _ _
    have hw_sub : dist w w₀ < r - dist w₀ c₀ :=
      lt_of_lt_of_le hw_dist (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have hw_δ₁ : dist w w₀ < δ₁ :=
    lt_of_lt_of_le hw_dist (le_trans (min_le_left _ _) (min_le_left _ _))
  have hz_δ₂ : dist z z₀ < δ₂ :=
    lt_of_lt_of_le hz_dist (le_trans (min_le_right _ _) (min_le_left _ _))
  have hz_M : dist z z₀ ≤ 2 * B + 1 :=
    (lt_of_lt_of_le hz_dist (le_trans (min_le_right _ _) (min_le_right _ _))).le
  have h1 : dist (motionExt X h w z₀) (motionExt X h w₀ z₀) < ε / 2 := hδ₁_spec hw_δ₁
  have h2 : dist (motionExt X h w z) (motionExt X h w z₀) < ε / 2 := by
    have hhold := (motionExt_holder hm hw hz hz₀).1
    have hρ_le : dist w c₀ / R ≤ r / R := div_le_div_of_nonneg_right hw_r.le hR.le
    have hα_ge : α_min ≤ motionHolderExp (dist w c₀ / R) := by
      unfold α_min motionHolderExp
      have ha : 0 < 1 + dist w c₀ / R := by linarith [div_nonneg (dist_nonneg (x := w) (y := c₀)) hR.le]
      have hb : 0 < 1 + r / R := by linarith [div_nonneg hr_pos.le hR.le]
      rw [div_le_div_iff₀ hb ha]
      nlinarith
    have hrpow_le : (dist z z₀ / (2 * B + 1)) ^ motionHolderExp (dist w c₀ / R) ≤
        (dist z z₀ / (2 * B + 1)) ^ α_min := by
      by_cases hd0 : dist z z₀ = 0
      · rw [hd0, zero_div, Real.zero_rpow (motionHolderExp_pos
          (div_nonneg dist_nonneg hR.le) ((div_lt_one hR).mpr (mem_ball.mp hw))).ne',
          Real.zero_rpow hα_min.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge
          (div_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hd0)) hM) ((div_le_one hM).mpr hz_M) hα_ge
    have hspec := hδ₂_spec (x := dist z z₀) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact hz_δ₂)
    have hnn : 0 ≤ (2 * B + 1) * (dist z z₀ / (2 * B + 1)) ^ α_min :=
      mul_nonneg hM.le (Real.rpow_nonneg (div_nonneg dist_nonneg hM.le) _)
    rw [h0_rpow, Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hspec
    calc dist (motionExt X h w z) (motionExt X h w z₀)
        ≤ (2 * B + 1) * (dist z z₀ / (2 * B + 1)) ^ motionHolderExp (dist w c₀ / R) := hhold
      _ ≤ (2 * B + 1) * (dist z z₀ / (2 * B + 1)) ^ α_min :=
          mul_le_mul_of_nonneg_left hrpow_le hM.le
      _ < ε / 2 := hspec
  calc dist (motionExt X h w z) (motionExt X h w₀ z₀)
      ≤ dist (motionExt X h w z) (motionExt X h w z₀) +
        dist (motionExt X h w z₀) (motionExt X h w₀ z₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

/-! ### Real-symmetric holomorphic motions (Avila–Moreira §2.4.1) -/

/-- A holomorphic motion over ball c₀ R is real-symmetric if c₀ is real,
X is conjugation-invariant, and h (conj w) (conj x) = conj (h w x). -/
public structure RealSymmetricMotion (c₀ : ℂ) (R : ℝ) (X : Set ℂ) (h : ℂ → ℂ → ℂ) : Prop where
  c₀_real : conj c₀ = c₀
  X_symm : ∀ x ∈ X, conj x ∈ X
  h_symm : ∀ w ∈ ball c₀ R, ∀ x ∈ X, h (conj w) (conj x) = conj (h w x)

/-- Real symmetry is preserved by the canonical λ-lemma extension to closure X. -/
public theorem motionExt_realSymmetric {c₀ : ℂ} {R B : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : BoundedHolomorphicMotion c₀ R X B h)
    (hsym : RealSymmetricMotion c₀ R X h) :
    RealSymmetricMotion c₀ R (closure X) (motionExt X h) where
  c₀_real := hsym.c₀_real
  X_symm z hz := by
    obtain ⟨u, huX, hu⟩ := mem_closure_iff_seq_limit.mp hz
    exact mem_closure_iff_seq_limit.mpr ⟨fun n ↦ conj (u n), fun n ↦ hsym.X_symm _ (huX n),
      Complex.continuous_conj.continuousAt.tendsto.comp hu⟩
  h_symm w hw z hz := by
    have hw_conj : conj w ∈ ball c₀ R := by
      rw [mem_ball, ← hsym.c₀_real, Complex.dist_eq, ← map_sub, Complex.norm_conj,
        ← Complex.dist_eq]
      exact mem_ball.mp hw
    obtain ⟨u, huX, hu⟩ := mem_closure_iff_seq_limit.mp hz
    have hz_conj : conj z ∈ closure X := by
      exact mem_closure_iff_seq_limit.mpr ⟨fun n ↦ conj (u n), fun n ↦ hsym.X_symm _ (huX n),
        Complex.continuous_conj.continuousAt.tendsto.comp hu⟩
    have h1 : Tendsto (fun n ↦ h (conj w) (conj (u n))) atTop
        (𝓝 (motionExt X h (conj w) (conj z))) :=
      (motionExt_tendsto hm hw_conj hz_conj).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_conj.continuousAt.tendsto.comp hu)
          (.of_forall fun n ↦ hsym.X_symm _ (huX n)))
    have h2 : Tendsto (fun n ↦ conj (h w (u n))) atTop (𝓝 (conj (motionExt X h w z))) :=
      Complex.continuous_conj.continuousAt.tendsto.comp
        ((motionExt_tendsto hm hw hz).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (.of_forall huX)))
    have heq : (fun n ↦ h (conj w) (conj (u n))) = (fun n ↦ conj (h w (u n))) :=
      funext fun n ↦ hsym.h_symm w hw (u n) (huX n)
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2

/-! ### Transition / holonomy maps (Avila–Moreira §2.4) -/

/-- Transition (holonomy) map h[w₁, w₂] : h w₁ '' X → h w₂ '' X sending
h w₁ x ↦ h w₂ x. -/
@[expose] public def holonomy (h : ℂ → ℂ → ℂ) (X : Set ℂ) (w₁ w₂ : ℂ) : ℂ → ℂ :=
  fun z ↦ h w₂ (Function.invFunOn (h w₁) X z)

public lemma holonomy_apply {c₀ : ℂ} {R : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : HolomorphicMotion c₀ R X h) {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ ball c₀ R)
    {x : ℂ} (hx : x ∈ X) :
    holonomy h X w₁ w₂ (h w₁ x) = h w₂ x := by
  unfold holonomy
  have hinv := (hm.inj w₁ hw₁).leftInvOn_invFunOn hx
  rw [hinv]

public lemma holonomy_self {c₀ : ℂ} {R : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : HolomorphicMotion c₀ R X h) {w : ℂ} (hw : w ∈ ball c₀ R)
    {z : ℂ} (hz : z ∈ h w '' X) :
    holonomy h X w w z = z := by
  rcases hz with ⟨x, hx, rfl⟩
  exact holonomy_apply hm hw hx

public lemma holonomy_comp {c₀ : ℂ} {R : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : HolomorphicMotion c₀ R X h) {w₁ w₂ w₃ : ℂ}
    (hw₁ : w₁ ∈ ball c₀ R) (hw₂ : w₂ ∈ ball c₀ R)
    {z : ℂ} (hz : z ∈ h w₁ '' X) :
    holonomy h X w₂ w₃ (holonomy h X w₁ w₂ z) = holonomy h X w₁ w₃ z := by
  rcases hz with ⟨x, hx, rfl⟩
  rw [holonomy_apply hm hw₁ hx, holonomy_apply hm hw₂ hx, holonomy_apply hm hw₁ hx]

public theorem holonomy_bijOn {c₀ : ℂ} {R : ℝ} {X : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hm : HolomorphicMotion c₀ R X h) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ ball c₀ R) (hw₂ : w₂ ∈ ball c₀ R) :
    BijOn (holonomy h X w₁ w₂) (h w₁ '' X) (h w₂ '' X) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [holonomy_apply hm hw₁ hx]
    exact ⟨x, hx, rfl⟩
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    rw [holonomy_apply hm hw₁ hx₁, holonomy_apply hm hw₁ hx₂] at heq
    rw [hm.inj w₂ hw₂ hx₁ hx₂ heq]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨h w₁ x, ⟨x, hx, rfl⟩, holonomy_apply hm hw₁ hx⟩

/-! ### General-annulus extremal-length modulus-to-area bounds -/

/-- Unconditional general-annulus modulus-to-area lower bound (Loewner / extremal length):
if every curve γ ∈ Γ has Euclidean length lineLen (fun _ ↦ 1) γ ≥ d (d > 0), then
ENNReal.ofReal (d ^ 2) * curveModulus A Γ ≤ volume A. -/
public theorem curveModulus_le_volume_div_sq {A : Set ℂ} {Γ : Set (ℝ → ℂ)} {d : ℝ}
    (hd : 0 < d)
    (hlen : ∀ γ ∈ Γ, ENNReal.ofReal d ≤ lineLen (fun _ ↦ 1) γ) :
    ENNReal.ofReal (d ^ 2) * curveModulus A Γ ≤ volume A := by
  let ρ : ℂ → ℝ≥0∞ := fun _ ↦ ENNReal.ofReal (1 / d)
  have hρ_adm : AdmissibleMetric Γ ρ := by
    refine ⟨measurable_const, fun γ hγ ↦ ?_⟩
    unfold lineLen
    have hconst : ∫⁻ t in Icc (0 : ℝ) 1, ρ (γ t) * ENNReal.ofReal ‖deriv γ t‖ =
        ENNReal.ofReal (1 / d) * lineLen (fun _ ↦ 1) γ := by
      unfold lineLen
      simp only [ρ, one_mul]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hconst]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal ((1 / d) * d) := by
          rw [one_div_mul_cancel hd.ne', ENNReal.ofReal_one]
      _ = ENNReal.ofReal (1 / d) * ENNReal.ofReal d :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (1 / d) * lineLen (fun _ ↦ 1) γ := by
          gcongr
          exact hlen γ hγ
  have hmod : curveModulus A Γ ≤ metricArea A ρ := curveModulus_le hρ_adm
  have harea : metricArea A ρ = ENNReal.ofReal (1 / d ^ 2) * volume A := by
    unfold metricArea
    simp only [ρ]
    rw [setLIntegral_const, ← ENNReal.ofReal_pow (by positivity), one_div_pow, mul_comm]
  calc ENNReal.ofReal (d ^ 2) * curveModulus A Γ
      ≤ ENNReal.ofReal (d ^ 2) * metricArea A ρ := by gcongr
    _ = (ENNReal.ofReal (d ^ 2) * ENNReal.ofReal (1 / d ^ 2)) * volume A := by
        rw [harea, mul_assoc]
    _ = volume A := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (pow_pos hd 2).ne',
          ENNReal.ofReal_one, one_mul]

/-- Combining curveModulus_le_mul_of_qc with curveModulus_le_volume_div_sq:
if a K-quasiconformal C¹ map f sends A to f '' A and all image curves in
(f ∘ ·) '' Γ have length at least d > 0, then
ENNReal.ofReal (d ^ 2) * curveModulus A Γ ≤ ENNReal.ofReal K * volume (f '' A). -/
public theorem volume_ge_of_qc_curveModulus {A : Set ℂ} {Γ : Set (ℝ → ℂ)}
    {f : ℂ → ℂ} {f' : ℂ → (ℂ →L[ℝ] ℂ)} {K d : ℝ}
    (hK : 0 < K) (hd : 0 < d) (hA : MeasurableSet A)
    (hf_meas : Measurable f) (hf'_meas : Measurable fun z ↦ ‖f' z‖)
    (hf_deriv : ∀ z ∈ A, HasFDerivWithinAt f (f' z) A z)
    (hf_inj : InjOn f A)
    (hqc : ∀ z ∈ A, ‖f' z‖ ^ 2 ≤ K * |(f' z).det|)
    (hchain : ∀ γ ∈ Γ, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (f ∘ γ) t‖ ≤ ‖f' (γ t)‖ * ‖deriv γ t‖)
    (hlen : ∀ γ ∈ Γ, ENNReal.ofReal d ≤ lineLen (fun _ ↦ 1) (f ∘ γ)) :
    ENNReal.ofReal (d ^ 2) * curveModulus A Γ ≤ ENNReal.ofReal K * volume (f '' A) := by
  have h1 := curveModulus_le_mul_of_qc hK hA hf_meas hf'_meas hf_deriv hf_inj hqc hchain
  have h2 : ENNReal.ofReal (d ^ 2) * curveModulus (f '' A) ((fun γ ↦ f ∘ γ) '' Γ) ≤
      volume (f '' A) := by
    refine curveModulus_le_volume_div_sq hd ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact hlen γ hγ
  calc ENNReal.ofReal (d ^ 2) * curveModulus A Γ
      ≤ ENNReal.ofReal (d ^ 2) *
          (ENNReal.ofReal K * curveModulus (f '' A) ((fun γ ↦ f ∘ γ) '' Γ)) := by
        gcongr
    _ = ENNReal.ofReal K *
          (ENNReal.ofReal (d ^ 2) * curveModulus (f '' A) ((fun γ ↦ f ∘ γ) '' Γ)) := by
        ring
    _ ≤ ENNReal.ofReal K * volume (f '' A) := by gcongr

/-! ### Phase-parameter transfer [CPhPa1] wired into PuzzleSystem & Quasiconformal -/

/-- Phase-parameter transfer data ([CPhPa1], Avila–Moreira Lemma 3.1):
a null-preserving bijection χ : U → Λ between a phase-space puzzle piece U and
a parameter-space parapuzzle piece Λ that transfers phase-space area-density bounds
strictly below 1 to parameter-space area-density bounds strictly below 1 via a
quasiconformal distortion function η : ℝ → ℝ. -/
public structure CPhPa1Transfer (γ : ℝ) (U Λ : Set ℂ) (χ : ℂ → ℂ) (η : ℝ → ℝ) : Prop where
  γ_ge_one : 1 ≤ γ
  homeo : Quasiconformal.BimeasurableNullHomeo χ U Λ
  η_lt_one : ∀ α < 1, η α < 1
  density_transfer : ∀ E ⊆ U, ∀ α : ℝ,
    volume E ≤ ENNReal.ofReal α * volume U →
    volume (χ '' E) ≤ ENNReal.ofReal (η α) * volume Λ

/-- Any CPhPa1Transfer from a parameter window W ⊆ M into M sending
coreExceptional into NR yields a Quasiconformal.StraighteningWindow NR W. -/
@[expose] public def straighteningWindow_of_CPhPa1 {γ : ℝ} {W V NR : Set ℂ} {χ : ℂ → ℂ} {η : ℝ → ℝ}
    (hW_M : W ⊆ M) (hV_M : V ⊆ M)
    (hT : CPhPa1Transfer γ W V χ η)
    (hexc : ∀ c ∈ W, c ∈ coreExceptional → χ c ∈ NR) :
    Quasiconformal.StraighteningWindow NR W where
  subset_M := hW_M
  χ := χ
  maps_M c hc := hV_M (hT.homeo.bij.mapsTo hc)
  pullback_null T hTM hT0 := by
    have hTV : volume (T ∩ V) = 0 := measure_mono_null inter_subset_left hT0
    have hback := hT.homeo.backward_null (T ∩ V) inter_subset_right hTV
    refine measure_mono_null ?_ hback
    intro c ⟨hcW, hcT⟩
    exact ⟨hcW, hcT, hT.homeo.bij.mapsTo hcW⟩
  maps_exceptional := hexc

/-- Avila–Moreira NR₀ elimination via [CPhPa1]:
if a parapuzzle chain P for X ⊆ Λ₁ (volume Λ₁ ≠ ⊤) admits phase-space puzzle
pieces U j c with uniform phase-space density ≤ α < 1 beyond depth k, and
CPhPa1Transfer maps χ j c : U j c → P.piece j c with common quasiconformal
distortion function η sending E j c onto a superset of X ∩ P.piece j c, then
volume X = 0. Directly wires [CPhPa1] into ParapuzzleChain.null_of_uniform_density. -/
public theorem null_of_CPhPa1_parapuzzle_chain {Λ₁ X : Set ℂ} (hΛ₁ : volume Λ₁ ≠ ⊤)
    (P : ParapuzzleChain Λ₁ X) {γ α : ℝ} {k : ℕ} {η : ℝ → ℝ}
    (hα : α < 1)
    (U E : ℕ → ℂ → Set ℂ) (χ : ℕ → ℂ → ℂ → ℂ)
    (hE_sub : ∀ j > k, ∀ c ∈ X, E j c ⊆ U j c)
    (hphase_dens : ∀ j > k, ∀ c ∈ X,
      volume (E j c) ≤ ENNReal.ofReal α * volume (U j c))
    (hCPhPa1 : ∀ j > k, ∀ c ∈ X, CPhPa1Transfer γ (U j c) (P.piece j c) (χ j c) η)
    (hcover : ∀ j > k, ∀ c ∈ X, X ∩ P.piece j c ⊆ χ j c '' E j c) :
    volume X = 0 := by
  by_cases hX : X.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hX
    have hη : η α < 1 := (hCPhPa1 (k + 1) (Nat.lt_succ_self k) c₀ hc₀).η_lt_one α hα
    refine P.null_of_uniform_density hΛ₁ hη (k := k) ?_
    intro j hj c hc
    calc volume (X ∩ P.piece j c)
        ≤ volume (χ j c '' E j c) := measure_mono (hcover j hj c hc)
      _ ≤ ENNReal.ofReal (η α) * volume (P.piece j c) :=
          (hCPhPa1 j hj c hc).density_transfer (E j c) (hE_sub j hj c hc) α
            (hphase_dens j hj c hc)
  · rw [not_nonempty_iff_eq_empty.mp hX, measure_empty]

end
end MandelbrotArea.Periods.Parapuzzle
