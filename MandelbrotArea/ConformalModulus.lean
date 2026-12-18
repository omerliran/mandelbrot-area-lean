module

public import MandelbrotArea.PuzzleSystem
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Conformal modulus, Grötzsch superadditivity, and modulus-to-area bounds

Provides the conformal-modulus infrastructure used in Avila–Moreira
(arXiv:math/0306156, §2.1 and Appendix B, Lemmas B.2 and B.4):

* Round annuli `roundAnnulus z r R = {w | r < dist w z ∧ dist w z < R}`,
  standard annulus `stdAnnulus r = roundAnnulus 0 1 r`, Avila–Moreira modulus
  `roundModulus r R = log (R / r)`, and normalized modulus
  `stdModulus r R = log (R / r) / (2 * π)`.
* Exact planar Lebesgue area-ratio bound for round annuli via `Complex.volume_ball`:
  `areaRatio V U ≤ exp (-2 * roundModulus r R) = exp (-4 * π * stdModulus r R)`
  whenever `V ⊆ ball z r` and `ball z R ⊆ U`.
* Ahlfors–Beurling extremal-length curve modulus `curveModulus A Γ` with
  unconditional proofs of:
  - monotonicity (`curveModulus_mono`),
  - binary and countable Grötzsch superadditivity (`grotzsch_add`, `grotzsch_tsum`),
  - analytic `K`-quasiconformal quasi-invariance (`curveModulus_le_mul_of_qc`)
    via Mathlib's Jacobian change-of-variables theorem, and
  - conformal invariance (`curveModulus_conformal_eq`).
* Direct connections to `AreaDensity` and `PuzzleSystem`:
  - `null_of_linear_roundModulus` (Avila–Moreira Lemma B.2): linear growth of
    round-annulus moduli along laminar parameter domains implies
    `volume (limsup E atTop) = 0`.
  - `exp_decay_of_linear_modulus` and `uniform_bound_lt_one_of_linear_modulus`
    (Avila–Moreira Lemmas B.4–B.5): linear modulus growth + exponential
    modulus-to-area-density bound yields summable central losses and a uniform
    area-density bound strictly below `1`.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

/-! ### Round annuli and round modulus -/

/-- Open round annulus centered at `z` with inner radius `r` and outer radius `R`. -/
@[expose] public def roundAnnulus (z : ℂ) (r R : ℝ) : Set ℂ :=
  {w : ℂ | r < dist w z ∧ dist w z < R}

/-- Standard annulus `A_r = {w ∈ ℂ | 1 < |w| < r}` (Avila–Moreira §2.1). -/
@[expose] public def stdAnnulus (r : ℝ) : Set ℂ :=
  roundAnnulus 0 1 r

public lemma isOpen_roundAnnulus (z : ℂ) (r R : ℝ) : IsOpen (roundAnnulus z r R) :=
  (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

public lemma measurableSet_roundAnnulus (z : ℂ) (r R : ℝ) :
    MeasurableSet (roundAnnulus z r R) :=
  (isOpen_roundAnnulus z r R).measurableSet

public lemma roundAnnulus_subset_ball (z : ℂ) (r R : ℝ) :
    roundAnnulus z r R ⊆ ball z R :=
  fun _ hw ↦ hw.2

public lemma disjoint_ball_roundAnnulus (z : ℂ) (r R : ℝ) :
    Disjoint (ball z r) (roundAnnulus z r R) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr (le_of_lt h1) h2.1

public lemma roundAnnulus_mono {z : ℂ} {r₁ r₂ R₁ R₂ : ℝ} (hr : r₁ ≤ r₂) (hR : R₂ ≤ R₁) :
    roundAnnulus z r₂ R₂ ⊆ roundAnnulus z r₁ R₁ :=
  fun _ hw ↦ ⟨lt_of_le_of_lt hr hw.1, lt_of_lt_of_le hw.2 hR⟩

/-- Round-annulus modulus in Avila–Moreira's convention `mod(A_r) = ln(r)`:
`roundModulus r R = log (R / r)` for `0 < r ≤ R`, and `0` otherwise. -/
@[expose] public def roundModulus (r R : ℝ) : ℝ :=
  if 0 < r ∧ r ≤ R then Real.log (R / r) else 0

/-- Normalized round-annulus modulus `(1 / 2π) log (R / r)`. -/
@[expose] public def stdModulus (r R : ℝ) : ℝ :=
  roundModulus r R / (2 * Real.pi)

public lemma roundModulus_of_le {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    roundModulus r R = Real.log (R / r) := by
  unfold roundModulus
  simp [hr, hR]

public lemma roundModulus_nonneg (r R : ℝ) : 0 ≤ roundModulus r R := by
  unfold roundModulus
  split_ifs with h
  · exact Real.log_nonneg ((one_le_div h.1).mpr h.2)
  · exact le_rfl

public lemma roundModulus_pos {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    0 < roundModulus r R := by
  rw [roundModulus_of_le hr hR.le]
  exact Real.log_pos ((one_lt_div hr).mpr hR)

public lemma roundModulus_self (r : ℝ) : roundModulus r r = 0 := by
  unfold roundModulus
  split_ifs with h
  · rw [div_self h.1.ne', Real.log_one]
  · rfl

public lemma roundModulus_add {r s R : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hsR : s ≤ R) :
    roundModulus r s + roundModulus s R = roundModulus r R := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  rw [roundModulus_of_le hr hrs, roundModulus_of_le hs hsR,
    roundModulus_of_le hr (hrs.trans hsR),
    ← Real.log_mul (div_pos hs hr).ne' (div_pos (lt_of_lt_of_le hs hsR) hs).ne']
  congr 1
  field_simp

public lemma roundModulus_scale {c r R : ℝ} (hc : 0 < c) :
    roundModulus (c * r) (c * R) = roundModulus r R := by
  unfold roundModulus
  have hiff : (0 < c * r ∧ c * r ≤ c * R) ↔ (0 < r ∧ r ≤ R) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨pos_of_mul_pos_right h1 hc.le, le_of_mul_le_mul_left h2 hc⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_pos hc h1, mul_le_mul_of_nonneg_left h2 hc.le⟩
  by_cases h : 0 < r ∧ r ≤ R
  · simp [hiff.mpr h, h, mul_div_mul_left R r hc.ne']
  · simp [mt hiff.mp h, h]

public lemma roundModulus_mono {r₁ r₂ R₁ R₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (h2 : r₂ ≤ R₂) (hR : R₂ ≤ R₁) :
    roundModulus r₂ R₂ ≤ roundModulus r₁ R₁ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr
  have hR₂ : 0 < R₂ := lt_of_lt_of_le hr₂ h2
  rw [roundModulus_of_le hr₂ h2, roundModulus_of_le hr₁ (hr.trans (h2.trans hR))]
  refine Real.log_le_log (div_pos hR₂ hr₂) ?_
  exact div_le_div₀ (le_trans hR₂.le hR) hR hr₁ hr

public lemma roundModulus_eq_two_pi_mul_stdModulus (r R : ℝ) :
    roundModulus r R = 2 * Real.pi * stdModulus r R := by
  unfold stdModulus
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp

/-! ### Exact round-annulus volume and area-ratio bounds -/

public lemma volume_ball_toReal (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (volume (ball z r)).toReal = r ^ 2 * Real.pi := by
  rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal]
  rfl

public lemma volume_ball_ne_top (z : ℂ) (r : ℝ) : volume (ball z r) ≠ ⊤ := by
  rw [Complex.volume_ball]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top

/-- Exact measure bound from a separating round annulus:
if `V ⊆ ball z r` and `ball z R ⊆ U` with `0 < r ≤ R`, then
`volume V ≤ ENNReal.ofReal (exp (-2 * roundModulus r R)) * volume U`. -/
public theorem volume_le_exp_neg_two_roundModulus_mul {z : ℂ} {r R : ℝ} {V U : Set ℂ}
    (hr : 0 < r) (hR : r ≤ R) (hV : V ⊆ ball z r) (hU : ball z R ⊆ U) :
    volume V ≤ ENNReal.ofReal (Real.exp (-2 * roundModulus r R)) * volume U := by
  have hRpos : 0 < R := lt_of_lt_of_le hr hR
  have hexp : Real.exp (-2 * roundModulus r R) = (r / R) ^ 2 := by
    rw [roundModulus_of_le hr hR]
    have hlog : -2 * Real.log (R / r) = Real.log ((r / R) ^ 2) := by
      rw [Real.log_pow, Real.log_div hr.ne' hRpos.ne', Real.log_div hRpos.ne' hr.ne']
      ring
    rw [hlog, Real.exp_log (by positivity)]
  calc volume V
      ≤ volume (ball z r) := measure_mono hV
    _ = ENNReal.ofReal (r ^ 2) * ↑NNReal.pi := by
        rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr.le]
    _ = ENNReal.ofReal ((r / R) ^ 2) * (ENNReal.ofReal (R ^ 2) * ↑NNReal.pi) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
    _ = ENNReal.ofReal (Real.exp (-2 * roundModulus r R)) * volume (ball z R) := by
        rw [hexp, Complex.volume_ball, ← ENNReal.ofReal_pow hRpos.le]
    _ ≤ ENNReal.ofReal (Real.exp (-2 * roundModulus r R)) * volume U := by
        gcongr

/-- Exact area-ratio bound from a separating round annulus:
`areaRatio V U ≤ exp (-2 * roundModulus r R)`. -/
public theorem areaRatio_le_exp_neg_two_roundModulus {z : ℂ} {r R : ℝ} {V U : Set ℂ}
    (hr : 0 < r) (hR : r ≤ R) (hV : V ⊆ ball z r) (hU : ball z R ⊆ U)
    (hfin : volume U ≠ ⊤) :
    areaRatio V U ≤ Real.exp (-2 * roundModulus r R) := by
  have hRpos : 0 < R := lt_of_lt_of_le hr hR
  have hUpos : 0 < (volume U).toReal := by
    have hball_pos : 0 < (volume (ball z R)).toReal := by
      rw [volume_ball_toReal z hRpos.le]
      positivity
    exact lt_of_lt_of_le hball_pos (ENNReal.toReal_mono hfin (measure_mono hU))
  unfold areaRatio
  rw [div_le_iff₀ hUpos]
  have hmeas : volume (V ∩ U) ≤ ENNReal.ofReal (Real.exp (-2 * roundModulus r R)) * volume U :=
    (measure_mono inter_subset_left).trans
      (volume_le_exp_neg_two_roundModulus_mul hr hR hV hU)
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hmeas
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htoReal
  exact htoReal

/-- Equivalent area-ratio bound in terms of normalized modulus `stdModulus r R = log(R/r)/(2π)`:
`areaRatio V U ≤ exp (-4 * π * stdModulus r R)`. -/
public theorem areaRatio_le_exp_neg_four_pi_stdModulus {z : ℂ} {r R : ℝ} {V U : Set ℂ}
    (hr : 0 < r) (hR : r ≤ R) (hV : V ⊆ ball z r) (hU : ball z R ⊆ U)
    (hfin : volume U ≠ ⊤) :
    areaRatio V U ≤ Real.exp (-4 * Real.pi * stdModulus r R) := by
  have h := areaRatio_le_exp_neg_two_roundModulus hr hR hV hU hfin
  rw [roundModulus_eq_two_pi_mul_stdModulus] at h
  convert h using 2
  ring

/-! ### Ahlfors–Beurling extremal-length conformal modulus and Grötzsch superadditivity -/

/-- Line-integral length `∫₀¹ ρ(γ(t)) |γ'(t)| dt` of a planar curve `γ : ℝ → ℂ`
with respect to a Borel metric `ρ : ℂ → ℝ≥0∞`. -/
@[expose] public def lineLen (ρ : ℂ → ℝ≥0∞) (γ : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) 1, ρ (γ t) * ENNReal.ofReal ‖deriv γ t‖

/-- Area `∫_A ρ(z)² dA(z)` of a metric `ρ : ℂ → ℝ≥0∞` on `A ⊆ ℂ`. -/
@[expose] public def metricArea (A : Set ℂ) (ρ : ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z in A, (ρ z) ^ 2

/-- A metric `ρ : ℂ → ℝ≥0∞` is admissible for a curve family `Γ` if it is measurable
and gives every curve in `Γ` length at least `1`. -/
@[expose] public def AdmissibleMetric (Γ : Set (ℝ → ℂ)) (ρ : ℂ → ℝ≥0∞) : Prop :=
  Measurable ρ ∧ ∀ γ ∈ Γ, 1 ≤ lineLen ρ γ

/-- Ahlfors–Beurling extremal-length module of a curve family `Γ` in `A ⊆ ℂ`:
`curveModulus A Γ = inf { ∫_A ρ² dA : ρ admissible for Γ }`.
For the family of essential separating curves in an annulus `A`, this equals
the normalized conformal modulus `mod(A) / (2π)`. -/
@[expose] public def curveModulus (A : Set ℂ) (Γ : Set (ℝ → ℂ)) : ℝ≥0∞ :=
  ⨅ (ρ : ℂ → ℝ≥0∞) (_ : AdmissibleMetric Γ ρ), metricArea A ρ

public lemma curveModulus_le {A : Set ℂ} {Γ : Set (ℝ → ℂ)} {ρ : ℂ → ℝ≥0∞}
    (hρ : AdmissibleMetric Γ ρ) :
    curveModulus A Γ ≤ metricArea A ρ :=
  iInf₂_le ρ hρ

/-- Monotonicity of curve-family modulus: shrinking the domain `A` and the curve family `Γ`
cannot increase `curveModulus`. -/
public theorem curveModulus_mono {A₁ A₂ : Set ℂ} {Γ₁ Γ₂ : Set (ℝ → ℂ)}
    (hA : A₁ ⊆ A₂) (hΓ : Γ₁ ⊆ Γ₂) :
    curveModulus A₁ Γ₁ ≤ curveModulus A₂ Γ₂ := by
  refine le_iInf₂ fun ρ hρ ↦ ?_
  have hρ₁ : AdmissibleMetric Γ₁ ρ := ⟨hρ.1, fun γ hγ ↦ hρ.2 γ (hΓ hγ)⟩
  exact (curveModulus_le hρ₁).trans (lintegral_mono_set hA)

/-- Binary Grötzsch superadditivity: if `A₁, A₂ ⊆ A` are disjoint measurable subsets
and `Γ₁, Γ₂ ⊆ Γ` are subfamilies of curves, then
`curveModulus A₁ Γ₁ + curveModulus A₂ Γ₂ ≤ curveModulus A Γ`. -/
public theorem grotzsch_add {A A₁ A₂ : Set ℂ} {Γ Γ₁ Γ₂ : Set (ℝ → ℂ)}
    (hA₁ : A₁ ⊆ A) (hA₂ : A₂ ⊆ A) (hM₂ : MeasurableSet A₂)
    (hdisj : Disjoint A₁ A₂) (hΓ₁ : Γ₁ ⊆ Γ) (hΓ₂ : Γ₂ ⊆ Γ) :
    curveModulus A₁ Γ₁ + curveModulus A₂ Γ₂ ≤ curveModulus A Γ := by
  refine le_iInf₂ fun ρ hρ ↦ ?_
  have h₁ : curveModulus A₁ Γ₁ ≤ metricArea A₁ ρ :=
    curveModulus_le ⟨hρ.1, fun γ hγ ↦ hρ.2 γ (hΓ₁ hγ)⟩
  have h₂ : curveModulus A₂ Γ₂ ≤ metricArea A₂ ρ :=
    curveModulus_le ⟨hρ.1, fun γ hγ ↦ hρ.2 γ (hΓ₂ hγ)⟩
  calc curveModulus A₁ Γ₁ + curveModulus A₂ Γ₂
      ≤ metricArea A₁ ρ + metricArea A₂ ρ := add_le_add h₁ h₂
    _ = metricArea (A₁ ∪ A₂) ρ := by
        unfold metricArea
        exact (lintegral_union hM₂ hdisj).symm
    _ ≤ metricArea A ρ := lintegral_mono_set (union_subset hA₁ hA₂)

/-- Countable Grötzsch superadditivity: for any pairwise disjoint sequence of measurable
subsets `A_i ⊆ A` and subfamilies `Γ_i ⊆ Γ`,
`∑' i, curveModulus (A i) (Γ i) ≤ curveModulus A Γ`. -/
public theorem grotzsch_tsum {ι : Type*} [Countable ι]
    {A : Set ℂ} {Aᵢ : ι → Set ℂ} {Γ : Set (ℝ → ℂ)} {Γᵢ : ι → Set (ℝ → ℂ)}
    (hsub : ∀ i, Aᵢ i ⊆ A) (hmeas : ∀ i, MeasurableSet (Aᵢ i))
    (hdisj : Pairwise (Disjoint on Aᵢ)) (hΓ : ∀ i, Γᵢ i ⊆ Γ) :
    ∑' i, curveModulus (Aᵢ i) (Γᵢ i) ≤ curveModulus A Γ := by
  refine le_iInf₂ fun ρ hρ ↦ ?_
  calc ∑' i, curveModulus (Aᵢ i) (Γᵢ i)
      ≤ ∑' i, metricArea (Aᵢ i) ρ :=
        ENNReal.tsum_le_tsum fun i ↦
          curveModulus_le ⟨hρ.1, fun γ hγ ↦ hρ.2 γ (hΓ i hγ)⟩
    _ = metricArea (⋃ i, Aᵢ i) ρ := by
        unfold metricArea
        exact (lintegral_iUnion hmeas hdisj _).symm
    _ ≤ metricArea A ρ := lintegral_mono_set (iUnion_subset hsub)

/-- Analytic `K`-quasiconformal quasi-invariance of `curveModulus`:
if `f : ℂ → ℂ` is injective and `C¹`-differentiable on a measurable set `A` with
`‖f'(z)‖² ≤ K · |det f'(z)|` on `A`, and every curve `γ ∈ Γ` satisfies the chain rule
`‖(f ∘ γ)'(t)‖ ≤ ‖f'(γ t)‖ · ‖γ'(t)‖` on `[0, 1]`, then
`curveModulus A Γ ≤ K · curveModulus (f '' A) ((f ∘ ·) '' Γ)`. -/
public theorem curveModulus_le_mul_of_qc {A : Set ℂ} {Γ : Set (ℝ → ℂ)}
    {f : ℂ → ℂ} {f' : ℂ → (ℂ →L[ℝ] ℂ)} {K : ℝ}
    (hK : 0 < K) (hA : MeasurableSet A)
    (hf_meas : Measurable f) (hf'_meas : Measurable fun z ↦ ‖f' z‖)
    (hf_deriv : ∀ z ∈ A, HasFDerivWithinAt f (f' z) A z)
    (hf_inj : InjOn f A)
    (hqc : ∀ z ∈ A, ‖f' z‖ ^ 2 ≤ K * |(f' z).det|)
    (hchain : ∀ γ ∈ Γ, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (f ∘ γ) t‖ ≤ ‖f' (γ t)‖ * ‖deriv γ t‖) :
    curveModulus A Γ ≤ ENNReal.ofReal K * curveModulus (f '' A) ((fun γ ↦ f ∘ γ) '' Γ) := by
  have hne : ENNReal.ofReal K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpos : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.mpr hK).ne'
  unfold curveModulus
  rw [ENNReal.mul_iInf (fun h ↦ absurd h hne)]
  refine le_iInf fun σ ↦ ?_
  by_cases hσ : AdmissibleMetric ((fun γ ↦ f ∘ γ) '' Γ) σ
  · rw [iInf_pos hσ]
    let ρ : ℂ → ℝ≥0∞ := fun z ↦ σ (f z) * ENNReal.ofReal ‖f' z‖
    have hρ_meas : Measurable ρ :=
      (hσ.1.comp hf_meas).mul (ENNReal.measurable_ofReal.comp hf'_meas)
    have hρ_adm : AdmissibleMetric Γ ρ := by
      refine ⟨hρ_meas, fun γ hγ ↦ ?_⟩
      have h1 := hσ.2 (f ∘ γ) ⟨γ, hγ, rfl⟩
      refine h1.trans ?_
      unfold lineLen
      refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
      dsimp only [ρ, Function.comp_apply]
      rw [mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _)]
      gcongr
      exact hchain γ hγ t ht
    refine (iInf₂_le ρ hρ_adm).trans ?_
    unfold metricArea
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hf_deriv hf_inj,
      ← lintegral_const_mul' _ _ hne]
    refine setLIntegral_mono' hA fun z hz ↦ ?_
    dsimp only [ρ]
    rw [mul_pow, ← ENNReal.ofReal_pow (norm_nonneg _)]
    calc σ (f z) ^ 2 * ENNReal.ofReal (‖f' z‖ ^ 2)
        ≤ σ (f z) ^ 2 * ENNReal.ofReal (K * |(f' z).det|) := by
          gcongr
          exact hqc z hz
      _ = ENNReal.ofReal K * (ENNReal.ofReal |(f' z).det| * σ (f z) ^ 2) := by
          rw [ENNReal.ofReal_mul hK.le]
          ring
  · rw [iInf_neg hσ, ENNReal.mul_top hpos]
    exact le_top

/-- Conformal invariance of `curveModulus`: if `f` and `g` are mutually inverse
`1`-quasiconformal (conformal) maps between measurable `A` and `B = f '' A`, then
`curveModulus (f '' A) ((f ∘ ·) '' Γ) = curveModulus A Γ`. -/
public theorem curveModulus_conformal_eq {A : Set ℂ} {Γ : Set (ℝ → ℂ)}
    {f g : ℂ → ℂ} {f' g' : ℂ → (ℂ →L[ℝ] ℂ)}
    (hA : MeasurableSet A) (hB : MeasurableSet (f '' A))
    (hf_meas : Measurable f) (hf'_meas : Measurable fun z ↦ ‖f' z‖)
    (hg_meas : Measurable g) (hg'_meas : Measurable fun z ↦ ‖g' z‖)
    (hf_deriv : ∀ z ∈ A, HasFDerivWithinAt f (f' z) A z)
    (hg_deriv : ∀ w ∈ f '' A, HasFDerivWithinAt g (g' w) (f '' A) w)
    (hf_inj : InjOn f A) (hg_inj : InjOn g (f '' A))
    (hinv_left : ∀ z ∈ A, g (f z) = z)
    (hγ_in : ∀ γ ∈ Γ, ∀ t, γ t ∈ A)
    (hf_conf : ∀ z ∈ A, ‖f' z‖ ^ 2 ≤ 1 * |(f' z).det|)
    (hg_conf : ∀ w ∈ f '' A, ‖g' w‖ ^ 2 ≤ 1 * |(g' w).det|)
    (hchain_f : ∀ γ ∈ Γ, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (f ∘ γ) t‖ ≤ ‖f' (γ t)‖ * ‖deriv γ t‖)
    (hchain_g : ∀ γ ∈ Γ, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (g ∘ (f ∘ γ)) t‖ ≤ ‖g' ((f ∘ γ) t)‖ * ‖deriv (f ∘ γ) t‖) :
    curveModulus (f '' A) ((fun γ ↦ f ∘ γ) '' Γ) = curveModulus A Γ := by
  apply le_antisymm
  · have h2 := curveModulus_le_mul_of_qc (A := f '' A) (Γ := (fun γ ↦ f ∘ γ) '' Γ)
      (K := 1) zero_lt_one hB hg_meas hg'_meas hg_deriv hg_inj hg_conf (by
        rintro _ ⟨γ, hγ, rfl⟩ t ht
        exact hchain_g γ hγ t ht)
    rw [ENNReal.ofReal_one, one_mul] at h2
    have hImg : g '' (f '' A) = A := by
      ext z
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rwa [hinv_left x hx]
      · intro hz
        exact ⟨f z, ⟨z, hz, rfl⟩, hinv_left z hz⟩
    have hFam : (fun γ ↦ g ∘ γ) '' ((fun γ ↦ f ∘ γ) '' Γ) = Γ := by
      ext γ
      constructor
      · rintro ⟨_, ⟨γ₀, hγ₀, rfl⟩, rfl⟩
        have heq : g ∘ (f ∘ γ₀) = γ₀ := funext fun t ↦ hinv_left (γ₀ t) (hγ_in γ₀ hγ₀ t)
        simpa only [heq] using hγ₀
      · intro hγ
        refine ⟨f ∘ γ, ⟨γ, hγ, rfl⟩, funext fun t ↦ hinv_left (γ t) (hγ_in γ hγ t)⟩
    rwa [hImg, hFam] at h2
  · have h1 := curveModulus_le_mul_of_qc (K := 1) zero_lt_one hA hf_meas hf'_meas
      hf_deriv hf_inj hf_conf hchain_f
    rwa [ENNReal.ofReal_one, one_mul] at h1

/-! ### Connections to Avila–Moreira Lemmas B.2 and B.4–B.5 -/

/-- **Avila–Moreira Lemma B.2 from round-annulus linear modulus growth**:
if for every `k ≥ k₀` and every `c ∈ E k`, there is a laminar open piece `U k c ⊆ Λ₁`
with `c ∈ U k c` and an inner subpiece `V k c` containing `E k ∩ U k c` separated from
`(U k c)ᶜ` by a round annulus of linearly growing modulus
`roundModulus (r k c) (R k c) ≥ δ · k` (`δ > 0`), then
`volume (limsup E atTop) = 0`. -/
public theorem null_of_linear_roundModulus {Λ₁ : Set ℂ} {E : ℕ → Set ℂ}
    (hΛ₁ : volume Λ₁ ≠ ⊤)
    (U V : ℕ → ℂ → Set ℂ)
    (z : ℕ → ℂ → ℂ) (r R : ℕ → ℂ → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (k₀ : ℕ)
    (hU_mem : ∀ k ≥ k₀, ∀ c ∈ E k, c ∈ U k c)
    (hU_sub : ∀ k ≥ k₀, ∀ c ∈ E k, U k c ⊆ Λ₁)
    (hU_open : ∀ k ≥ k₀, ∀ c ∈ E k, IsOpen (U k c))
    (hU_lam : ∀ k ≥ k₀, ∀ c₁ ∈ E k, ∀ c₂ ∈ E k,
      U k c₁ = U k c₂ ∨ Disjoint (U k c₁) (U k c₂))
    (hE_sub : ∀ k ≥ k₀, ∀ c ∈ E k, E k ∩ U k c ⊆ V k c)
    (hV_ball : ∀ k ≥ k₀, ∀ c ∈ E k, V k c ⊆ ball (z k c) (r k c))
    (hball_U : ∀ k ≥ k₀, ∀ c ∈ E k, ball (z k c) (R k c) ⊆ U k c)
    (hr_pos : ∀ k ≥ k₀, ∀ c ∈ E k, 0 < r k c)
    (hr_le : ∀ k ≥ k₀, ∀ c ∈ E k, r k c ≤ R k c)
    (hmod : ∀ k ≥ k₀, ∀ c ∈ E k, δ * (k : ℝ) ≤ roundModulus (r k c) (R k c)) :
    volume (limsup E atTop) = 0 := by
  let q : ℝ := Real.exp (-2 * δ)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hshift : limsup E atTop = limsup (fun k ↦ E (k + k₀)) atTop := by
    ext x
    simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion]
    constructor
    · intro h n
      obtain ⟨m, hm, hxm⟩ := h (n + k₀)
      exact ⟨m - k₀, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
    · intro h n
      obtain ⟨m, hm, hxm⟩ := h n
      exact ⟨m + k₀, by omega, hxm⟩
  rw [hshift]
  refine laminar_borel_cantelli_null (C := 1) (r := q) hΛ₁ zero_le_one hq0 hq1 ?_
  intro k
  have hk : k₀ ≤ k + k₀ := Nat.le_add_left k₀ k
  refine ⟨U (k + k₀), ?_, ?_, ?_⟩
  · intro c hc
    exact ⟨hU_mem _ hk c hc, hU_sub _ hk c hc, hU_open _ hk c hc⟩
  · intro c₁ hc₁ c₂ hc₂
    exact hU_lam _ hk c₁ hc₁ c₂ hc₂
  · intro c hc
    have hvol := (measure_mono (hE_sub _ hk c hc)).trans
      (volume_le_exp_neg_two_roundModulus_mul
        (hr_pos _ hk c hc) (hr_le _ hk c hc) (hV_ball _ hk c hc) (hball_U _ hk c hc))
    refine hvol.trans ?_
    gcongr
    rw [one_mul]
    have hmodk : δ * (k : ℝ) ≤ roundModulus (r (k + k₀) c) (R (k + k₀) c) := by
      have h1 := hmod (k + k₀) hk c hc
      have h2 : δ * (k : ℝ) ≤ δ * ((k + k₀ : ℕ) : ℝ) := by
        gcongr
        exact Nat.le_add_right k k₀
      exact h2.trans h1
    calc Real.exp (-2 * roundModulus (r (k + k₀) c) (R (k + k₀) c))
        ≤ Real.exp (-2 * (δ * (k : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ((k : ℝ) * (-2 * δ)) := by ring_nf
      _ = q ^ k := by rw [Real.exp_nat_mul]

/-- **Avila–Moreira Lemma B.4 (exponential decay from linear modulus growth)**:
if `ε n ≤ C · exp (-β · m n)` with `C ≥ 0, β > 0` and `m n ≥ δ · n - B` with `δ > 0`,
then `ε n ≤ (C · exp (β · B)) · (exp (-β · δ)) ^ n` and `Summable ε`. -/
public theorem exp_decay_of_linear_modulus {ε m : ℕ → ℝ} {C β δ B : ℝ}
    (hC : 0 ≤ C) (hβ : 0 < β) (hδ : 0 < δ)
    (hε0 : ∀ n, 0 ≤ ε n)
    (hbound : ∀ n, ε n ≤ C * Real.exp (-β * m n))
    (hlin : ∀ n : ℕ, δ * (n : ℝ) - B ≤ m n) :
    (∀ n, ε n ≤ (C * Real.exp (β * B)) * (Real.exp (-β * δ)) ^ n) ∧ Summable ε := by
  have hpt : ∀ n, ε n ≤ (C * Real.exp (β * B)) * (Real.exp (-β * δ)) ^ n := by
    intro n
    calc ε n ≤ C * Real.exp (-β * m n) := hbound n
      _ ≤ C * Real.exp (-β * (δ * (n : ℝ) - B)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hlin n])) hC
      _ = C * Real.exp (β * B + (n : ℝ) * (-β * δ)) := by ring_nf
      _ = (C * Real.exp (β * B)) * (Real.exp (-β * δ)) ^ n := by
          rw [Real.exp_add, Real.exp_nat_mul, mul_assoc]
  have hq0 : 0 ≤ Real.exp (-β * δ) := (Real.exp_pos _).le
  have hq1 : Real.exp (-β * δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hsum : Summable fun n ↦ (C * Real.exp (β * B)) * (Real.exp (-β * δ)) ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  exact ⟨hpt, Summable.of_nonneg_of_le hε0 hpt hsum⟩

/-- **Avila–Moreira Lemmas B.4 + B.5 combined**:
from linear modulus growth `m n ≥ δ · n - B`, exponential modulus-to-area-density
control `ε n ≤ C · exp (-β · m n)`, initial bound `α 2 < 1`, and the recursive
splitting inequality `α (n + 1) ≤ ε (n + 1) + (1 - ε (n + 1)) · α n`,
`α n` is uniformly bounded strictly below `1` for all `n ≥ 2`. -/
public theorem uniform_bound_lt_one_of_linear_modulus {α ε m : ℕ → ℝ} {C β δ B : ℝ}
    (hC : 0 ≤ C) (hβ : 0 < β) (hδ : 0 < δ)
    (hα2 : α 2 < 1)
    (hε0 : ∀ n, 0 ≤ ε n)
    (hε1 : ∀ n, ε n < 1)
    (hbound : ∀ n, ε n ≤ C * Real.exp (-β * m n))
    (hlin : ∀ n : ℕ, δ * (n : ℝ) - B ≤ m n)
    (hrec : ∀ n, 2 ≤ n → α (n + 1) ≤ ε (n + 1) + (1 - ε (n + 1)) * α n) :
    ∃ a < 1, ∀ n, 2 ≤ n → α n ≤ a := by
  have hsum := (exp_decay_of_linear_modulus hC hβ hδ hε0 hbound hlin).2
  exact uniform_bound_lt_one hα2 hε0 hε1 hrec hsum

end
end MandelbrotArea.Periods.Parapuzzle
