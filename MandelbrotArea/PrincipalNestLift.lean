module

public import MandelbrotArea.PrincipalNestModulus
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Holomorphic inverse-function curve lifting, non-vacuous quadratic double-lifts, and ball pullback

Removes lifting and containment hypotheses from `PrincipalNestModulus.lean` for
`goal:4f6cde68` (Avila–Moreira Theorem B.1), and supplies a concrete non-vacuous witness
for the repaired 2-sheeted covering pullback bound:

1. **Unconditional holomorphic inverse-function curve lifting** (`hasDerivAt_invFunOn_of_open_holomorphic_inj`,
   `curveModulus_le_of_open_holomorphic_inj`, `curveModulus_iter_quad_le_two_mul_of_open_inj`,
   `two_mul_outer_add_image_inner_le_two_mul_succ_of_open_inj`):
   on any open set `U ⊆ ℂ` where `f` is holomorphic, injective, and critical-free (`f' z ≠ 0`),
   the inverse `Function.invFunOn f U` is automatically holomorphic on the open image `f '' U`
   with derivative `(f' (g w))⁻¹`. Every `C¹` curve in `f '' U` therefore lifts canonically
   via `g ∘ γ''`, completely discharging the univalent curve-lifting hypothesis `hlift1` of
   `PrincipalNestModulus.curveModulus_iter_quad_le_two_mul_of_double_lift` and
   `two_mul_outer_add_image_inner_le_two_mul_succ` on the open interior `U_k \ closure Y_{k+2}`.
2. **Concrete non-vacuous antipodal double-lift on round annuli** (`quad_image_roundAnnulus`,
   `antipodalCircleCurve`, `antipodalCircleCurve_mem_enclosingCurves`,
   `stdModulus_sq_le_two_mul_curveModulus_roundAnnulus`):
   explicitly lifts every concentric circle `circleCurve c s` in `roundAnnulus c (r^2) (R^2)`
   to an antipodal `C¹` enclosing curve `antipodalCircleCurve s` in `roundAnnulus 0 r R`,
   instantiating the repaired `curveModulus_quad_le_two_mul_of_double_lift` on a nonempty
   concrete enclosing-curve family.
3. **Equipotential symmetry and quadratic ball-containment pullback**
   (`value_neg`, `neg_mem_equipotentialDomain_iff`, `pos_curveModulus_pullback_quad_of_ball_containment`,
   `pos_curveModulus_yoccozPrincipalAnnulus_of_diam_le`):
   proves `value c (-z) = value c z`, exact symmetry of `equipotentialDomain c R`,
   square-root pullback of round-ball containment under `quad c`, and diameter-based
   elimination of the inner-ball hypothesis `hK` in `pos_curveModulus_yoccozPrincipalAnnulus_of_ball_containment`.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Renorm Renorm.Julia

/-! ### 1. Unconditional holomorphic inverse-function curve lifting (discharging `hlift1`) -/

/-- A complex-differentiable map on an open set `U ⊆ ℂ` has a strict derivative at every point
of `U` (via holomorphicity `DifferentiableOn.analyticAt`). -/
public lemma hasStrictDerivAt_of_isOpen_hasDerivAt {U : Set ℂ} {f f' : ℂ → ℂ}
    (hU : IsOpen U) (hf : ∀ z ∈ U, HasDerivAt f (f' z) z) {z : ℂ} (hz : z ∈ U) :
    HasStrictDerivAt f (f' z) z := by
  have hdiff : DifferentiableOn ℂ f U :=
    fun w hw ↦ (hf w hw).differentiableAt.differentiableWithinAt
  have hana : AnalyticAt ℂ f z := hdiff.analyticAt (hU.mem_nhds hz)
  have hsd := hana.hasStrictDerivAt
  rwa [(hf z hz).deriv] at hsd

/-- Any holomorphic map with nonvanishing derivative on an open set `U ⊆ ℂ` has open image. -/
public theorem isOpen_image_of_open_holomorphic {U : Set ℂ} {f f' : ℂ → ℂ}
    (hU : IsOpen U) (hf : ∀ z ∈ U, HasDerivAt f (f' z) z) (hf'_ne : ∀ z ∈ U, f' z ≠ 0) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨z, hzU, rfl⟩
  have hsd := hasStrictDerivAt_of_isOpen_hasDerivAt hU hf hzU
  have hnhds : f '' U ∈ 𝓝 (f z) := hsd.map_nhds_eq (hf'_ne z hzU) ▸
    Filter.image_mem_map (hU.mem_nhds hzU)
  exact hnhds

/-- **Holomorphic inverse-function theorem on an open injective domain**:
if `U ⊆ ℂ` is open, `f` is holomorphic on `U` with `f' z ≠ 0` and `InjOn f U`, then
`Function.invFunOn f U` is differentiable at every `w ∈ f '' U` with derivative
`(f' (Function.invFunOn f U w))⁻¹`. -/
public theorem hasDerivAt_invFunOn_of_open_holomorphic_inj {U : Set ℂ} {f f' : ℂ → ℂ}
    (hU : IsOpen U) (hf : ∀ z ∈ U, HasDerivAt f (f' z) z)
    (hf_inj : InjOn f U) (hf'_ne : ∀ z ∈ U, f' z ≠ 0)
    {w : ℂ} (hw : w ∈ f '' U) :
    HasDerivAt (Function.invFunOn f U) (f' (Function.invFunOn f U w))⁻¹ w := by
  obtain ⟨z, hzU, rfl⟩ := hw
  have hinv_z : Function.invFunOn f U (f z) = z := hf_inj.leftInvOn_invFunOn hzU
  rw [hinv_z]
  have hsd := hasStrictDerivAt_of_isOpen_hasDerivAt hU hf hzU
  have hleft : ∀ᶠ x in 𝓝 z, Function.invFunOn f U (f x) = x := by
    filter_upwards [hU.mem_nhds hzU] with x hx
    exact hf_inj.leftInvOn_invFunOn hx
  exact (hsd.to_local_left_inverse (hf'_ne z hzU) hleft).hasDerivAt

/-- **Unconditional open-domain holomorphic injective modulus bound** (discharges `hlift1`):
if `U ⊆ ℂ` is open, `f` is holomorphic and injective on `U` with `f' z ≠ 0`, then for every
family `Γ''` of differentiable curves in `f '' U` whose canonical lifts `invFunOn f U ∘ γ''`
lie in `Γ'`, we have `curveModulus (f '' U) Γ'' ≤ curveModulus U Γ'`. -/
public theorem curveModulus_le_of_open_holomorphic_inj
    {U : Set ℂ} {Γ' Γ'' : Set (ℝ → ℂ)} {f f' : ℂ → ℂ}
    (hU : IsOpen U)
    (hf_deriv : ∀ z ∈ U, HasDerivAt f (f' z) z)
    (hf'_meas : Measurable f')
    (hf_inj : InjOn f U)
    (hf'_ne : ∀ z ∈ U, f' z ≠ 0)
    (hΓ'' : ∀ γ'' ∈ Γ'',
      (∀ t ∈ Icc (0 : ℝ) 1, γ'' t ∈ f '' U) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ'' (deriv γ'' t) t) ∧
      Function.invFunOn f U ∘ γ'' ∈ Γ') :
    curveModulus (f '' U) Γ'' ≤ curveModulus U Γ' := by
  refine curveModulus_le_of_holomorphic_inj_lift hU.measurableSet hf_deriv hf'_meas hf_inj hf'_ne ?_
  intro γ'' hγ''
  obtain ⟨hmem, hdiff, hlift_mem⟩ := hΓ'' γ'' hγ''
  refine ⟨Function.invFunOn f U ∘ γ'', hlift_mem, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨z, hzU, hz⟩ := hmem t ht
    simp only [Function.comp_apply, ← hz, hf_inj.leftInvOn_invFunOn hzU]
    exact hzU
  · intro t ht
    obtain ⟨z, hzU, hz⟩ := hmem t ht
    simp only [Function.comp_apply, ← hz, hf_inj.leftInvOn_invFunOn hzU]
  · intro t ht
    have hginv := hasDerivAt_invFunOn_of_open_holomorphic_inj hU hf_deriv hf_inj hf'_ne (hmem t ht)
    have hcomp_deriv : HasDerivAt (Function.invFunOn f U ∘ γ'')
        ((f' (Function.invFunOn f U (γ'' t)))⁻¹ * deriv γ'' t) t :=
      hginv.comp t (hdiff t ht)
    have hd : deriv (Function.invFunOn f U ∘ γ'') t =
        (f' (Function.invFunOn f U (γ'' t)))⁻¹ * deriv γ'' t := hcomp_deriv.deriv
    have hne : f' (Function.invFunOn f U (γ'' t)) ≠ 0 := by
      obtain ⟨z, hzU, hz⟩ := hmem t ht
      rw [← hz, hf_inj.leftInvOn_invFunOn hzU]
      exact hf'_ne z hzU
    have hmul : f' ((Function.invFunOn f U ∘ γ'') t) * deriv (Function.invFunOn f U ∘ γ'') t =
        deriv γ'' t := by
      simp only [Function.comp_apply, hd]
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [hmul]
    exact hdiff t ht

/-- **Concrete `(quad c)^[r]` degree-2 pullback bound on an open critical-free domain**
(discharges `hlift1` completely via the holomorphic inverse-function theorem):
if `A ⊆ {0}ᶜ` is open, `0 ∉ (quad c)^[j] '' A` for `1 ≤ j < r`, and `(quad c)^[r - 1]` is
injective on `quad c '' A`, then every family `Γ''` of differentiable curves in `(quad c)^[r] '' A`
whose canonical `(quad c)^[r - 1]`-lifts admit antipodal `quad c` double-lifts in `Γ` satisfies
`curveModulus ((quad c)^[r] '' A) Γ'' ≤ 2 * curveModulus A Γ`. -/
public theorem curveModulus_iter_quad_le_two_mul_of_open_inj {c : ℂ} {r : ℕ} (hr : 1 ≤ r)
    {A : Set ℂ} {Γ Γ'' : Set (ℝ → ℂ)}
    (hA : IsOpen A) (hA0 : (0 : ℂ) ∉ A)
    (hcrit : ∀ j, 1 ≤ j → j < r → ∀ z ∈ A, (quad c)^[j] z ≠ 0)
    (hinj : InjOn ((quad c)^[r - 1]) (quad c '' A))
    (hΓ'' : ∀ γ'' ∈ Γ'',
      (∀ t ∈ Icc (0 : ℝ) 1, γ'' t ∈ (quad c)^[r] '' A) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ'' (deriv γ'' t) t))
    (hlift2 : ∀ γ'' ∈ Γ'', ∃ γ ∈ Γ,
      Measurable γ ∧ Measurable (deriv γ) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        γ (t / 2) ∈ A ∧ γ (t / 2 + 1 / 2) = -γ (t / 2) ∧ γ (t / 2 + 1 / 2) ∈ A) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        quad c (γ (t / 2)) = Function.invFunOn ((quad c)^[r - 1]) (quad c '' A) (γ'' t)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        ‖deriv (Function.invFunOn ((quad c)^[r - 1]) (quad c '' A) ∘ γ'') t‖ =
          ‖2 * γ (t / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2)‖) ∧
        ‖deriv (Function.invFunOn ((quad c)^[r - 1]) (quad c '' A) ∘ γ'') t‖ =
          ‖2 * γ (t / 2 + 1 / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2 + 1 / 2)‖))) :
    curveModulus ((quad c)^[r] '' A) Γ'' ≤ 2 * curveModulus A Γ := by
  have himg_eq : (quad c)^[r] '' A = (quad c)^[r - 1] '' (quad c '' A) := by
    rw [← Set.image_comp]
    have hcomp : (quad c)^[r - 1] ∘ quad c = (quad c)^[r] := by
      have hr' : r = (r - 1) + 1 := by omega
      conv_rhs => rw [hr', Function.iterate_succ]
    rw [hcomp]
  have hqA_open : IsOpen (quad c '' A) := by
    refine isOpen_image_of_open_holomorphic hA (f' := fun z ↦ 2 * z) ?_ ?_
    · intro z _
      have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
        simpa [pow_one] using hasDerivAt_pow 2 z
      change HasDerivAt (fun w : ℂ ↦ w ^ 2 + c) (2 * z) z
      exact h1.add_const c
    · intro z hz
      exact mul_ne_zero (by norm_num) (fun hz0 ↦ hA0 (hz0 ▸ hz))
  let g' : ℂ → ℂ := fun w ↦ ∏ j ∈ Finset.range (r - 1), (2 * (quad c)^[j] w)
  have hg'_ne : ∀ w ∈ quad c '' A, g' w ≠ 0 := by
    rintro w ⟨z, hzA, rfl⟩
    have heq : deriv ((quad c)^[r - 1]) (quad c z) = g' (quad c z) :=
      (hasDerivAt_iter_quad c (r - 1) (quad c z)).deriv
    rw [← heq]
    refine deriv_iter_quad_ne_zero_of_orbit_ne_zero fun j hj ↦ ?_
    have hiter : (quad c)^[j] (quad c z) = (quad c)^[j + 1] z := by
      rw [← Function.iterate_succ_apply]
    rw [hiter]
    exact hcrit (j + 1) (by omega) (by omega) z hzA
  let Γ' : Set (ℝ → ℂ) := (Function.invFunOn ((quad c)^[r - 1]) (quad c '' A) ∘ ·) '' Γ''
  have hstep1 : curveModulus ((quad c)^[r - 1] '' (quad c '' A)) Γ'' ≤
      curveModulus (quad c '' A) Γ' :=
    curveModulus_le_of_open_holomorphic_inj hqA_open
      (fun w _ ↦ hasDerivAt_iter_quad c (r - 1) w)
      (continuous_iter_quad_deriv c (r - 1)).measurable
      hinj hg'_ne
      (fun γ'' hγ'' ↦ by
        obtain ⟨hm, hd⟩ := hΓ'' γ'' hγ''
        exact ⟨fun t ht ↦ himg_eq ▸ hm t ht, hd, ⟨γ'', hγ'', rfl⟩⟩)
  have hstep2 : curveModulus (quad c '' A) Γ' ≤ 2 * curveModulus A Γ :=
    curveModulus_quad_le_two_mul_of_double_lift hA.measurableSet hA0
      (by
        rintro _ ⟨γ'', hγ'', rfl⟩
        exact hlift2 γ'' hγ'')
  rw [himg_eq]
  exact hstep1.trans hstep2

/-- **Two-term principal-nest modulus recurrence on the open interior `I_open = U_k \ closure Y_{k+2}`**
(completely discharges `hlift1`):
`2 * mod(Y_{k+1} \ U_k) + mod((quad c)^[r_{k+1}] '' (U_k \ closure Y_{k+2})) ≤ 2 * mod(A_{k+1})`. -/
public theorem two_mul_outer_add_image_inner_le_two_mul_succ_of_open_inj
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    {R : ℝ} {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (h0_succ2 : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 2))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    {Γ_out Γ'' : Set (ℝ → ℂ)}
    (hΓ_out : Γ_out ⊆ enclosingCurves
      (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
      (yoccozPrincipalSubpiece c angles R d₀ k))
    (hinj : InjOn ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1) - 1])
      (quad c '' (yoccozPrincipalSubpiece c angles R d₀ k \
        closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))))
    (hΓ'' : ∀ γ'' ∈ Γ'',
      (∀ t ∈ Icc (0 : ℝ) 1, γ'' t ∈
        (quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)] ''
          (yoccozPrincipalSubpiece c angles R d₀ k \
            closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ'' (deriv γ'' t) t))
    (hlift2 : ∀ γ'' ∈ Γ'', ∃ γ ∈ enclosingCurves
        (yoccozPrincipalSubpiece c angles R d₀ k \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))
        (yoccozPrincipalPiece c angles R d₀ (k + 2)),
      Measurable γ ∧ Measurable (deriv γ) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        γ (t / 2) ∈ (yoccozPrincipalSubpiece c angles R d₀ k \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 2))) ∧
        γ (t / 2 + 1 / 2) = -γ (t / 2) ∧
        γ (t / 2 + 1 / 2) ∈ (yoccozPrincipalSubpiece c angles R d₀ k \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        quad c (γ (t / 2)) = Function.invFunOn
          ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1) - 1])
          (quad c '' (yoccozPrincipalSubpiece c angles R d₀ k \
            closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))) (γ'' t)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        ‖deriv (Function.invFunOn
            ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1) - 1])
            (quad c '' (yoccozPrincipalSubpiece c angles R d₀ k \
              closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))) ∘ γ'') t‖ =
          ‖2 * γ (t / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2)‖) ∧
        ‖deriv (Function.invFunOn
            ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1) - 1])
            (quad c '' (yoccozPrincipalSubpiece c angles R d₀ k \
              closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))) ∘ γ'') t‖ =
          ‖2 * γ (t / 2 + 1 / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2 + 1 / 2)‖))) :
    2 * curveModulus
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
        Γ_out +
      curveModulus
        ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)] ''
          (yoccozPrincipalSubpiece c angles R d₀ k \
            closure (yoccozPrincipalPiece c angles R d₀ (k + 2))))
        Γ'' ≤
    2 * curveModulus (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
      (enclosingCurves (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
        (yoccozPrincipalPiece c angles R d₀ (k + 2))) := by
  set I_open := yoccozPrincipalSubpiece c angles R d₀ k \
    closure (yoccozPrincipalPiece c angles R d₀ (k + 2))
  set I := yoccozPrincipalSubpiece c angles R d₀ k \
    yoccozPrincipalPiece c angles R d₀ (k + 2)
  have hI_open : IsOpen I_open :=
    (isOpen_yoccozPrincipalSubpiece h hang R d₀ k).sdiff isClosed_closure
  have hI_sub : I_open ⊆ I :=
    sdiff_subset_sdiff Subset.rfl subset_closure
  have hI0 : (0 : ℂ) ∉ I_open := fun h0 ↦ h0.2 (subset_closure h0_succ2)
  have hr_pos : 1 ≤ yoccozPrincipalReturnTime c angles R d₀ (k + 1) :=
    returnTime_pos hrec_succ
  have hpull : curveModulus
        ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)] '' I_open) Γ'' ≤
      2 * curveModulus I_open
        (enclosingCurves I_open (yoccozPrincipalPiece c angles R d₀ (k + 2))) :=
    curveModulus_iter_quad_le_two_mul_of_open_inj hr_pos hI_open hI0
      (fun j hj1 hjr z hz ↦ zero_not_mem_iter_yoccozPrincipalSubpiece hcut hrec_succ hj1 hjr hz.1)
      hinj hΓ'' hlift2
  have hmono : curveModulus I_open
        (enclosingCurves I_open (yoccozPrincipalPiece c angles R d₀ (k + 2))) ≤
      curveModulus I (enclosingCurves I (yoccozPrincipalPiece c angles R d₀ (k + 2))) :=
    curveModulus_mono hI_sub (enclosingCurves_mono hI_sub Subset.rfl)
  have hsplit := grotzsch_yoccozPrincipalAnnulus_split h hang R d₀ k hrec_succ hΓ_out Subset.rfl
  calc 2 * curveModulus
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
          Γ_out +
        curveModulus ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)] '' I_open) Γ''
      ≤ 2 * curveModulus
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
          Γ_out +
        2 * curveModulus I (enclosingCurves I (yoccozPrincipalPiece c angles R d₀ (k + 2))) :=
        add_le_add_right (hpull.trans (mul_le_mul_right hmono 2)) _
    _ = 2 * (curveModulus
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
          Γ_out +
        curveModulus I (enclosingCurves I (yoccozPrincipalPiece c angles R d₀ (k + 2)))) := by
        rw [mul_add]
    _ ≤ 2 * curveModulus (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
          (enclosingCurves (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
            (yoccozPrincipalPiece c angles R d₀ (k + 2))) :=
        mul_le_mul_right hsplit 2

/-! ### 2. Concrete non-vacuous antipodal double-lift on round annuli -/

/-- Exact image of a centered round annulus under `quad c`:
`quad c '' roundAnnulus 0 r R = roundAnnulus c (r ^ 2) (R ^ 2)` for `0 ≤ r`. -/
public theorem quad_image_roundAnnulus (c : ℂ) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    quad c '' roundAnnulus 0 r R = roundAnnulus c (r ^ 2) (R ^ 2) := by
  ext w
  simp only [mem_image, roundAnnulus, mem_ofPred_eq, dist_zero_right, Complex.dist_eq]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    have hsub : quad c z - c = z ^ 2 := by unfold quad; ring
    rw [hsub, norm_pow]
    exact ⟨sq_lt_sq' (by linarith [norm_nonneg z]) hz1,
      sq_lt_sq' (by linarith [norm_nonneg z]) hz2⟩
  · rintro ⟨hw1, hw2⟩
    have hpos : 0 < ‖w - c‖ := lt_of_le_of_lt (sq_nonneg r) hw1
    let z : ℂ := (Real.sqrt ‖w - c‖ : ℂ) * Complex.exp ((Complex.arg (w - c) / 2 : ℝ) * Complex.I)
    have hz_norm : ‖z‖ = Real.sqrt ‖w - c‖ := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_sq : z ^ 2 = w - c := by
      dsimp only [z]
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _), ← Complex.exp_nat_mul]
      have harg : (2 : ℕ) * (((Complex.arg (w - c) / 2 : ℝ) : ℂ) * Complex.I) =
          (Complex.arg (w - c) : ℂ) * Complex.I := by push_cast; ring
      rw [harg]
      exact Complex.norm_mul_exp_arg_mul_I (w - c)
    refine ⟨z, ⟨?_, ?_⟩, ?_⟩
    · rw [hz_norm]
      exact (Real.lt_sqrt hr).mpr hw1
    · rw [hz_norm]
      have hR_pos : 0 < R := by
        rcases hR.eq_or_lt with rfl | hpos
        · exfalso; nlinarith [sq_nonneg r]
        · exact hpos
      exact (Real.sqrt_lt' hR_pos).mpr hw2
    · unfold quad; rw [hz_sq]; ring

/-- Antipodal circle curve `t ↦ √s · exp(i(2πt - π/2))`, which double-covers `circleCurve c s`
under `quad c`. -/
@[expose] public def antipodalCircleCurve (s : ℝ) (t : ℝ) : ℂ :=
  (Real.sqrt s : ℂ) * Complex.exp (((2 * π * t - π / 2 : ℝ) : ℂ) * Complex.I)

public lemma antipodalCircleCurve_half_add (s t : ℝ) :
    antipodalCircleCurve s (t / 2 + 1 / 2) = -antipodalCircleCurve s (t / 2) := by
  unfold antipodalCircleCurve
  have harg : (((2 * π * (t / 2 + 1 / 2) - π / 2 : ℝ) : ℂ) * Complex.I) =
      (((2 * π * (t / 2) - π / 2 : ℝ) : ℂ) * Complex.I) + ↑π * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

public lemma quad_antipodalCircleCurve_half (c : ℂ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    quad c (antipodalCircleCurve s (t / 2)) = circleCurve c s t := by
  unfold quad antipodalCircleCurve circleCurve
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hs, ← Complex.exp_nat_mul]
  have harg : (2 : ℕ) * (((2 * π * (t / 2) - π / 2 : ℝ) : ℂ) * Complex.I) =
      (((2 * π * t - π : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, add_comm]

public lemma hasDerivAt_antipodalCircleCurve (s t : ℝ) :
    HasDerivAt (antipodalCircleCurve s)
      ((Real.sqrt s : ℂ) * (Complex.exp (((2 * π * t - π / 2 : ℝ) : ℂ) * Complex.I) *
        (2 * ↑π * Complex.I))) t := by
  unfold antipodalCircleCurve
  have h1 : HasDerivAt (fun u : ℝ ↦ ((2 * π * u - π / 2 : ℝ) : ℂ)) (2 * ↑π) t := by
    have hreal : HasDerivAt (fun u : ℝ ↦ 2 * π * u - π / 2) (2 * π) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * π)).sub_const (π / 2)
    simpa using hreal.ofReal_comp
  have h2 : HasDerivAt (fun u : ℝ ↦ ((2 * π * u - π / 2 : ℝ) : ℂ) * Complex.I)
      (2 * ↑π * Complex.I) t := h1.mul_const Complex.I
  exact (Complex.hasDerivAt_exp _ |>.comp t h2).const_mul (Real.sqrt s : ℂ)

public lemma norm_antipodalCircleCurve (s : ℝ) (t : ℝ) :
    ‖antipodalCircleCurve s t‖ = Real.sqrt s := by
  unfold antipodalCircleCurve
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp_ofReal_mul_I, mul_one]

public lemma antipodalCircleCurve_mem_enclosingCurves {r s R : ℝ}
    (hr : 0 < r) (hrs : r ^ 2 < s) (hsR : s < R ^ 2) (hR : 0 < R) :
    antipodalCircleCurve s ∈ enclosingCurves (roundAnnulus 0 r R) (closedBall 0 r) := by
  have hsqrt_gt : r < Real.sqrt s := (Real.lt_sqrt hr.le).mpr hrs
  have hsqrt_lt : Real.sqrt s < R := (Real.sqrt_lt' hR).mpr hsR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, _, rfl⟩
    simp only [roundAnnulus, mem_ofPred_eq, dist_zero_right, norm_antipodalCircleCurve]
    exact ⟨hsqrt_gt, hsqrt_lt⟩
  · unfold antipodalCircleCurve
    have harg : (((2 * π * 1 - π / 2 : ℝ) : ℂ) * Complex.I) =
        (((2 * π * 0 - π / 2 : ℝ) : ℂ) * Complex.I) + 2 * ↑π * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · intro t _
    have hd := hasDerivAt_antipodalCircleCurve s t
    rwa [hd.deriv]
  · have hderiv_eq : deriv (antipodalCircleCurve s) =
        fun t : ℝ ↦ (Real.sqrt s : ℂ) *
          (Complex.exp (((2 * π * t - π / 2 : ℝ) : ℂ) * Complex.I) * (2 * ↑π * Complex.I)) :=
      funext fun t ↦ (hasDerivAt_antipodalCircleCurve s t).deriv
    rw [hderiv_eq]
    have hinner : Continuous fun t : ℝ ↦ (((2 * π * t - π / 2 : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub continuous_const)).mul
        continuous_const
    exact (continuous_const.mul ((Complex.continuous_exp.comp hinner).mul continuous_const)).continuousOn
  · have himg_eq : antipodalCircleCurve s '' Icc (0 : ℝ) 1 =
        circleCurve 0 (Real.sqrt s) '' Icc (0 : ℝ) 1 := by
      ext z
      simp only [mem_image, mem_Icc, antipodalCircleCurve, circleCurve, zero_add]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        by_cases hle : t ≤ 3 / 4
        · refine ⟨t + 1 / 4, ⟨by linarith, by linarith⟩, ?_⟩
          congr 2; push_cast; ring
        · refine ⟨t - 3 / 4, ⟨by linarith, by linarith⟩, ?_⟩
          have harg : (((2 * π * (t - 3 / 4) - π : ℝ) : ℂ) * Complex.I) + 2 * ↑π * Complex.I =
              (((2 * π * t - π / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [← harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        by_cases hle : 1 / 4 ≤ t
        · refine ⟨t - 1 / 4, ⟨by linarith, by linarith⟩, ?_⟩
          congr 2; push_cast; ring
        · refine ⟨t + 3 / 4, ⟨by linarith, by linarith⟩, ?_⟩
          have harg : (((2 * π * (t + 3 / 4) - π / 2 : ℝ) : ℂ) * Complex.I) =
              (((2 * π * t - π : ℝ) : ℂ) * Complex.I) + 2 * ↑π * Complex.I := by push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [himg_eq]
    exact (closedBall_subset_closedBall hsqrt_gt.le).trans
      ((closedBall_subset_convexHull_circleCurve 0 (hr.trans hsqrt_gt)).trans subset_closure)

/-- **Concrete non-vacuous witness for the repaired 2-sheeted covering pullback bound**:
instantiating `PrincipalNestModulus.curveModulus_quad_le_two_mul_of_double_lift` on
`roundAnnulus 0 r R` and `circularCurves c (r ^ 2) (R ^ 2)` recovers the exact sharp bound
`stdModulus (r ^ 2) (R ^ 2) ≤ 2 * curveModulus (roundAnnulus 0 r R) (enclosingCurves ...)`. -/
public theorem stdModulus_sq_le_two_mul_curveModulus_roundAnnulus (c : ℂ) {r R : ℝ}
    (hr : 0 < r) (hR : r < R) :
    ENNReal.ofReal (stdModulus (r ^ 2) (R ^ 2)) ≤
      2 * curveModulus (roundAnnulus 0 r R)
        (enclosingCurves (roundAnnulus 0 r R) (closedBall 0 r)) := by
  have hR_pos : 0 < R := hr.trans hR
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hR2 : r ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) hR.le
  rw [← curveModulus_roundAnnulus_eq_stdModulus c hr2 hR2, ← quad_image_roundAnnulus c hr.le hR_pos.le]
  refine curveModulus_quad_le_two_mul_of_double_lift
    (measurableSet_roundAnnulus 0 r R)
    (fun h0 ↦ by simp [roundAnnulus] at h0; linarith) ?_
  rintro _ ⟨s, ⟨hrs, hsR⟩, rfl⟩
  have hs : 0 < s := lt_of_le_of_lt (sq_nonneg r) hrs
  refine ⟨antipodalCircleCurve s, antipodalCircleCurve_mem_enclosingCurves hr hrs hsR hR_pos,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold antipodalCircleCurve
    have hinner : Continuous fun t : ℝ ↦ (((2 * π * t - π / 2 : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub continuous_const)).mul
        continuous_const
    exact (continuous_const.mul (Complex.continuous_exp.comp hinner)).measurable
  · have hderiv_eq : deriv (antipodalCircleCurve s) =
        fun t : ℝ ↦ (Real.sqrt s : ℂ) *
          (Complex.exp (((2 * π * t - π / 2 : ℝ) : ℂ) * Complex.I) * (2 * ↑π * Complex.I)) :=
      funext fun t ↦ (hasDerivAt_antipodalCircleCurve s t).deriv
    rw [hderiv_eq]
    have hinner : Continuous fun t : ℝ ↦ (((2 * π * t - π / 2 : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub continuous_const)).mul
        continuous_const
    exact (continuous_const.mul ((Complex.continuous_exp.comp hinner).mul continuous_const)).measurable
  · intro t _
    have hsqrt_gt : r < Real.sqrt s := (Real.lt_sqrt hr.le).mpr hrs
    have hsqrt_lt : Real.sqrt s < R := (Real.sqrt_lt' hR_pos).mpr hsR
    refine ⟨?_, antipodalCircleCurve_half_add s t, ?_⟩
    · simp only [roundAnnulus, mem_ofPred_eq, dist_zero_right, norm_antipodalCircleCurve]
      exact ⟨hsqrt_gt, hsqrt_lt⟩
    · simp only [roundAnnulus, mem_ofPred_eq, dist_zero_right, norm_antipodalCircleCurve]
      exact ⟨hsqrt_gt, hsqrt_lt⟩
  · intro t _
    exact quad_antipodalCircleCurve_half c hs.le t
  · intro t _
    have hdc : HasDerivAt (circleCurve c s)
        ((s : ℂ) * (Complex.exp (((2 * π * t - π : ℝ) : ℂ) * Complex.I) * (2 * ↑π * Complex.I))) t := by
      unfold circleCurve
      have h1 : HasDerivAt (fun u : ℝ ↦ ((2 * π * u - π : ℝ) : ℂ)) (2 * ↑π) t := by
        have hreal : HasDerivAt (fun u : ℝ ↦ 2 * π * u - π) (2 * π) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * π)).sub_const π
        simpa using hreal.ofReal_comp
      have h2 : HasDerivAt (fun u : ℝ ↦ ((2 * π * u - π : ℝ) : ℂ) * Complex.I)
          (2 * ↑π * Complex.I) t := h1.mul_const Complex.I
      exact ((Complex.hasDerivAt_exp _ |>.comp t h2).const_mul (s : ℂ)).const_add c
    have hd_circ : ‖deriv (circleCurve c s) t‖ = 2 * π * s := by
      rw [hdc.deriv, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hs.le,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
      ring
    have hd_anti : ∀ u : ℝ, ‖deriv (antipodalCircleCurve s) u‖ = 2 * π * Real.sqrt s := by
      intro u
      rw [(hasDerivAt_antipodalCircleCurve s u).deriv, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s),
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
      ring
    constructor
    · rw [hd_circ, norm_mul, Complex.norm_ofNat, norm_antipodalCircleCurve, hd_anti]
      have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
      calc 2 * π * s = 2 * π * (Real.sqrt s * Real.sqrt s) := by rw [hsq]
        _ = 2 * Real.sqrt s * (1 / 2 * (2 * π * Real.sqrt s)) := by ring
    · rw [hd_circ, norm_mul, Complex.norm_ofNat, norm_antipodalCircleCurve, hd_anti]
      have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
      calc 2 * π * s = 2 * π * (Real.sqrt s * Real.sqrt s) := by rw [hsq]
        _ = 2 * Real.sqrt s * (1 / 2 * (2 * π * Real.sqrt s)) := by ring

/-! ### 3. Equipotential symmetry, quadratic ball pullback, and diameter-based modulus bound -/

/-- Exact central symmetry of the Böttcher potential: `value c (-z) = value c z`. -/
public lemma value_neg (c z : ℂ) : value c (-z) = value c z := by
  have hq : quad c (-z) = quad c z := by unfold quad; ring
  have h1 : value c (quad c (-z)) = (value c (-z)) ^ 2 := by
    simpa [point] using value_iter c (-z) 1
  have h2 : value c (quad c z) = (value c z) ^ 2 := by
    simpa [point] using value_iter c z 1
  have hsq : (value c (-z)) ^ 2 = (value c z) ^ 2 := by rw [← h1, hq, h2]
  exact (sq_eq_sq₀ (value_pos c (-z)).le (value_pos c z).le).mp hsq

/-- Exact central symmetry of equipotential domains:
`-z ∈ equipotentialDomain c R ↔ z ∈ equipotentialDomain c R`. -/
public lemma neg_mem_equipotentialDomain_iff (c : ℂ) (R : ℝ) (z : ℂ) :
    -z ∈ equipotentialDomain c R ↔ z ∈ equipotentialDomain c R := by
  simp only [equipotentialDomain, mem_ofPred_eq, value_neg]

/-- Square-root pullback of inner closed-ball containment under `quad c`. -/
public lemma closedBall_pullback_quad {c : ℂ} {K : Set ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hK : quad c '' K ⊆ closedBall c r) :
    K ⊆ closedBall (0 : ℂ) (Real.sqrt r) := by
  intro z hz
  have hmem := hK ⟨z, hz, rfl⟩
  rw [mem_closedBall, Complex.dist_eq] at hmem
  have hsub : quad c z - c = z ^ 2 := by unfold quad; ring
  rw [hsub, norm_pow] at hmem
  rw [mem_closedBall, dist_zero_right]
  exact (Real.le_sqrt (norm_nonneg z) hr).mpr hmem

/-- Square-root pullback of outer open-ball containment under `quad c`. -/
public lemma ball_pullback_quad {c : ℂ} {V : Set ℂ} {R_out : ℝ}
    (hV : ball c R_out ⊆ V) :
    ball (0 : ℂ) (Real.sqrt R_out) ⊆ quad c ⁻¹' V := by
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  refine hV ?_
  rw [mem_ball, Complex.dist_eq]
  have hsub : quad c z - c = z ^ 2 := by unfold quad; ring
  rw [hsub, norm_pow]
  exact (Real.lt_sqrt (norm_nonneg z)).mp hz

/-- **Positive modulus lower bound from image round-annulus containment under `quad c`**:
if `0 < r < R_out`, `quad c '' K ⊆ closedBall c r`, and `ball c R_out ⊆ V` with
`quad c ⁻¹' V ⊆ U`, then `U \ K` has enclosing-curve modulus at least
`stdModulus r R_out / 2 > 0`. -/
public theorem pos_curveModulus_pullback_quad_of_ball_containment
    {c : ℂ} {U V K : Set ℂ} {r R_out : ℝ}
    (hr : 0 < r) (hR : r < R_out)
    (hK : quad c '' K ⊆ closedBall c r)
    (hV : ball c R_out ⊆ V)
    (hU : quad c ⁻¹' V ⊆ U) :
    0 < ENNReal.ofReal (stdModulus r R_out / 2) ∧
    ENNReal.ofReal (stdModulus r R_out / 2) ≤
      curveModulus (U \ K) (enclosingCurves (U \ K) K) := by
  have hR_pos : 0 < R_out := hr.trans hR
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hsR : Real.sqrt r < Real.sqrt R_out := Real.sqrt_lt_sqrt hr.le hR
  have hstd_eq : stdModulus (Real.sqrt r) (Real.sqrt R_out) = stdModulus r R_out / 2 := by
    unfold stdModulus
    rw [roundModulus_of_le hsr hsR.le, roundModulus_of_le hr hR.le,
      ← Real.sqrt_div hR_pos.le, Real.log_sqrt (div_nonneg hR_pos.le hr.le)]
    ring
  have hpos : 0 < stdModulus r R_out / 2 := by
    rw [← hstd_eq]; unfold stdModulus
    rw [roundModulus_of_le hsr hsR.le]
    exact div_pos (Real.log_pos ((one_lt_div hsr).mpr hsR)) (by positivity)
  refine ⟨ENNReal.ofReal_pos.mpr hpos, ?_⟩
  rw [← hstd_eq]
  exact stdModulus_le_curveModulus_enclosing hsr hsR
    (closedBall_pullback_quad hr.le hK)
    ((ball_pullback_quad hV).trans hU)

/-- **Diameter-based positive modulus lower bound on `yoccozPrincipalAnnulus`**:
eliminates the inner-ball containment hypothesis `hK` of
`pos_curveModulus_yoccozPrincipalAnnulus_of_ball_containment` whenever
`0 < r < R_out`, `diam (Y_{k+1}) ≤ r`, and `ball 0 R_out ⊆ Y_k`. -/
public theorem pos_curveModulus_yoccozPrincipalAnnulus_of_diam_le
    {c : ℂ} {angles : Finset ℂ} {R : ℝ} {d₀ k : ℕ} {r R_out : ℝ}
    (hr : 0 < r) (hR : r < R_out)
    (h0_succ : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 1))
    (hdiam : Metric.diam (yoccozPrincipalPiece c angles R d₀ (k + 1)) ≤ r)
    (hU : ball (0 : ℂ) R_out ⊆ yoccozPrincipalPiece c angles R d₀ k) :
    0 < ENNReal.ofReal (stdModulus r R_out) ∧
    ENNReal.ofReal (stdModulus r R_out) ≤
      curveModulus (yoccozPrincipalAnnulus c angles R d₀ k)
        (enclosingCurves (yoccozPrincipalAnnulus c angles R d₀ k)
          (yoccozPrincipalPiece c angles R d₀ (k + 1))) := by
  have hbdd : Bornology.IsBounded (yoccozPrincipalPiece c angles R d₀ (k + 1)) :=
    (isBounded_equipotentialDomain c R).subset
      (yoccozPiece_subset_equipotentialDomain c angles R _ 0)
  have hK : yoccozPrincipalPiece c angles R d₀ (k + 1) ⊆ closedBall (0 : ℂ) r := by
    intro z hz
    rw [mem_closedBall]
    exact (Metric.dist_le_diam_of_mem hbdd hz h0_succ).trans hdiam
  exact pos_curveModulus_yoccozPrincipalAnnulus_of_ball_containment hr hR hK hU

end
end MandelbrotArea.Periods.Parapuzzle
