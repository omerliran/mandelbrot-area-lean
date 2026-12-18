module

public import MandelbrotArea.PrincipalNest
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Branched-covering modulus bounds, exact round-annulus extremal length, and non-central modulus growth

Proves four unconditional analytic results for `goal:4f6cde68` (Avila–Moreira Theorem B.1):

1. **Unconditional degree-`d` branched-covering modulus inequality**
   (`curveModulus_le_mul_of_branched_branches`, `curveModulus_le_mul_of_holomorphic_branches`):
   if a measurable set `A` is covered by `d` measurable injective branches of a `C¹`
   `K`-quasiconformal (or holomorphic, `K = 1`) map `f`, then
   `curveModulus A Γ ≤ d * K * curveModulus (f '' A) ((f ∘ ·) '' Γ)`.
2. **Explicit unconditional quadratic covering modulus bound**
   (`curveModulus_quad_le_two_mul`, `curveModulus_quad_iter_le_pow_mul`):
   decomposing `ℂ` into two explicit measurable injective half-planes for `quad c z = z^2 + c`,
   `curveModulus A Γ ≤ 2 * curveModulus (quad c '' A) ((quad c ∘ ·) '' Γ)`
   and `curveModulus A Γ ≤ 2^n * curveModulus ((quad c)^[n] '' A) (((quad c)^[n] ∘ ·) '' Γ)`
   for every measurable `A` and every family `Γ` of differentiable curves.
3. **Exact round-annulus extremal length** (`curveModulus_roundAnnulus_eq_stdModulus`):
   for the family `circularCurves z r R` of concentric circles in `roundAnnulus z r R`
   (`0 < r ≤ R`),
   `curveModulus (roundAnnulus z r R) (circularCurves z r R) = ENNReal.ofReal (stdModulus r R)`.
4. **Unconditional linear modulus growth along non-central cascades**
   (`grotzsch_principalNest_linear_of_noncentral`,
    `tendsto_curveModulus_principalNest_top_of_noncentral`,
    `volume_iInter_yoccozPrincipalPiece_eq_zero_of_noncentral`):
   connects `PrincipalNest.grotzsch_principalNest_sum` to infinitely many non-central returns
   and discharges the `Tendsto m atTop atTop` hypothesis of
   `PrincipalNest.volume_iInter_yoccozPrincipalPiece_eq_zero`.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Renorm Renorm.Julia

/-! ### Complex-linear derivative norm and real Jacobian determinant -/

/-- Multiplication by `a : ℂ` as a real-linear continuous map `ℂ →L[ℝ] ℂ`. -/
@[expose] public def complexMulCLM (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ

public lemma complexMulCLM_apply (a v : ℂ) : complexMulCLM a v = v * a := rfl

public lemma norm_complexMulCLM (a : ℂ) : ‖complexMulCLM a‖ = ‖a‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun v ↦ ?_
    rw [complexMulCLM_apply, norm_mul, mul_comm]
  · have h := ContinuousLinearMap.le_opNorm (complexMulCLM a) (1 : ℂ)
    simpa [complexMulCLM_apply] using h

public lemma det_complexMulCLM (a : ℂ) : (complexMulCLM a).det = ‖a‖ ^ 2 := by
  change LinearMap.det (complexMulCLM a).toLinearMap = ‖a‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (complexMulCLM a).toLinearMap 0 0 = a.re := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI, complexMulCLM_apply]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (complexMulCLM a).toLinearMap 1 1 = a.re := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI, complexMulCLM_apply]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (complexMulCLM a).toLinearMap 0 1 = -a.im := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI, complexMulCLM_apply]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (complexMulCLM a).toLinearMap 1 0 = a.im := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI, complexMulCLM_apply]
  rw [h00, h11, h01, h10, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

public lemma complexMulCLM_conformal (a : ℂ) :
    ‖complexMulCLM a‖ ^ 2 ≤ 1 * |(complexMulCLM a).det| := by
  rw [norm_complexMulCLM, det_complexMulCLM, abs_of_nonneg (sq_nonneg _), one_mul]

public lemma hasFDerivAt_of_hasDerivAt {f : ℂ → ℂ} {a z : ℂ} (hf : HasDerivAt f a z) :
    HasFDerivAt f (complexMulCLM a) z :=
  (hf.hasFDerivAt).restrictScalars ℝ

/-! ### Unconditional degree-`d` branched-covering modulus inequality -/

/-- **Unconditional degree-`d` branched-covering `K`-QC modulus bound**:
if a measurable set `A` is covered by `d` measurable subsets `A_i` on each of which
`f` is injective and `C¹` with `‖f'(z)‖² ≤ K · |det f'(z)|`, and every `γ ∈ Γ`
satisfies the chain rule `‖(f ∘ γ)'(t)‖ ≤ ‖f'(γ t)‖ · ‖γ'(t)‖` on `[0, 1]`, then
`curveModulus A Γ ≤ d · K · curveModulus (f '' A) ((f ∘ ·) '' Γ)`. -/
public theorem curveModulus_le_mul_of_branched_branches {d : ℕ}
    {A : Set ℂ} {Aᵢ : Fin d → Set ℂ} {Γ : Set (ℝ → ℂ)}
    {f : ℂ → ℂ} {f' : ℂ → (ℂ →L[ℝ] ℂ)} {K : ℝ}
    (hK : 0 < K) (hd : 0 < d)
    (hcover : A ⊆ ⋃ i : Fin d, Aᵢ i)
    (hAi_sub : ∀ i, Aᵢ i ⊆ A)
    (hAi_meas : ∀ i, MeasurableSet (Aᵢ i))
    (hf_meas : Measurable f) (hf'_meas : Measurable fun z ↦ ‖f' z‖)
    (hf_deriv : ∀ i, ∀ z ∈ Aᵢ i, HasFDerivWithinAt f (f' z) (Aᵢ i) z)
    (hf_inj : ∀ i, InjOn f (Aᵢ i))
    (hqc : ∀ z ∈ A, ‖f' z‖ ^ 2 ≤ K * |(f' z).det|)
    (hchain : ∀ γ ∈ Γ, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (f ∘ γ) t‖ ≤ ‖f' (γ t)‖ * ‖deriv γ t‖) :
    curveModulus A Γ ≤
      (d : ℝ≥0∞) * ENNReal.ofReal K * curveModulus (f '' A) ((fun γ ↦ f ∘ γ) '' Γ) := by
  have hKne : ENNReal.ofReal K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdne : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  have hCne : (d : ℝ≥0∞) * ENNReal.ofReal K ≠ ⊤ := ENNReal.mul_ne_top hdne hKne
  have hCpos : (d : ℝ≥0∞) * ENNReal.ofReal K ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (ENNReal.ofReal_pos.mpr hK).ne'
  unfold curveModulus
  rw [ENNReal.mul_iInf (fun h ↦ absurd h hCne)]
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
    calc ∫⁻ z in A, (ρ z) ^ 2
        ≤ ∫⁻ z in ⋃ i : Fin d, Aᵢ i, (ρ z) ^ 2 := lintegral_mono_set hcover
      _ ≤ ∑' i : Fin d, ∫⁻ z in Aᵢ i, (ρ z) ^ 2 := lintegral_iUnion_le _ _
      _ = ∑ i : Fin d, ∫⁻ z in Aᵢ i, (ρ z) ^ 2 := tsum_fintype _
      _ ≤ ∑ _i : Fin d, (ENNReal.ofReal K * ∫⁻ w in f '' A, (σ w) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hbranch : ∫⁻ z in Aᵢ i, (ρ z) ^ 2 ≤
              ENNReal.ofReal K * ∫⁻ w in f '' Aᵢ i, (σ w) ^ 2 := by
            rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hAi_meas i)
              (hf_deriv i) (hf_inj i), ← lintegral_const_mul' _ _ hKne]
            refine setLIntegral_mono' (hAi_meas i) fun z hz ↦ ?_
            dsimp only [ρ]
            rw [mul_pow, ← ENNReal.ofReal_pow (norm_nonneg _)]
            calc σ (f z) ^ 2 * ENNReal.ofReal (‖f' z‖ ^ 2)
                ≤ σ (f z) ^ 2 * ENNReal.ofReal (K * |(f' z).det|) := by
                  gcongr
                  exact hqc z (hAi_sub i hz)
              _ = ENNReal.ofReal K * (ENNReal.ofReal |(f' z).det| * σ (f z) ^ 2) := by
                  rw [ENNReal.ofReal_mul hK.le]
                  ring
          exact hbranch.trans (by gcongr; exact hAi_sub i)
      _ = (d : ℝ≥0∞) * ENNReal.ofReal K * ∫⁻ w in f '' A, (σ w) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  · rw [iInf_neg hσ, ENNReal.mul_top hCpos]
    exact le_top

/-- **Unconditional holomorphic degree-`d` covering modulus bound**:
for a holomorphic map `f : ℂ → ℂ` with derivative `f'`, covered on `A` by `d`
measurable injective branches, and any family `Γ` of differentiable curves on `[0, 1]`,
`curveModulus A Γ ≤ d · curveModulus (f '' A) ((f ∘ ·) '' Γ)`. -/
public theorem curveModulus_le_mul_of_holomorphic_branches {d : ℕ}
    {A : Set ℂ} {Aᵢ : Fin d → Set ℂ} {Γ : Set (ℝ → ℂ)}
    {f f' : ℂ → ℂ}
    (hd : 0 < d)
    (hcover : A ⊆ ⋃ i : Fin d, Aᵢ i)
    (hAi_sub : ∀ i, Aᵢ i ⊆ A)
    (hAi_meas : ∀ i, MeasurableSet (Aᵢ i))
    (hf_meas : Measurable f) (hf'_meas : Measurable fun z ↦ ‖f' z‖)
    (hf_deriv : ∀ z, HasDerivAt f (f' z) z)
    (hf_inj : ∀ i, InjOn f (Aᵢ i))
    (hγ_diff : ∀ γ ∈ Γ, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t) :
    curveModulus A Γ ≤
      (d : ℝ≥0∞) * curveModulus (f '' A) ((fun γ ↦ f ∘ γ) '' Γ) := by
  have h := curveModulus_le_mul_of_branched_branches (K := 1) (f' := fun z ↦ complexMulCLM (f' z))
    zero_lt_one hd hcover hAi_sub hAi_meas hf_meas
    (by simpa only [norm_complexMulCLM] using hf'_meas)
    (fun i z _ ↦ (hasFDerivAt_of_hasDerivAt (hf_deriv z)).hasFDerivWithinAt)
    hf_inj
    (fun z _ ↦ complexMulCLM_conformal (f' z))
    (fun γ hγ t ht ↦ by
      have hfd : HasFDerivAt f (complexMulCLM (f' (γ t))) (γ t) :=
        hasFDerivAt_of_hasDerivAt (hf_deriv (γ t))
      have hgd : HasDerivAt γ (deriv γ t) t := (hγ_diff γ hγ t ht).hasDerivAt
      have hcomp : HasDerivAt (f ∘ γ) (complexMulCLM (f' (γ t)) (deriv γ t)) t :=
        hfd.comp_hasDerivAt t hgd
      rw [hcomp.deriv, complexMulCLM_apply, norm_mul, norm_complexMulCLM, mul_comm])
  simpa only [ENNReal.ofReal_one, mul_one] using h

/-! ### Explicit unconditional quadratic covering modulus bound -/

/-- Upper-right half-plane branch of `ℂ` on which `z ↦ z^2 + c` is injective. -/
@[expose] public def quadBranchPos : Set ℂ :=
  {z : ℂ | 0 < z.re ∨ (z.re = 0 ∧ 0 ≤ z.im)}

/-- Complementary half-plane branch of `ℂ` on which `z ↦ z^2 + c` is injective. -/
@[expose] public def quadBranchNeg : Set ℂ :=
  quadBranchPosᶜ

public lemma measurableSet_quadBranchPos : MeasurableSet quadBranchPos := by
  unfold quadBranchPos
  have h1 : MeasurableSet {z : ℂ | 0 < z.re} :=
    measurableSet_lt measurable_const Complex.continuous_re.measurable
  have h2 : MeasurableSet {z : ℂ | z.re = 0} :=
    measurableSet_eq_fun Complex.continuous_re.measurable measurable_const
  have h3 : MeasurableSet {z : ℂ | 0 ≤ z.im} :=
    measurableSet_le measurable_const Complex.continuous_im.measurable
  exact h1.union (h2.inter h3)

public lemma measurableSet_quadBranchNeg : MeasurableSet quadBranchNeg :=
  measurableSet_quadBranchPos.compl

public lemma quad_injOn_branchPos (c : ℂ) : InjOn (quad c) quadBranchPos := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hsq : z₁ ^ 2 = z₂ ^ 2 := by
    unfold quad at heq
    exact add_right_cancel heq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
  · rfl
  · rcases hz₁ with h1 | ⟨h1r, h1i⟩
    · exfalso
      have hre : z₁.re = -z₂.re := by rw [hneg]; simp
      rcases hz₂ with h2 | ⟨h2r, _⟩ <;> linarith
    · rcases hz₂ with h2 | ⟨h2r, h2i⟩
      · exfalso
        have hre : z₁.re = -z₂.re := by rw [hneg]; simp
        linarith
      · have him : z₁.im = -z₂.im := by rw [hneg]; simp
        have h0 : z₂.im = 0 := by linarith
        have hz2 : z₂ = 0 := Complex.ext h2r h0
        rw [hz2, neg_zero] at hneg
        exact hneg.trans hz2.symm

public lemma quad_injOn_branchNeg (c : ℂ) : InjOn (quad c) quadBranchNeg := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hsq : z₁ ^ 2 = z₂ ^ 2 := add_right_cancel heq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
  · rfl
  · exfalso
    have h1 : z₁.re ≤ 0 ∧ (z₁.re = 0 → z₁.im < 0) := by
      simp only [quadBranchNeg, quadBranchPos, mem_compl_iff, mem_ofPred_eq, not_or, not_and,
        not_lt, not_le] at hz₁
      exact hz₁
    have h2 : z₂.re ≤ 0 ∧ (z₂.re = 0 → z₂.im < 0) := by
      simp only [quadBranchNeg, quadBranchPos, mem_compl_iff, mem_ofPred_eq, not_or, not_and,
        not_lt, not_le] at hz₂
      exact hz₂
    have hre : z₁.re = -z₂.re := by rw [hneg]; simp
    have him : z₁.im = -z₂.im := by rw [hneg]; simp
    have hr0 : z₂.re = 0 := by linarith [h1.1, h2.1]
    have hr1 : z₁.re = 0 := by linarith
    linarith [h1.2 hr1, h2.2 hr0]

/-- **Unconditional quadratic degree-2 covering modulus bound**:
for any parameter `c : ℂ`, any measurable set `A : Set ℂ`, and any family `Γ` of
differentiable curves on `[0, 1]`,
`curveModulus A Γ ≤ 2 * curveModulus (quad c '' A) ((quad c ∘ ·) '' Γ)`. -/
public theorem curveModulus_quad_le_two_mul (c : ℂ) {A : Set ℂ} {Γ : Set (ℝ → ℂ)}
    (hA : MeasurableSet A)
    (hγ_diff : ∀ γ ∈ Γ, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t) :
    curveModulus A Γ ≤
      2 * curveModulus (quad c '' A) ((fun γ ↦ quad c ∘ γ) '' Γ) := by
  let Aᵢ : Fin 2 → Set ℂ := ![A ∩ quadBranchPos, A ∩ quadBranchNeg]
  have hcover : A ⊆ ⋃ i : Fin 2, Aᵢ i := by
    intro z hz
    by_cases hp : z ∈ quadBranchPos
    · exact mem_iUnion.mpr ⟨0, hz, hp⟩
    · exact mem_iUnion.mpr ⟨1, hz, hp⟩
  have hsub : ∀ i : Fin 2, Aᵢ i ⊆ A := fun i ↦ by fin_cases i <;> exact inter_subset_left
  have hmeas : ∀ i : Fin 2, MeasurableSet (Aᵢ i) := fun i ↦ by
    fin_cases i
    · exact hA.inter measurableSet_quadBranchPos
    · exact hA.inter measurableSet_quadBranchNeg
  have hinj : ∀ i : Fin 2, InjOn (quad c) (Aᵢ i) := fun i ↦ by
    fin_cases i
    · exact (quad_injOn_branchPos c).mono inter_subset_right
    · exact (quad_injOn_branchNeg c).mono inter_subset_right
  have hderiv : ∀ z : ℂ, HasDerivAt (quad c) (2 * z) z := fun z ↦ by
    change HasDerivAt (fun x : ℂ ↦ x ^ 2 + c) (2 * z) z
    simpa using (hasDerivAt_pow 2 z).add_const c
  have h := curveModulus_le_mul_of_holomorphic_branches (d := 2) (f := quad c) (f' := fun z ↦ 2 * z)
    (by decide) hcover hsub hmeas
    (continuous_quad c).measurable
    (by fun_prop)
    hderiv hinj hγ_diff
  exact_mod_cast h

/-- **Unconditional `n`-fold quadratic iterate covering modulus bound**:
`curveModulus A Γ ≤ 2^n * curveModulus ((quad c)^[n] '' A) (((quad c)^[n] ∘ ·) '' Γ)`. -/
public theorem curveModulus_quad_iter_le_pow_mul (c : ℂ) :
    ∀ (n : ℕ) {A : Set ℂ} {Γ : Set (ℝ → ℂ)},
      (∀ k < n, MeasurableSet ((quad c)^[k] '' A)) →
      (∀ γ ∈ Γ, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t) →
      curveModulus A Γ ≤
        (2 : ℝ≥0∞) ^ n *
          curveModulus ((quad c)^[n] '' A) ((fun γ ↦ (quad c)^[n] ∘ γ) '' Γ)
  | 0, A, Γ, _, _ => by simp
  | n + 1, A, Γ, hmeas, hγ_diff => by
    have hA0 : MeasurableSet A := by simpa using hmeas 0 (Nat.zero_lt_succ n)
    have h1 := curveModulus_quad_le_two_mul c hA0 hγ_diff
    have hγ1 : ∀ γ ∈ (fun γ ↦ quad c ∘ γ) '' Γ, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t := by
      rintro _ ⟨γ, hγ, rfl⟩ t ht
      have hfd : HasDerivAt (quad c) (2 * γ t) (γ t) := by
        change HasDerivAt (fun x : ℂ ↦ x ^ 2 + c) (2 * γ t) (γ t)
        simpa using (hasDerivAt_pow 2 (γ t)).add_const c
      exact (hasFDerivAt_of_hasDerivAt hfd).differentiableAt.comp t (hγ_diff γ hγ t ht)
    have hmeas1 : ∀ k < n, MeasurableSet ((quad c)^[k] '' (quad c '' A)) := by
      intro k hk
      rw [← Set.image_comp, ← Function.iterate_succ]
      exact hmeas (k + 1) (Nat.succ_lt_succ hk)
    have ih := curveModulus_quad_iter_le_pow_mul c n hmeas1 hγ1
    calc curveModulus A Γ
        ≤ 2 * curveModulus (quad c '' A) ((fun γ ↦ quad c ∘ γ) '' Γ) := h1
      _ ≤ 2 * ((2 : ℝ≥0∞) ^ n *
            curveModulus ((quad c)^[n] '' (quad c '' A))
              ((fun γ ↦ (quad c)^[n] ∘ γ) '' ((fun γ ↦ quad c ∘ γ) '' Γ))) := by
          gcongr
      _ = (2 : ℝ≥0∞) ^ (n + 1) *
            curveModulus ((quad c)^[n + 1] '' A) ((fun γ ↦ (quad c)^[n + 1] ∘ γ) '' Γ) := by
          rw [← mul_assoc, pow_succ', ← Set.image_comp, ← Function.iterate_succ, ← Set.image_comp]
          have hfam : (fun (γ : ℝ → ℂ) ↦ (quad c)^[n] ∘ γ) ∘ (fun (γ : ℝ → ℂ) ↦ quad c ∘ γ) =
              fun (γ : ℝ → ℂ) ↦ (quad c)^[n + 1] ∘ γ := by
            funext γ; ext t; simp [Function.iterate_succ]
          rw [hfam]

/-! ### Exact round-annulus extremal length (`curveModulus = stdModulus`) -/

/-- Concentric circular curve of radius `s` centered at `z`, parameterized on `[0, 1]`
so that `t ↦ 2πt - π` maps `(0, 1)` affinely onto `(-π, π)`. -/
@[expose] public def circleCurve (z : ℂ) (s : ℝ) (t : ℝ) : ℂ :=
  z + (s : ℂ) * Complex.exp (((2 * Real.pi * t - Real.pi : ℝ) : ℂ) * Complex.I)

/-- Family of concentric circular separating curves in `roundAnnulus z r R`. -/
@[expose] public def circularCurves (z : ℂ) (r R : ℝ) : Set (ℝ → ℂ) :=
  {γ : ℝ → ℂ | ∃ s ∈ Ioo r R, γ = circleCurve z s}

public lemma continuous_circleCurve (z : ℂ) (s : ℝ) : Continuous (circleCurve z s) := by
  unfold circleCurve
  fun_prop

private lemma circleCurve_eq_polarCoord (z : ℂ) (s t : ℝ) :
    circleCurve z s t = z + Complex.polarCoord.symm (s, 2 * Real.pi * t - Real.pi) := by
  rw [circleCurve, Complex.polarCoord_symm_apply, Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]

private lemma norm_polarCoord_symm {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) :
    ‖Complex.polarCoord.symm (s, θ)‖ = s := by
  rw [Complex.polarCoord_symm_apply]
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs,
    Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

public lemma norm_deriv_circleCurve (z : ℂ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    ‖deriv (circleCurve z s) t‖ = 2 * Real.pi * s := by
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u - Real.pi) (2 * Real.pi) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).sub_const Real.pi
  have harg : HasDerivAt (fun u : ℝ ↦ ((2 * Real.pi * u - Real.pi : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) t :=
    hlin.ofReal_comp.mul_const Complex.I
  have hexp : HasDerivAt
      (fun u : ℝ ↦ Complex.exp (((2 * Real.pi * u - Real.pi : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((2 * Real.pi * t - Real.pi : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) t :=
    harg.cexp
  have hfull : HasDerivAt (circleCurve z s)
      ((s : ℂ) * (Complex.exp (((2 * Real.pi * t - Real.pi : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I))) t :=
    (hexp.const_mul (s : ℂ)).const_add z
  rw [hfull.deriv, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hs,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_I]
  ring

public lemma norm_circleCurve_sub (z : ℂ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    ‖circleCurve z s t - z‖ = s := by
  unfold circleCurve
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Exact polar-coordinate area of `metricArea (roundAnnulus z r R) ρ`. -/
private lemma metricArea_roundAnnulus_polar (z : ℂ) {r R : ℝ} (hr : 0 ≤ r)
    {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    metricArea (roundAnnulus z r R) ρ =
      ∫⁻ s in Ioo r R, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal s * (ρ (z + Complex.polarCoord.symm (s, θ))) ^ 2 := by
  unfold metricArea
  have htrans : ∫⁻ w in roundAnnulus z r R, (ρ w) ^ 2 =
      ∫⁻ w in roundAnnulus 0 r R, (ρ (z + w)) ^ 2 := by
    have hpre : (fun w ↦ z + w) ⁻¹' roundAnnulus z r R = roundAnnulus 0 r R := by
      ext w
      simp [roundAnnulus, Complex.dist_eq]
    rw [← hpre]
    nth_rw 1 [← map_add_left_eq_self volume z]
    rw [setLIntegral_map (measurableSet_roundAnnulus z r R) (hρ.pow_const 2) (measurable_const_add z)]
  rw [htrans]
  rw [← lintegral_indicator (measurableSet_roundAnnulus 0 r R)]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hpolar_meas : Measurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I)) := by
      fun_prop
    simpa only [Complex.polarCoord_symm_apply] using hcont.measurable
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 •
        (roundAnnulus 0 r R).indicator (fun w ↦ (ρ (z + w)) ^ 2) (Complex.polarCoord.symm p)) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 :=
      ENNReal.measurable_ofReal.comp measurable_fst
    have h2 : Measurable fun p : ℝ × ℝ ↦
        (roundAnnulus 0 r R).indicator (fun w ↦ (ρ (z + w)) ^ 2) (Complex.polarCoord.symm p) :=
      (((hρ.comp (measurable_const_add z)).pow_const 2).indicator (measurableSet_roundAnnulus 0 r R)).comp
        hpolar_meas
    exact h1.mul h2
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas_prod.aemeasurable]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  congr 1
  funext s
  by_cases hs : s ∈ Ioo r R
  · have hs0 : s ∈ Ioi (0 : ℝ) := lt_of_le_of_lt hr hs.1
    rw [indicator_of_mem hs0, indicator_of_mem hs]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    have hmem : Complex.polarCoord.symm (s, θ) ∈ roundAnnulus 0 r R := by
      simp only [roundAnnulus, mem_ofPred_eq, dist_zero_right, norm_polarCoord_symm hs0.le]
      exact hs
    rw [indicator_of_mem hmem, smul_eq_mul]
  · rw [indicator_of_notMem hs]
    by_cases hs0 : s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hs0]
      have hzero : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal s •
            (roundAnnulus 0 r R).indicator (fun w ↦ (ρ (z + w)) ^ 2) (Complex.polarCoord.symm (s, θ)) = 0 := by
        rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ 0) fun θ _ ↦ ?_, lintegral_zero]
        have hnot : Complex.polarCoord.symm (s, θ) ∉ roundAnnulus 0 r R := by
          simp only [roundAnnulus, mem_ofPred_eq, dist_zero_right, norm_polarCoord_symm hs0.le]
          exact hs
        rw [indicator_of_notMem hnot, smul_zero]
      exact hzero
    · rw [indicator_of_notMem hs0]

private lemma lintegral_inv_two_pi_mul {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    ∫⁻ s in Ioo r R, ENNReal.ofReal (1 / (2 * Real.pi * s)) =
      ENNReal.ofReal (stdModulus r R) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR]
    have hval : ∫ s in r..R, 1 / (2 * Real.pi * s) = stdModulus r R := by
      have h1 : (fun s : ℝ ↦ 1 / (2 * Real.pi * s)) = fun s ↦ (2 * Real.pi)⁻¹ * s⁻¹ := by
        ext s; field_simp
      rw [h1, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hr (lt_of_lt_of_le hr hR)]
      simp [stdModulus, roundModulus, hr, hR]
      ring
    rw [hval]
  · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hr hs.1
    have hne : 2 * Real.pi * s ≠ 0 := by positivity
    exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id) hne).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs0 : 0 < s := lt_trans hr hs.1
    positivity

/-- **Exact upper bound on round-annulus `curveModulus`**:
the canonical metric `ρ(w) = 1 / (2π ‖w - z‖)` is admissible for `circularCurves z r R`
and has area `stdModulus r R = log(R / r) / (2π)`. -/
public theorem curveModulus_roundAnnulus_le_stdModulus (z : ℂ) {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R) :
    curveModulus (roundAnnulus z r R) (circularCurves z r R) ≤
      ENNReal.ofReal (stdModulus r R) := by
  let ρ : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (1 / (2 * Real.pi * ‖w - z‖))
  have hρ_meas : Measurable ρ :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.div (measurable_const.mul
        (continuous_norm.measurable.comp (measurable_id.sub_const z))))
  have hρ_adm : AdmissibleMetric (circularCurves z r R) ρ := by
    refine ⟨hρ_meas, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 < s := lt_trans hr hs.1
    unfold lineLen
    have hcongr : ∀ t ∈ Icc (0 : ℝ) 1,
        ρ (circleCurve z s t) * ENNReal.ofReal ‖deriv (circleCurve z s) t‖ = 1 := by
      intro t _
      dsimp only [ρ]
      rw [norm_circleCurve_sub z hs0.le t, norm_deriv_circleCurve z hs0.le t,
        ← ENNReal.ofReal_mul (by positivity)]
      have hne : 2 * Real.pi * s ≠ 0 := by positivity
      rw [one_div_mul_cancel hne, ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun measurableSet_Icc hcongr]
    simp [Real.volume_Icc]
  refine (curveModulus_le hρ_adm).trans ?_
  rw [metricArea_roundAnnulus_polar z hr.le hρ_meas]
  have hinner : ∀ s ∈ Ioo r R,
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal s * (ρ (z + Complex.polarCoord.symm (s, θ))) ^ 2 =
      ENNReal.ofReal (1 / (2 * Real.pi * s)) := by
    intro s hs
    have hs0 : 0 < s := lt_trans hr hs.1
    have hconst : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal s * (ρ (z + Complex.polarCoord.symm (s, θ))) ^ 2 =
        ENNReal.ofReal (1 / ((2 * Real.pi) ^ 2 * s)) := by
      intro θ _
      dsimp only [ρ]
      have hnorm : ‖z + Complex.polarCoord.symm (s, θ) - z‖ = s := by
        rw [add_sub_cancel_left, norm_polarCoord_symm hs0.le]
      rw [hnorm, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hs0.le]
      congr 1
      have hsne : s ≠ 0 := hs0.ne'
      field_simp
    rw [setLIntegral_congr_fun measurableSet_Ioo hconst, setLIntegral_const]
    rw [Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsne : s ≠ 0 := hs0.ne'
    field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  exact (lintegral_inv_two_pi_mul hr hR).le

/-- Elementary AM-GM in `ℝ≥0∞`: `2 * c * u ≤ u^2 + c^2`. -/
private lemma two_mul_le_sq_add_sq_ennreal (c u : ℝ≥0∞) :
    2 * c * u ≤ u ^ 2 + c ^ 2 := by
  by_cases hu : u = ⊤
  · subst hu
    simp
  by_cases hc : c = ⊤
  · subst hc
    simp
  lift u to NNReal using hu
  lift c to NNReal using hc
  have hnn : (2 : NNReal) * c * u ≤ u ^ 2 + c ^ 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [sq_nonneg ((u : ℝ) - (c : ℝ))]
  exact_mod_cast hnn

/-- Elementary Cauchy–Schwarz on `[0, 1]` in `ℝ≥0∞` (without finiteness assumptions on `u`):
if `c ≠ ⊤` and `c ≤ ∫⁻ t in Icc 0 1, u t`, then `c^2 ≤ ∫⁻ t in Icc 0 1, (u t)^2`. -/
private lemma sq_le_lintegral_sq_Icc {u : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hu : Measurable u) (hle : c ≤ ∫⁻ t in Icc (0 : ℝ) 1, u t) :
    c ^ 2 ≤ ∫⁻ t in Icc (0 : ℝ) 1, (u t) ^ 2 := by
  have h1 : 2 * c * c ≤ 2 * c * ∫⁻ t in Icc (0 : ℝ) 1, u t := by gcongr
  have h2 : 2 * c * ∫⁻ t in Icc (0 : ℝ) 1, u t ≤
      (∫⁻ t in Icc (0 : ℝ) 1, (u t) ^ 2) + c ^ 2 := by
    rw [← lintegral_const_mul _ hu]
    calc ∫⁻ t in Icc (0 : ℝ) 1, 2 * c * u t
        ≤ ∫⁻ t in Icc (0 : ℝ) 1, ((u t) ^ 2 + c ^ 2) :=
          setLIntegral_mono' measurableSet_Icc fun t _ ↦ two_mul_le_sq_add_sq_ennreal c (u t)
      _ = (∫⁻ t in Icc (0 : ℝ) 1, (u t) ^ 2) + ∫⁻ _t in Icc (0 : ℝ) 1, c ^ 2 :=
          lintegral_add_right _ measurable_const
      _ = (∫⁻ t in Icc (0 : ℝ) 1, (u t) ^ 2) + c ^ 2 := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  have h3 : c ^ 2 + c ^ 2 ≤ (∫⁻ t in Icc (0 : ℝ) 1, (u t) ^ 2) + c ^ 2 := by
    have hsq : c ^ 2 + c ^ 2 = 2 * c * c := by ring
    rw [hsq]
    exact h1.trans h2
  exact (ENNReal.add_le_add_iff_right (ENNReal.pow_ne_top hc)).mp h3

/-- Affine change of variables `θ = 2πt - π` from `(0, 1)` to `(-π, π)`. -/
private lemma lintegral_Ioo_neg_pi_pi_eq_two_pi_mul_Icc (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, g θ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Icc (0 : ℝ) 1, g (2 * Real.pi * t - Real.pi) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hshift : ∫⁻ θ in Ioo (-Real.pi) Real.pi, g θ =
      ∫⁻ y in Ioo (0 : ℝ) (2 * Real.pi), g (y - Real.pi) := by
    have hpre : (fun y : ℝ ↦ y - Real.pi) ⁻¹' Ioo (-Real.pi) Real.pi = Ioo 0 (2 * Real.pi) := by
      ext y; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← hpre]
    nth_rw 1 [← map_sub_right_eq_self volume Real.pi]
    rw [setLIntegral_map measurableSet_Ioo hg (measurable_sub_const Real.pi)]
  rw [hshift]
  have hscale : ∫⁻ y in Ioo (0 : ℝ) (2 * Real.pi), g (y - Real.pi) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Ioo (0 : ℝ) 1, g (2 * Real.pi * t - Real.pi) := by
    have hpre : (fun t : ℝ ↦ 2 * Real.pi * t) ⁻¹' Ioo 0 (2 * Real.pi) = Ioo 0 1 := by
      ext t; simp only [mem_preimage, mem_Ioo]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · intro ⟨h1, h2⟩
        exact ⟨by nlinarith, by nlinarith⟩
    have hgs : Measurable (fun a : ℝ ↦ g (a - Real.pi)) := hg.comp (measurable_sub_const Real.pi)
    nth_rw 1 [← Real.smul_map_volume_mul_left h2pi.ne']
    rw [Measure.restrict_smul, lintegral_smul_measure, abs_of_pos h2pi, smul_eq_mul,
      setLIntegral_map measurableSet_Ioo hgs (measurable_const_mul (2 * Real.pi)), hpre]
  exact hscale

/-- **Exact lower bound on round-annulus `curveModulus`**:
for every admissible metric `ρ` on `circularCurves z r R` (`0 < r ≤ R`),
`ENNReal.ofReal (stdModulus r R) ≤ curveModulus (roundAnnulus z r R) (circularCurves z r R)`. -/
public theorem stdModulus_le_curveModulus_roundAnnulus (z : ℂ) {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R) :
    ENNReal.ofReal (stdModulus r R) ≤
      curveModulus (roundAnnulus z r R) (circularCurves z r R) := by
  refine le_iInf₂ fun ρ hρ ↦ ?_
  rw [metricArea_roundAnnulus_polar z hr.le hρ.1, ← lintegral_inv_two_pi_mul hr hR]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
  have hs0 : 0 < s := lt_trans hr hs.1
  have h2pis : (0 : ℝ) < 2 * Real.pi * s := by positivity
  have hlen : 1 ≤ lineLen ρ (circleCurve z s) := hρ.2 _ ⟨s, hs, rfl⟩
  unfold lineLen at hlen
  have hlen' : 1 ≤ ENNReal.ofReal (2 * Real.pi * s) *
      ∫⁻ t in Icc (0 : ℝ) 1, ρ (circleCurve z s t) := by
    have hcongr : ∀ t ∈ Icc (0 : ℝ) 1,
        ρ (circleCurve z s t) * ENNReal.ofReal ‖deriv (circleCurve z s) t‖ =
        ENNReal.ofReal (2 * Real.pi * s) * ρ (circleCurve z s t) := by
      intro t _
      rw [norm_deriv_circleCurve z hs0.le t, mul_comm]
    have hρc : Measurable (fun t : ℝ ↦ ρ (circleCurve z s t)) :=
      hρ.1.comp (continuous_circleCurve z s).measurable
    rw [setLIntegral_congr_fun measurableSet_Icc hcongr,
      lintegral_const_mul _ hρc] at hlen
    exact hlen
  have hc_le : ENNReal.ofReal (1 / (2 * Real.pi * s)) ≤
      ∫⁻ t in Icc (0 : ℝ) 1, ρ (circleCurve z s t) := by
    have hmul : ENNReal.ofReal (1 / (2 * Real.pi * s)) * 1 ≤
        ENNReal.ofReal (1 / (2 * Real.pi * s)) *
          (ENNReal.ofReal (2 * Real.pi * s) * ∫⁻ t in Icc (0 : ℝ) 1, ρ (circleCurve z s t)) := by
      gcongr
    rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel h2pis.ne', ENNReal.ofReal_one, one_mul] at hmul
    exact hmul
  have hcs := sq_le_lintegral_sq_Icc ENNReal.ofReal_ne_top
    (hρ.1.comp (continuous_circleCurve z s).measurable) hc_le
  have hpolar_slice : Measurable (fun θ : ℝ ↦ Complex.polarCoord.symm (s, θ)) := by
    have hcont : Continuous (fun θ : ℝ ↦
        (s : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) := by
      fun_prop
    simpa only [Complex.polarCoord_symm_apply] using hcont.measurable
  have hsq_meas : Measurable (fun θ : ℝ ↦ (ρ (z + Complex.polarCoord.symm (s, θ))) ^ 2) :=
    ((hρ.1.comp (measurable_const_add z)).comp hpolar_slice).pow_const 2
  have hch : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal s * (ρ (z + Complex.polarCoord.symm (s, θ))) ^ 2 =
      ENNReal.ofReal (2 * Real.pi * s) *
        ∫⁻ t in Icc (0 : ℝ) 1, (ρ (circleCurve z s t)) ^ 2 := by
    rw [lintegral_const_mul _ hsq_meas,
      lintegral_Ioo_neg_pi_pi_eq_two_pi_mul_Icc _ hsq_meas,
      ← mul_assoc, ← ENNReal.ofReal_mul hs0.le, mul_comm s (2 * Real.pi)]
    congr 1
    exact setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
      rw [← circleCurve_eq_polarCoord]
  rw [hch]
  calc ENNReal.ofReal (1 / (2 * Real.pi * s))
      = ENNReal.ofReal (2 * Real.pi * s) * (ENNReal.ofReal (1 / (2 * Real.pi * s))) ^ 2 := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul h2pis.le]
        congr 1
        have hne : 2 * Real.pi * s ≠ 0 := h2pis.ne'
        field_simp
    _ ≤ ENNReal.ofReal (2 * Real.pi * s) *
          ∫⁻ t in Icc (0 : ℝ) 1, (ρ (circleCurve z s t)) ^ 2 :=
        mul_le_mul_right hcs _

/-- **Exact Ahlfors–Beurling extremal length of a round annulus** (unconditional):
`curveModulus (roundAnnulus z r R) (circularCurves z r R) = ENNReal.ofReal (stdModulus r R)`. -/
public theorem curveModulus_roundAnnulus_eq_stdModulus (z : ℂ) {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R) :
    curveModulus (roundAnnulus z r R) (circularCurves z r R) =
      ENNReal.ofReal (stdModulus r R) :=
  le_antisymm
    (curveModulus_roundAnnulus_le_stdModulus z hr hR)
    (stdModulus_le_curveModulus_roundAnnulus z hr hR)

/-! ### Unconditional linear modulus growth along non-central cascades -/

/-- Number of non-central returns strictly before step `n` in the principal nest. -/
@[expose] public def noncentralCount (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (d₀ : ℕ) (x₀ : ℂ) (n : ℕ) : ℕ :=
  open Classical in
  ((Finset.range n).filter fun k ↦ ¬IsCentralReturn f U₀ Γ d₀ x₀ k).card

public lemma noncentralCount_mono (f : ℂ → ℂ) (U₀ Γ : Set ℂ) (d₀ : ℕ) (x₀ : ℂ) :
    Monotone (noncentralCount f U₀ Γ d₀ x₀) := by
  intro m n hmn
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))

public theorem tendsto_noncentralCount_of_infinitely_many_noncentral
    {f : ℂ → ℂ} {U₀ Γ : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    (hnc : ∀ N, ∃ k ≥ N, ¬IsCentralReturn f U₀ Γ d₀ x₀ k) :
    Tendsto (noncentralCount f U₀ Γ d₀ x₀) atTop atTop := by
  classical
  refine tendsto_atTop_atTop.mpr fun M ↦ ?_
  induction M with
  | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨k, hkN, hknc⟩ := hnc N
    refine ⟨k + 1, fun n hn ↦ ?_⟩
    have hMN : M ≤ noncentralCount f U₀ Γ d₀ x₀ N := hN N le_rfl
    have hlt : noncentralCount f U₀ Γ d₀ x₀ N < noncentralCount f U₀ Γ d₀ x₀ (k + 1) := by
      unfold noncentralCount
      refine Finset.card_lt_card ⟨Finset.filter_subset_filter _ (Finset.range_mono (by omega)), ?_⟩
      intro hsub
      have hmem : k ∈ (Finset.range (k + 1)).filter fun j ↦ ¬IsCentralReturn f U₀ Γ d₀ x₀ j :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), hknc⟩
      have := (Finset.mem_filter.mp (hsub hmem)).1
      rw [Finset.mem_range] at this
      omega
    have hle := noncentralCount_mono f U₀ Γ d₀ x₀ hn
    omega

/-- **Unconditional Yoccoz–Avila–Moreira linear modulus growth along non-central returns**:
if every non-central principal annulus `principalAnnulus f U₀ Γ_cut d₀ x₀ k` has
`curveModulus ≥ m₀ > 0`, then by Grötzsch superadditivity across the principal nest,
`curveModulus (principalPiece 0 \ principalPiece n) Γ ≥ m₀ * noncentralCount n`. -/
public theorem grotzsch_principalNest_linear_of_noncentral
    {f : ℂ → ℂ} {U₀ Γ_cut : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    (hf : Continuous f) (hU₀ : IsOpen U₀) (hΓ : IsClosed Γ_cut)
    (n : ℕ) (Γ : Set (ℝ → ℂ)) (Γk : ℕ → Set (ℝ → ℂ))
    (hΓsub : ∀ k < n, Γk k ⊆ Γ)
    {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hjump : ∀ k < n, ¬IsCentralReturn f U₀ Γ_cut d₀ x₀ k →
      ENNReal.ofReal m₀ ≤ curveModulus (principalAnnulus f U₀ Γ_cut d₀ x₀ k) (Γk k)) :
    ENNReal.ofReal (m₀ * (noncentralCount f U₀ Γ_cut d₀ x₀ n : ℝ)) ≤
      curveModulus
        (principalPiece f U₀ Γ_cut d₀ x₀ 0 \ principalPiece f U₀ Γ_cut d₀ x₀ n) Γ := by
  classical
  have hsum := grotzsch_principalNest_sum (d₀ := d₀) (x₀ := x₀) hf hU₀ hΓ n Γ Γk hΓsub
  refine le_trans ?_ hsum
  let S := (Finset.range n).filter fun k ↦ ¬IsCentralReturn f U₀ Γ_cut d₀ x₀ k
  calc ENNReal.ofReal (m₀ * (noncentralCount f U₀ Γ_cut d₀ x₀ n : ℝ))
      = ∑ _k ∈ S, ENNReal.ofReal m₀ := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul hm₀, ENNReal.ofReal_natCast,
          mul_comm]
        rfl
    _ ≤ ∑ k ∈ S, curveModulus (principalAnnulus f U₀ Γ_cut d₀ x₀ k) (Γk k) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        obtain ⟨hkr, hknc⟩ := Finset.mem_filter.mp hk
        exact hjump k (Finset.mem_range.mp hkr) hknc
    _ ≤ ∑ k ∈ Finset.range n, curveModulus (principalAnnulus f U₀ Γ_cut d₀ x₀ k) (Γk k) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- **Divergence of principal-nest modulus**: under infinitely many non-central returns
with uniform positive modulus jump `m₀ > 0`, the outer principal-nest modulus diverges to `⊤`. -/
public theorem tendsto_curveModulus_principalNest_top_of_noncentral
    {f : ℂ → ℂ} {U₀ Γ_cut : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    (hf : Continuous f) (hU₀ : IsOpen U₀) (hΓ : IsClosed Γ_cut)
    (hnc : ∀ N, ∃ k ≥ N, ¬IsCentralReturn f U₀ Γ_cut d₀ x₀ k)
    (Γ : Set (ℝ → ℂ)) (Γk : ℕ → Set (ℝ → ℂ))
    (hΓsub : ∀ k, Γk k ⊆ Γ)
    {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hjump : ∀ k, ¬IsCentralReturn f U₀ Γ_cut d₀ x₀ k →
      ENNReal.ofReal m₀ ≤ curveModulus (principalAnnulus f U₀ Γ_cut d₀ x₀ k) (Γk k)) :
    Tendsto
      (fun n ↦ curveModulus
        (principalPiece f U₀ Γ_cut d₀ x₀ 0 \ principalPiece f U₀ Γ_cut d₀ x₀ n) Γ)
      atTop (𝓝 ⊤) := by
  have hcnt : Tendsto (fun n ↦ m₀ * (noncentralCount f U₀ Γ_cut d₀ x₀ n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hm₀
      (tendsto_natCast_atTop_atTop.comp (tendsto_noncentralCount_of_infinitely_many_noncentral hnc))
  have hofReal : Tendsto
      (fun n ↦ ENNReal.ofReal (m₀ * (noncentralCount f U₀ Γ_cut d₀ x₀ n : ℝ))) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp hcnt
  exact tendsto_nhds_top_mono hofReal (Eventually.of_forall fun n ↦
    grotzsch_principalNest_linear_of_noncentral hf hU₀ hΓ n Γ Γk
      (fun k _ ↦ hΓsub k) hm₀.le (fun k _ hk ↦ hjump k hk))

/-- **Discharging `Tendsto m atTop atTop` for `yoccozPrincipalPiece`**:
if the critical point `0` has infinitely many non-central returns in the concrete Yoccoz
principal nest and each non-central return contributes at least `m₀ > 0` to the area-decay
modulus bound, then `volume (⋂ k, yoccozPrincipalPiece c angles R d₀ k) = 0`. -/
public theorem volume_iInter_yoccozPrincipalPiece_eq_zero_of_noncentral
    {c : ℂ} {angles : Finset ℂ} {R : ℝ} {d₀ : ℕ}
    (hnc : ∀ N, ∃ k ≥ N,
      ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozRayGraph c angles R) d₀ 0 k)
    {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hbound : ∀ k,
      volume (yoccozPrincipalPiece c angles R d₀ k) ≤
        ENNReal.ofReal (Real.exp (-2 * (m₀ *
          (noncentralCount (quad c) (equipotentialDomain c R) (yoccozRayGraph c angles R) d₀ 0 k : ℝ)))) *
          volume (yoccozPrincipalPiece c angles R d₀ 0)) :
    volume (⋂ k : ℕ, yoccozPrincipalPiece c angles R d₀ k) = 0 :=
  volume_iInter_yoccozPrincipalPiece_eq_zero
    (Tendsto.const_mul_atTop hm₀
      (tendsto_natCast_atTop_atTop.comp (tendsto_noncentralCount_of_infinitely_many_noncentral hnc)))
    hbound

end
end MandelbrotArea.Periods.Parapuzzle
