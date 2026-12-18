module

public import MandelbrotArea.ModulusShrinkage
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete quadratic pullback bounds, critical-free orbits, and Grötzsch splitting
for the Yoccoz principal nest

Advances `goal:4f6cde68` (Avila–Moreira Theorem B.1) on top of `ModulusShrinkage.lean`
and `PrincipalNest.lean`:

1. **Domain-and-family monotonicity & Lusin–Suslin branch measurability**
   (`curveModulus_mono_domain_family`, `measurable_indicator_comp_invFunOn`,
    `curveModulus_le_of_holomorphic_inj_lift`):
   discharges the branch-image and inverse-branch measurability obligations (`hU_img_meas`,
   `hbranch_meas`) in `ModulusShrinkage` unconditionally via
   `MeasurableSet.image_of_continuousOn_injOn`.
2. **Concrete `quad c` 2-branch decomposition & `(quad c)^[r]` pullback bounds**
   (`upperHalfPlane0`, `lowerHalfPlane0`, `curveModulus_quad_le_two_mul_of_double_lift`,
    `curveModulus_iter_quad_le_two_mul_of_double_lift`):
   partitions `ℂ \ {0}` into two disjoint Borel half-planes on which `quad c` is injective
   with `deriv (quad c) z = 2 * z ≠ 0`, yielding the degree-2 pullback bound for `quad c`
   and for `(quad c)^[r]` (when `(quad c)^[r - 1]` is univalent on `quad c '' A`) with no
   abstract branch-partition or measurability hypotheses.
3. **Unconditional critical-free orbits & intermediate subpiece decomposition**
   (`hasDerivAt_iter_quad`, `deriv_iter_quad_ne_zero_of_orbit_ne_zero`,
    `zero_not_mem_iter_yoccozPrincipalPiece`, `yoccozPrincipalSubpiece`,
    `zero_not_mem_iter_yoccozPrincipalSubpiece`, `mapsTo_iter_yoccozPrincipalSubpiece`):
   proves unconditionally that for every level `k`:
   - `0 ∉ (quad c)^[j] '' Y_{k+1}` for all `1 ≤ j < r_k`, so `deriv ((quad c)^[r_k]) ≠ 0` on
     `Y_{k+1} \ {0}`;
   - for the intermediate subpiece `U_k = P_{d_k + r_{k+1}}(0)` satisfying
     `Y_{k+2} ⊆ U_k ⊆ Y_{k+1}`, `0 ∉ (quad c)^[j] '' U_k` for all `1 ≤ j < r_{k+1}`,
     so `deriv ((quad c)^[r_{k+1}]) ≠ 0` on `U_k \ {0}` and `(quad c)^[r_{k+1}]` maps
     `U_k` into `Y_k` and `Y_{k+2}` into `Y_{k+1}`.
4. **Unconditional Grötzsch splitting of `A_{k+1}` & initial-annulus positive modulus**
   (`grotzsch_yoccozPrincipalAnnulus_split`,
    `pos_curveModulus_yoccozPrincipalAnnulus_of_ball_containment`):
   splits `A_{k+1} = Y_{k+1} \ Y_{k+2}` disjointly into the outer subannulus `Y_{k+1} \ U_k`
   and the inner subannulus `U_k \ Y_{k+2}` with additive modulus lower bound, and gives a
   concrete positive lower bound `0 < stdModulus r R_out ≤ curveModulus A_k (enclosingCurves A_k Y_{k+1})`
   from round-annulus containment.
5. **Post-non-central & outer-subannulus reductions of `hjump`**
   (`iInter_closure_principalPiece_eq_singleton_of_infinite_jump`,
    `volume_iInter_yoccozPrincipalPiece_eq_zero_of_post_noncentral_modulus`,
    `volume_iInter_yoccozPrincipalPiece_eq_zero_of_outer_subannulus_modulus`):
   replaces the non-central index hypothesis at `A_k` (which can decay as `2^{-N}` at the
   end of a long central cascade of length `N`) with a lower bound at ANY infinite set of
   indices — in particular at the post-non-central annuli `A_{k+1}` or just their outer
   subannuli `Y_{k+1} \ U_k`.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real BigOperators

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Renorm Renorm.Julia

/-! ### 1. Domain-and-family monotonicity & Lusin–Suslin branch measurability -/

/-- `curveModulus A Γ` is monotone in both the domain `A` and the curve family `Γ`:
enlarging `A` or `Γ` cannot decrease the conformal modulus. -/
public lemma curveModulus_mono_domain_family {A₁ A₂ : Set ℂ} {Γ₁ Γ₂ : Set (ℝ → ℂ)}
    (hA : A₁ ⊆ A₂) (hΓ : Γ₁ ⊆ Γ₂) :
    curveModulus A₁ Γ₁ ≤ curveModulus A₂ Γ₂ := by
  refine le_iInf fun ρ ↦ le_iInf fun hρ ↦ ?_
  have hρ₁ : AdmissibleMetric Γ₁ ρ := ⟨hρ.1, fun γ hγ ↦ hρ.2 γ (hΓ hγ)⟩
  exact (curveModulus_le hρ₁).trans (lintegral_mono_set hA)

/-- **Lusin–Suslin inverse-branch measurability**: for any measurable `U ⊆ ℂ`, continuous
injective `f : ℂ → ℂ` on `U`, and measurable `g : ℂ → ℝ≥0∞`, the pushforward indicator
`(f '' U).indicator (fun w ↦ g (invFunOn f U w))` is Borel measurable. -/
public theorem measurable_indicator_comp_invFunOn {U : Set ℂ} {f : ℂ → ℂ} {g : ℂ → ℝ≥0∞}
    (hU : MeasurableSet U) (hf_cont : ContinuousOn f U) (hf_inj : InjOn f U)
    (hg : Measurable g) :
    Measurable ((f '' U).indicator (fun w ↦ g (Function.invFunOn f U w))) := by
  have himg_meas : MeasurableSet (f '' U) :=
    hU.image_of_continuousOn_injOn hf_cont hf_inj
  refine fun s hs ↦ ?_
  have hpre :
      ((f '' U).indicator (fun w ↦ g (Function.invFunOn f U w))) ⁻¹' s =
        (f '' (U ∩ g ⁻¹' s)) ∪ ((f '' U)ᶜ ∩ {w : ℂ | (0 : ℝ≥0∞) ∈ s}) := by
    ext w
    by_cases hw : w ∈ f '' U
    · rcases hw with ⟨z, hzU, rfl⟩
      have hinv : Function.invFunOn f U (f z) = z := hf_inj.leftInvOn_invFunOn hzU
      simp only [mem_preimage, indicator_of_mem (mem_image_of_mem f hzU), hinv,
        mem_union, mem_inter_iff, mem_compl_iff, mem_image]
      constructor
      · intro hgz
        exact Or.inl ⟨z, ⟨hzU, hgz⟩, rfl⟩
      · rintro (⟨z', ⟨hz'U, hgz'⟩, heq⟩ | ⟨hno, _⟩)
        · have hzz' : z' = z := hf_inj hz'U hzU heq
          simpa [hzz'] using hgz'
        · exact False.elim (hno ⟨z, hzU, rfl⟩)
    · simp only [mem_preimage, indicator_of_notMem hw, mem_union, mem_inter_iff,
        mem_compl_iff, mem_ofPred_eq, hw, not_false_eq_true, true_and]
      constructor
      · intro h0s
        exact Or.inr h0s
      · rintro (⟨z, ⟨hzU, _⟩, rfl⟩ | h0s)
        · exact False.elim (hw ⟨z, hzU, rfl⟩)
        · exact h0s
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · exact (hU.inter (hg hs)).image_of_continuousOn_injOn
      (hf_cont.mono inter_subset_left) (hf_inj.mono inter_subset_left)
  · by_cases h0 : (0 : ℝ≥0∞) ∈ s
    · simp [h0, himg_meas.compl]
    · simp [h0]

/-- **Unconditional degree-1 (univalent) holomorphic pullback bound** with no
branch-image or inverse-branch measurability hypotheses: all measurability follows
automatically from Lusin–Suslin (`MeasurableSet.image_of_continuousOn_injOn`). -/
public theorem curveModulus_le_of_holomorphic_inj_lift
    {A : Set ℂ} {Γ Γ' : Set (ℝ → ℂ)} {f f' : ℂ → ℂ}
    (hA_meas : MeasurableSet A)
    (hf_deriv : ∀ z ∈ A, HasDerivAt f (f' z) z)
    (hf'_meas : Measurable f')
    (hf_inj : InjOn f A)
    (hf'_ne : ∀ z ∈ A, f' z ≠ 0)
    (hlift : ∀ γ' ∈ Γ', ∃ γ ∈ Γ,
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ A) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f (γ t) = γ' t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ' (f' (γ t) * deriv γ t) t)) :
    curveModulus (f '' A) Γ' ≤ curveModulus A Γ := by
  have hf_cont : ContinuousOn f A := fun z hz ↦ (hf_deriv z hz).continuousAt.continuousWithinAt
  have hres := curveModulus_le_deg_mul_of_holomorphic_lift
    (d := 1) (U := fun _ ↦ A) (f := f) (f' := f') (by norm_num)
    (fun _ ↦ hA_meas)
    (fun _ ↦ hA_meas.image_of_continuousOn_injOn hf_cont hf_inj)
    (fun _ ↦ Subset.rfl)
    (fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)))
    (fun _ ↦ hf_deriv)
    (fun _ ↦ hf_inj)
    (fun _ ↦ hf'_ne)
    (fun ρ hρ _ ↦ measurable_indicator_comp_invFunOn hA_meas hf_cont hf_inj
      (hρ.div (ENNReal.measurable_ofReal.comp hf'_meas.norm)))
    (fun γ' hγ' ↦ by
      obtain ⟨γ, hγ, hγA, hcomp, hderiv'⟩ := hlift γ' hγ'
      refine ⟨γ, hγ, fun t ht ↦ mem_iUnion.mpr ⟨0, hγA t ht⟩, hcomp, hderiv'⟩)
  simpa using hres

/-! ### 2. Concrete `quad c` 2-branch decomposition & `(quad c)^[r]` pullback bounds -/

/-- Upper half-plane together with the positive real axis. -/
@[expose] public def upperHalfPlane0 : Set ℂ :=
  {z : ℂ | 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)}

/-- Lower half-plane together with the negative real axis. -/
@[expose] public def lowerHalfPlane0 : Set ℂ :=
  {z : ℂ | z.im < 0 ∨ (z.im = 0 ∧ z.re < 0)}

public lemma measurableSet_upperHalfPlane0 : MeasurableSet upperHalfPlane0 := by
  have h1 : MeasurableSet {z : ℂ | 0 < z.im} :=
    measurableSet_lt measurable_const Complex.continuous_im.measurable
  have h2 : MeasurableSet {z : ℂ | z.im = 0} :=
    measurableSet_eq_fun Complex.continuous_im.measurable measurable_const
  have h3 : MeasurableSet {z : ℂ | 0 < z.re} :=
    measurableSet_lt measurable_const Complex.continuous_re.measurable
  exact h1.union (h2.inter h3)

public lemma measurableSet_lowerHalfPlane0 : MeasurableSet lowerHalfPlane0 := by
  have h1 : MeasurableSet {z : ℂ | z.im < 0} :=
    measurableSet_lt Complex.continuous_im.measurable measurable_const
  have h2 : MeasurableSet {z : ℂ | z.im = 0} :=
    measurableSet_eq_fun Complex.continuous_im.measurable measurable_const
  have h3 : MeasurableSet {z : ℂ | z.re < 0} :=
    measurableSet_lt Complex.continuous_re.measurable measurable_const
  exact h1.union (h2.inter h3)

public lemma disjoint_upperHalfPlane0_lowerHalfPlane0 :
    Disjoint upperHalfPlane0 lowerHalfPlane0 := by
  rw [Set.disjoint_left]
  rintro z (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩) <;> linarith

public lemma upperHalfPlane0_union_lowerHalfPlane0 :
    upperHalfPlane0 ∪ lowerHalfPlane0 = ({0} : Set ℂ)ᶜ := by
  ext z
  simp only [upperHalfPlane0, lowerHalfPlane0, mem_union, mem_ofPred_eq, mem_compl_iff,
    mem_singleton_iff]
  constructor
  · rintro ((h | ⟨_, h⟩) | (h | ⟨_, h⟩)) hz <;> subst hz <;> simp at h
  · intro hz
    rcases lt_trichotomy z.im 0 with him | him | him
    · exact Or.inr (Or.inl him)
    · rcases lt_trichotomy z.re 0 with hre | hre | hre
      · exact Or.inr (Or.inr ⟨him, hre⟩)
      · exact False.elim (hz (Complex.ext hre him))
      · exact Or.inl (Or.inr ⟨him, hre⟩)
    · exact Or.inl (Or.inl him)

public lemma neg_mem_lowerHalfPlane0_of_upper {z : ℂ} (hz : z ∈ upperHalfPlane0) :
    -z ∈ lowerHalfPlane0 := by
  rcases hz with h | ⟨h1, h2⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨by simp [h1], by simp [h2]⟩

public lemma neg_mem_upperHalfPlane0_of_lower {z : ℂ} (hz : z ∈ lowerHalfPlane0) :
    -z ∈ upperHalfPlane0 := by
  rcases hz with h | ⟨h1, h2⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨by simp [h1], by simp [h2]⟩

public lemma injOn_quad_upperHalfPlane0 (c : ℂ) : InjOn (quad c) upperHalfPlane0 := by
  intro z hz w hw hzw
  have hsq : z ^ 2 = w ^ 2 := by
    have : z ^ 2 + c = w ^ 2 + c := hzw
    exact add_right_cancel this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
  · rfl
  · exact False.elim ((Set.disjoint_left.mp disjoint_upperHalfPlane0_lowerHalfPlane0)
      hz (neg_mem_lowerHalfPlane0_of_upper hw))

public lemma injOn_quad_lowerHalfPlane0 (c : ℂ) : InjOn (quad c) lowerHalfPlane0 := by
  intro z hz w hw hzw
  have hsq : z ^ 2 = w ^ 2 := by
    have : z ^ 2 + c = w ^ 2 + c := hzw
    exact add_right_cancel this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
  · rfl
  · exact False.elim ((Set.disjoint_left.mp disjoint_upperHalfPlane0_lowerHalfPlane0)
      (neg_mem_upperHalfPlane0_of_lower hw) hz)

/-- **Concrete `quad c` 2-sheeted covering pullback bound** (no branch-partition,
half-plane, or measurability hypotheses): on any measurable `A ⊆ {0}ᶜ`, if every `γ' ∈ Γ'`
admits a measurable antipodal double lift `γ ∈ Γ` (`γ (t / 2 + 1 / 2) = -γ (t / 2)` in `A`
for `t ∈ Ioo 0 1`) projecting to `γ'` under `quad c`, then
`curveModulus (quad c '' A) Γ' ≤ 2 * curveModulus A Γ`. -/
public theorem curveModulus_quad_le_two_mul_of_double_lift {c : ℂ} {A : Set ℂ} {Γ Γ' : Set (ℝ → ℂ)}
    (hA_meas : MeasurableSet A) (hA0 : (0 : ℂ) ∉ A)
    (hlift : ∀ γ' ∈ Γ', ∃ γ ∈ Γ,
      Measurable γ ∧ Measurable (deriv γ) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        γ (t / 2) ∈ A ∧ γ (t / 2 + 1 / 2) = -γ (t / 2) ∧ γ (t / 2 + 1 / 2) ∈ A) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, quad c (γ (t / 2)) = γ' t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        ‖deriv γ' t‖ = ‖2 * γ (t / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2)‖) ∧
        ‖deriv γ' t‖ = ‖2 * γ (t / 2 + 1 / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2 + 1 / 2)‖))) :
    curveModulus (quad c '' A) Γ' ≤ 2 * curveModulus A Γ := by
  let U : Fin 2 → Set ℂ := ![A ∩ upperHalfPlane0, A ∩ lowerHalfPlane0]
  have hU_meas : ∀ i, MeasurableSet (U i) := by
    intro i; fin_cases i
    · exact hA_meas.inter measurableSet_upperHalfPlane0
    · exact hA_meas.inter measurableSet_lowerHalfPlane0
  have hU_sub : ∀ i, U i ⊆ A := by
    intro i; fin_cases i <;> exact inter_subset_left
  have hU_disj : Pairwise (Disjoint on U) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact disjoint_upperHalfPlane0_lowerHalfPlane0.mono inter_subset_right inter_subset_right
    · exact disjoint_upperHalfPlane0_lowerHalfPlane0.symm.mono inter_subset_right inter_subset_right
    · exact False.elim (hij rfl)
  have hf_inj : ∀ i, InjOn (quad c) (U i) := by
    intro i; fin_cases i
    · exact (injOn_quad_upperHalfPlane0 c).mono inter_subset_right
    · exact (injOn_quad_lowerHalfPlane0 c).mono inter_subset_right
  have hf_deriv : ∀ i, ∀ z ∈ U i, HasDerivAt (quad c) (2 * z) z := by
    intro _ z _
    have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
      simpa [pow_one] using hasDerivAt_pow 2 z
    change HasDerivAt (fun w : ℂ ↦ w ^ 2 + c) (2 * z) z
    exact h1.add_const c
  have hf'_ne : ∀ i, ∀ z ∈ U i, (2 : ℂ) * z ≠ 0 := by
    intro i z hz
    have hz0 : z ≠ 0 := fun h ↦ hA0 (h ▸ hU_sub i hz)
    exact mul_ne_zero (by norm_num) hz0
  have hf_cont : ∀ i, ContinuousOn (quad c) (U i) :=
    fun _ ↦ (continuous_quad c).continuousOn
  have hf'_meas : Measurable (fun z : ℂ ↦ (2 : ℂ) * z) :=
    measurable_const.mul measurable_id
  refine curveModulus_le_two_mul_of_double_lift (U := U) (f := quad c) (f' := fun z ↦ 2 * z)
    hU_meas
    (fun i ↦ (hU_meas i).image_of_continuousOn_injOn (hf_cont i) (hf_inj i))
    hU_sub hU_disj hf_deriv hf_inj hf'_ne
    (fun ρ hρ i ↦ measurable_indicator_comp_invFunOn (hU_meas i) (hf_cont i) (hf_inj i)
      (hρ.div (ENNReal.measurable_ofReal.comp hf'_meas.norm)))
    (fun γ' hγ' ↦ by
      obtain ⟨γ, hγ, hmγ, hmdγ, hanti, hproj, hnorm⟩ := hlift γ' hγ'
      refine ⟨γ, hγ, hmγ, hmdγ, fun t ht ↦ ?_, fun t ht ↦ ?_, hnorm⟩
      · obtain ⟨h1, heq, h2⟩ := hanti t ht
        have hne : γ (t / 2) ∈ ({0} : Set ℂ)ᶜ := fun hz ↦ hA0 (hz ▸ h1)
        rw [← upperHalfPlane0_union_lowerHalfPlane0] at hne
        rcases hne with hu | hl
        · exact Or.inl ⟨⟨h1, hu⟩, ⟨h2, heq ▸ neg_mem_lowerHalfPlane0_of_upper hu⟩⟩
        · exact Or.inr ⟨⟨h1, hl⟩, ⟨h2, heq ▸ neg_mem_upperHalfPlane0_of_lower hl⟩⟩
      · obtain ⟨_, heq, _⟩ := hanti t ht
        refine ⟨hproj t ht, ?_⟩
        rw [heq]
        have hq : quad c (-γ (t / 2)) = quad c (γ (t / 2)) := by unfold quad; ring
        rw [hq, hproj t ht])

/-! ### 3. Exact derivative of `(quad c)^[m]` and critical-free principal-nest orbits -/

/-- Explicit derivative formula for iterates of `quad c`:
`HasDerivAt ((quad c)^[m]) (∏ j ∈ Finset.range m, (2 * (quad c)^[j] z)) z`. -/
public theorem hasDerivAt_iter_quad (c : ℂ) (m : ℕ) (z : ℂ) :
    HasDerivAt ((quad c)^[m]) (∏ j ∈ Finset.range m, (2 * (quad c)^[j] z)) z := by
  induction m with
  | zero =>
    simpa using hasDerivAt_id z
  | succ m ih =>
    rw [Function.iterate_succ', Finset.prod_range_succ, mul_comm]
    have hq : HasDerivAt (quad c) (2 * (quad c)^[m] z) ((quad c)^[m] z) := by
      have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * (quad c)^[m] z) ((quad c)^[m] z) := by
        simpa [pow_one] using hasDerivAt_pow 2 ((quad c)^[m] z)
      change HasDerivAt (fun w : ℂ ↦ w ^ 2 + c) (2 * (quad c)^[m] z) ((quad c)^[m] z)
      exact h1.add_const c
    exact HasDerivAt.comp z hq ih

public lemma continuous_iter_quad_deriv (c : ℂ) (m : ℕ) :
    Continuous (fun z : ℂ ↦ ∏ j ∈ Finset.range m, (2 * (quad c)^[j] z)) := by
  refine continuous_finsetProd _ fun j _ ↦ ?_
  exact continuous_const.mul ((continuous_quad c).iterate j)

/-- If `(quad c)^[j] z ≠ 0` for all `j < m`, then `deriv ((quad c)^[m]) z ≠ 0`. -/
public theorem deriv_iter_quad_ne_zero_of_orbit_ne_zero {c : ℂ} {m : ℕ} {z : ℂ}
    (h : ∀ j < m, (quad c)^[j] z ≠ 0) :
    deriv ((quad c)^[m]) z ≠ 0 := by
  rw [(hasDerivAt_iter_quad c m z).deriv]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  exact mul_ne_zero (by norm_num) (h j (Finset.mem_range.mp hj))

/-- **Concrete `(quad c)^[r]` degree-2 pullback bound** (`r ≥ 1`), factoring
`(quad c)^[r] = (quad c)^[r - 1] ∘ quad c`:
if `A ⊆ {0}ᶜ` is measurable, `0 ∉ (quad c)^[j] '' A` for all `1 ≤ j < r`, and
`(quad c)^[r - 1]` is injective on `quad c '' A`, then lifting `Γ'' → Γ'` under
`(quad c)^[r - 1]` and double-lifting `Γ' → Γ` under `quad c` gives
`curveModulus ((quad c)^[r] '' A) Γ'' ≤ 2 * curveModulus A Γ`. -/
public theorem curveModulus_iter_quad_le_two_mul_of_double_lift {c : ℂ} {r : ℕ} (hr : 1 ≤ r)
    {A : Set ℂ} {Γ Γ' Γ'' : Set (ℝ → ℂ)}
    (hA_meas : MeasurableSet A) (hA0 : (0 : ℂ) ∉ A)
    (hcrit : ∀ j, 1 ≤ j → j < r → ∀ z ∈ A, (quad c)^[j] z ≠ 0)
    (hinj : InjOn ((quad c)^[r - 1]) (quad c '' A))
    (hlift1 : ∀ γ'' ∈ Γ'', ∃ γ' ∈ Γ',
      (∀ t ∈ Icc (0 : ℝ) 1, γ' t ∈ quad c '' A) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (quad c)^[r - 1] (γ' t) = γ'' t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt γ'' (deriv ((quad c)^[r - 1]) (γ' t) * deriv γ' t) t))
    (hlift2 : ∀ γ' ∈ Γ', ∃ γ ∈ Γ,
      Measurable γ ∧ Measurable (deriv γ) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        γ (t / 2) ∈ A ∧ γ (t / 2 + 1 / 2) = -γ (t / 2) ∧ γ (t / 2 + 1 / 2) ∈ A) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, quad c (γ (t / 2)) = γ' t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        ‖deriv γ' t‖ = ‖2 * γ (t / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2)‖) ∧
        ‖deriv γ' t‖ = ‖2 * γ (t / 2 + 1 / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2 + 1 / 2)‖))) :
    curveModulus ((quad c)^[r] '' A) Γ'' ≤ 2 * curveModulus A Γ := by
  have himg_eq : (quad c)^[r] '' A = (quad c)^[r - 1] '' (quad c '' A) := by
    rw [← Set.image_comp]
    have hcomp : (quad c)^[r - 1] ∘ quad c = (quad c)^[r] := by
      have hr' : r = (r - 1) + 1 := by omega
      conv_rhs => rw [hr', Function.iterate_succ]
    rw [hcomp]
  have hqA_meas : MeasurableSet (quad c '' A) := by
    have hsplit : A = (A ∩ upperHalfPlane0) ∪ (A ∩ lowerHalfPlane0) := by
      ext z
      constructor
      · intro hz
        have hz0 : z ∈ ({0} : Set ℂ)ᶜ := fun h ↦ hA0 (h ▸ hz)
        rw [← upperHalfPlane0_union_lowerHalfPlane0] at hz0
        rcases hz0 with hu | hl
        · exact Or.inl ⟨hz, hu⟩
        · exact Or.inr ⟨hz, hl⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    rw [hsplit, Set.image_union]
    exact ((hA_meas.inter measurableSet_upperHalfPlane0).image_of_continuousOn_injOn
        (continuous_quad c).continuousOn
        ((injOn_quad_upperHalfPlane0 c).mono inter_subset_right)).union
      ((hA_meas.inter measurableSet_lowerHalfPlane0).image_of_continuousOn_injOn
        (continuous_quad c).continuousOn
        ((injOn_quad_lowerHalfPlane0 c).mono inter_subset_right))
  let g' : ℂ → ℂ := fun w ↦ ∏ j ∈ Finset.range (r - 1), (2 * (quad c)^[j] w)
  have hg'_eq : ∀ w, deriv ((quad c)^[r - 1]) w = g' w :=
    fun w ↦ (hasDerivAt_iter_quad c (r - 1) w).deriv
  have hg'_ne : ∀ w ∈ quad c '' A, g' w ≠ 0 := by
    rintro w ⟨z, hzA, rfl⟩
    rw [← hg'_eq]
    refine deriv_iter_quad_ne_zero_of_orbit_ne_zero fun j hj ↦ ?_
    have hiter : (quad c)^[j] (quad c z) = (quad c)^[j + 1] z := by
      rw [← Function.iterate_succ_apply]
    rw [hiter]
    exact hcrit (j + 1) (by omega) (by omega) z hzA
  have hstep1 : curveModulus ((quad c)^[r - 1] '' (quad c '' A)) Γ'' ≤
      curveModulus (quad c '' A) Γ' :=
    curveModulus_le_of_holomorphic_inj_lift hqA_meas
      (fun w _ ↦ hasDerivAt_iter_quad c (r - 1) w)
      (continuous_iter_quad_deriv c (r - 1)).measurable
      hinj hg'_ne
      (fun γ'' hγ'' ↦ by
        obtain ⟨γ', hγ', h1, h2, h3⟩ := hlift1 γ'' hγ''
        exact ⟨γ', hγ', h1, h2, fun t ht ↦ by simpa [hg'_eq] using h3 t ht⟩)
  have hstep2 : curveModulus (quad c '' A) Γ' ≤ 2 * curveModulus A Γ :=
    curveModulus_quad_le_two_mul_of_double_lift hA_meas hA0 hlift2
  rw [himg_eq]
  exact hstep1.trans hstep2

/-- **Unconditional critical-free orbit on `Y_{k+1}`**:
for every `1 ≤ j < r_k` and every `z ∈ Y_{k+1}`, `(quad c)^[j] z ≠ 0`. -/
public theorem zero_not_mem_iter_yoccozPrincipalPiece {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R (yoccozPrincipalDepth c angles R d₀ (k + 1)))
    {j : ℕ} (hj1 : 1 ≤ j) (hjr : j < yoccozPrincipalReturnTime c angles R d₀ k)
    {z : ℂ} (hz : z ∈ yoccozPrincipalPiece c angles R d₀ (k + 1)) :
    (quad c)^[j] z ≠ 0 := by
  intro hzero
  set dk := yoccozPrincipalDepth c angles R d₀ k
  set rk := yoccozPrincipalReturnTime c angles R d₀ k
  have hle : j ≤ dk + rk := by omega
  have hmap := mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R) hle hcut hz
  have hnest : yoccozPiece c angles R (dk + rk - j) ((quad c)^[j] 0) ⊆
      yoccozPiece c angles R dk ((quad c)^[j] 0) :=
    yoccozPiece_nested c angles R (by omega) ((quad c)^[j] 0)
  have h0_mem : (0 : ℂ) ∈ yoccozPiece c angles R dk ((quad c)^[j] 0) :=
    hzero ▸ hnest hmap
  have h0_mem_Y : (0 : ℂ) ∈ yoccozPiece c angles R dk 0 := by
    have h0_cut : (0 : ℂ) ∈ yoccozCut c angles R dk :=
      puzzleCut_antitone (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R)
        (Nat.le_add_right dk rk) hcut
    exact mem_connectedComponentIn h0_cut
  have heq : yoccozPiece c angles R dk ((quad c)^[j] 0) = yoccozPiece c angles R dk 0 := by
    rcases yoccozPiece_laminar c angles R dk ((quad c)^[j] 0) 0 with h | hdisj
    · exact h
    · exact False.elim ((Set.disjoint_left.mp hdisj) h0_mem h0_mem_Y)
  have hfj_cut : (quad c)^[j] 0 ∈ yoccozCut c angles R dk := by
    have h1 : (quad c)^[j] 0 ∈ yoccozPiece c angles R (dk + rk - j) ((quad c)^[j] 0) :=
      mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R) hle hcut
        (mem_connectedComponentIn hcut)
    exact puzzlePiece_subset_cut _ _ _ dk _ (hnest h1)
  have hfj_Y : (quad c)^[j] 0 ∈ yoccozPrincipalPiece c angles R d₀ k := by
    change (quad c)^[j] 0 ∈ yoccozPiece c angles R dk 0
    rw [← heq]
    exact mem_connectedComponentIn hfj_cut
  have hle_ret : rk ≤ j := returnTime_le (by omega) hfj_Y
  omega

/-- Consequently, `deriv ((quad c)^[r_k]) z ≠ 0` for every `z ∈ Y_{k+1} \ {0}`. -/
public theorem deriv_iter_quad_ne_zero_on_yoccozPrincipalPiece {c : ℂ} {angles : Finset ℂ}
    {R : ℝ} {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R (yoccozPrincipalDepth c angles R d₀ (k + 1)))
    {z : ℂ} (hz : z ∈ yoccozPrincipalPiece c angles R d₀ (k + 1)) (hz0 : z ≠ 0) :
    deriv ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ k]) z ≠ 0 := by
  refine deriv_iter_quad_ne_zero_of_orbit_ne_zero fun j hj ↦ ?_
  by_cases hj0 : j = 0
  · subst hj0; simpa using hz0
  · exact zero_not_mem_iter_yoccozPrincipalPiece hcut (by omega) hj hz

/-- Intermediate principal-nest subpiece `U_k = P_{d_k + r_{k+1}}(0)`, sitting between
`Y_{k+2} = P_{d_{k+1} + r_{k+1}}(0)` and `Y_{k+1} = P_{d_k + r_k}(0)`. -/
@[expose] public def yoccozPrincipalSubpiece (c : ℂ) (angles : Finset ℂ) (R : ℝ) (d₀ k : ℕ) :
    Set ℂ :=
  yoccozPiece c angles R
    (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)) 0

public lemma isOpen_yoccozPrincipalSubpiece {c : ℂ} {angles : Finset ℂ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1) (R : ℝ) (d₀ k : ℕ) :
    IsOpen (yoccozPrincipalSubpiece c angles R d₀ k) :=
  isOpen_yoccozPiece h hang R _ 0

public lemma yoccozPrincipalPiece_succ_succ_subset_subpiece (c : ℂ) (angles : Finset ℂ)
    (R : ℝ) (d₀ k : ℕ) :
    yoccozPrincipalPiece c angles R d₀ (k + 2) ⊆ yoccozPrincipalSubpiece c angles R d₀ k := by
  refine yoccozPiece_nested c angles R ?_ 0
  change yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1) ≤
    yoccozPrincipalDepth c angles R d₀ (k + 1) + yoccozPrincipalReturnTime c angles R d₀ (k + 1)
  exact Nat.add_le_add_right (principalDepth_mono _ _ _ _ _ (Nat.le_succ k)) _

public lemma yoccozPrincipalSubpiece_subset_succ {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    {d₀ k : ℕ}
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1))) :
    yoccozPrincipalSubpiece c angles R d₀ k ⊆ yoccozPrincipalPiece c angles R d₀ (k + 1) := by
  refine yoccozPiece_nested c angles R ?_ 0
  change yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ k ≤
    yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)
  exact Nat.add_le_add_left (principalReturnTime_mono (Nat.le_succ k) hrec_succ) _

/-- **Unconditional critical-free orbit on the intermediate subpiece `U_k = P_{d_k + r_{k+1}}(0)`**:
for EVERY level `k` (central or non-central), every `1 ≤ j < r_{k+1}`, and every `z ∈ U_k`,
`(quad c)^[j] z ≠ 0`.

Proof splits `1 ≤ j < r_{k+1}` at `r_{k+1} - r_k`:
- For `1 ≤ j ≤ r_{k+1} - r_k`, depth `d_k + r_{k+1} - j ≥ d_{k+1}`, so `0 ∈ P_{d_k + r_{k+1} - j}(f^j 0)`
  would force `f^j 0 ∈ Y_{k+1}`, contradicting minimality of `r_{k+1}`.
- For `r_{k+1} - r_k < j < r_{k+1}`, letting `u = r_{k+1} - j` (`1 ≤ u < r_k`),
  `0 ∈ P_{d_k + u}(f^j 0)` would force `f^j 0 ∈ P_{d_k + u}(0)`, hence
  `f^{r_{k+1}}(0) = f^u(f^j 0) ∈ P_{d_k}(f^u 0) ∩ Y_k`, forcing `f^u 0 ∈ Y_k`,
  contradicting minimality of `r_k`. -/
public theorem zero_not_mem_iter_yoccozPrincipalSubpiece {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    {j : ℕ} (hj1 : 1 ≤ j) (hjr : j < yoccozPrincipalReturnTime c angles R d₀ (k + 1))
    {z : ℂ} (hz : z ∈ yoccozPrincipalSubpiece c angles R d₀ k) :
    (quad c)^[j] z ≠ 0 := by
  intro hzero
  set dk := yoccozPrincipalDepth c angles R d₀ k
  set rk := yoccozPrincipalReturnTime c angles R d₀ k
  set r1 := yoccozPrincipalReturnTime c angles R d₀ (k + 1)
  have hrk_le : rk ≤ r1 := principalReturnTime_mono (Nat.le_succ k) hrec_succ
  have hj_le : j ≤ dk + r1 := by omega
  have hmap : (quad c)^[j] z ∈ yoccozPiece c angles R (dk + r1 - j) ((quad c)^[j] 0) :=
    mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R) hj_le hcut hz
  have h0_mem : (0 : ℂ) ∈ yoccozPiece c angles R (dk + r1 - j) ((quad c)^[j] 0) :=
    hzero ▸ hmap
  have hfj_mem_self : (quad c)^[j] 0 ∈ yoccozPiece c angles R (dk + r1 - j) ((quad c)^[j] 0) :=
    mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R) hj_le hcut
      (mem_connectedComponentIn hcut)
  by_cases hcase : j ≤ r1 - rk
  · -- Case 1: depth dk + r1 - j ≥ dk + rk = d_{k+1}
    have hdepth : dk + rk ≤ dk + r1 - j := by omega
    have hnest := yoccozPiece_nested c angles R hdepth ((quad c)^[j] 0)
    have h0_in : (0 : ℂ) ∈ yoccozPiece c angles R (dk + rk) ((quad c)^[j] 0) := hnest h0_mem
    have h0_cut1 : (0 : ℂ) ∈ yoccozCut c angles R (dk + rk) :=
      puzzleCut_antitone (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R)
        (by omega) hcut
    have h0_Y1 : (0 : ℂ) ∈ yoccozPiece c angles R (dk + rk) 0 := mem_connectedComponentIn h0_cut1
    have heq : yoccozPiece c angles R (dk + rk) ((quad c)^[j] 0) =
        yoccozPiece c angles R (dk + rk) 0 := by
      rcases yoccozPiece_laminar c angles R (dk + rk) ((quad c)^[j] 0) 0 with h | hdisj
      · exact h
      · exact False.elim ((Set.disjoint_left.mp hdisj) h0_in h0_Y1)
    have hfj_Y1 : (quad c)^[j] 0 ∈ yoccozPrincipalPiece c angles R d₀ (k + 1) := by
      change (quad c)^[j] 0 ∈ yoccozPiece c angles R (dk + rk) 0
      rw [← heq]
      exact hnest hfj_mem_self
    have hle_r1 : r1 ≤ j := returnTime_le (by omega) hfj_Y1
    omega
  · -- Case 2: r1 - rk < j < r1, so u := r1 - j satisfies 1 ≤ u < rk
    set u := r1 - j
    have hu1 : 1 ≤ u := by omega
    have hurk : u < rk := by omega
    have hdepth_eq : dk + r1 - j = dk + u := by omega
    rw [hdepth_eq] at h0_mem hfj_mem_self
    have h0_cut_u : (0 : ℂ) ∈ yoccozCut c angles R (dk + u) :=
      puzzleCut_antitone (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R)
        (by omega) hcut
    have h0_Pu : (0 : ℂ) ∈ yoccozPiece c angles R (dk + u) 0 := mem_connectedComponentIn h0_cut_u
    have heq_u : yoccozPiece c angles R (dk + u) ((quad c)^[j] 0) =
        yoccozPiece c angles R (dk + u) 0 := by
      rcases yoccozPiece_laminar c angles R (dk + u) ((quad c)^[j] 0) 0 with h | hdisj
      · exact h
      · exact False.elim ((Set.disjoint_left.mp hdisj) h0_mem h0_Pu)
    have hfj_Pu : (quad c)^[j] 0 ∈ yoccozPiece c angles R (dk + u) 0 := by
      rw [← heq_u]; exact hfj_mem_self
    have hu_le : u ≤ dk + u := Nat.le_add_left u dk
    have hmap_u := mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R)
      hu_le h0_cut_u hfj_Pu
    have hsub_u : dk + u - u = dk := Nat.add_sub_cancel dk u
    rw [hsub_u] at hmap_u
    have hcomp_u : (quad c)^[u] ((quad c)^[j] 0) = (quad c)^[r1] 0 := by
      rw [← Function.iterate_add_apply]
      congr 1; omega
    rw [hcomp_u] at hmap_u
    have hret_Y1 : (quad c)^[r1] 0 ∈ yoccozPrincipalPiece c angles R d₀ (k + 1) :=
      firstReturn_mem hrec_succ
    have hret_Yk : (quad c)^[r1] 0 ∈ yoccozPiece c angles R dk 0 :=
      principalPiece_antitone _ _ _ _ _ (Nat.le_succ k) hret_Y1
    have heq_dk : yoccozPiece c angles R dk ((quad c)^[u] 0) = yoccozPiece c angles R dk 0 := by
      rcases yoccozPiece_laminar c angles R dk ((quad c)^[u] 0) 0 with h | hdisj
      · exact h
      · exact False.elim ((Set.disjoint_left.mp hdisj) hmap_u hret_Yk)
    have hfu_mem : (quad c)^[u] 0 ∈ yoccozPiece c angles R dk ((quad c)^[u] 0) := by
      have h := mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R)
        hu_le h0_cut_u h0_Pu
      rwa [hsub_u] at h
    have hfu_Yk : (quad c)^[u] 0 ∈ yoccozPrincipalPiece c angles R d₀ k := by
      change (quad c)^[u] 0 ∈ yoccozPiece c angles R dk 0
      rw [← heq_dk]; exact hfu_mem
    have hle_rk : rk ≤ u := returnTime_le (by omega) hfu_Yk
    omega

/-- Consequently, `deriv ((quad c)^[r_{k+1}]) z ≠ 0` for every `z ∈ U_k \ {0}`. -/
public theorem deriv_iter_quad_ne_zero_on_yoccozPrincipalSubpiece {c : ℂ} {angles : Finset ℂ}
    {R : ℝ} {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    {z : ℂ} (hz : z ∈ yoccozPrincipalSubpiece c angles R d₀ k) (hz0 : z ≠ 0) :
    deriv ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)]) z ≠ 0 := by
  refine deriv_iter_quad_ne_zero_of_orbit_ne_zero fun j hj ↦ ?_
  by_cases hj0 : j = 0
  · subst hj0; simpa using hz0
  · exact zero_not_mem_iter_yoccozPrincipalSubpiece hcut hrec_succ (by omega) hj hz

/-- `(quad c)^[r_{k+1}]` maps `U_k = P_{d_k + r_{k+1}}(0)` into `Y_k`. -/
public theorem mapsTo_iter_yoccozPrincipalSubpiece {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1))) :
    MapsTo ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)])
      (yoccozPrincipalSubpiece c angles R d₀ k)
      (yoccozPrincipalPiece c angles R d₀ k) := by
  set dk := yoccozPrincipalDepth c angles R d₀ k
  set r1 := yoccozPrincipalReturnTime c angles R d₀ (k + 1)
  have hmap := mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R)
    (Nat.le_add_left r1 dk) hcut
  rw [Nat.add_sub_cancel] at hmap
  have hret_Yk : (quad c)^[r1] 0 ∈ yoccozPrincipalPiece c angles R d₀ k :=
    principalPiece_antitone _ _ _ _ _ (Nat.le_succ k) (firstReturn_mem hrec_succ)
  have heq : yoccozPiece c angles R dk ((quad c)^[r1] 0) =
      yoccozPrincipalPiece c angles R d₀ k :=
    (connectedComponentIn_eq hret_Yk).symm
  rwa [heq] at hmap

/-! ### 4. Unconditional Grötzsch splitting of `A_{k+1}` & initial-annulus positive modulus -/

/-- **Unconditional Grötzsch splitting of `A_{k+1}`**:
`A_{k+1} = Y_{k+1} \ Y_{k+2}` splits disjointly into the outer subannulus `Y_{k+1} \ U_k`
and the inner subannulus `U_k \ Y_{k+2}`, so their enclosing-curve moduli add below
`curveModulus A_{k+1} (enclosingCurves A_{k+1} Y_{k+2})`. -/
public theorem grotzsch_yoccozPrincipalAnnulus_split {c : ℂ} {angles : Finset ℂ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1) (R : ℝ) (d₀ k : ℕ)
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    {Γ_out Γ_in : Set (ℝ → ℂ)}
    (hΓ_out : Γ_out ⊆ enclosingCurves
      (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
      (yoccozPrincipalSubpiece c angles R d₀ k))
    (hΓ_in : Γ_in ⊆ enclosingCurves
      (yoccozPrincipalSubpiece c angles R d₀ k \ yoccozPrincipalPiece c angles R d₀ (k + 2))
      (yoccozPrincipalPiece c angles R d₀ (k + 2))) :
    curveModulus
      (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
      Γ_out +
    curveModulus
      (yoccozPrincipalSubpiece c angles R d₀ k \ yoccozPrincipalPiece c angles R d₀ (k + 2))
      Γ_in ≤
    curveModulus (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
      (enclosingCurves (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
        (yoccozPrincipalPiece c angles R d₀ (k + 2))) := by
  set Y1 := yoccozPrincipalPiece c angles R d₀ (k + 1)
  set U := yoccozPrincipalSubpiece c angles R d₀ k
  set Y2 := yoccozPrincipalPiece c angles R d₀ (k + 2)
  have hY2U : Y2 ⊆ U := yoccozPrincipalPiece_succ_succ_subset_subpiece c angles R d₀ k
  have hUY1 : U ⊆ Y1 := yoccozPrincipalSubpiece_subset_succ hrec_succ
  have hdisj : Disjoint (Y1 \ U) (U \ Y2) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 hx2.1
  have hsub_out : Y1 \ U ⊆ Y1 \ Y2 := sdiff_subset_sdiff Subset.rfl hY2U
  have hsub_in : U \ Y2 ⊆ Y1 \ Y2 := sdiff_subset_sdiff hUY1 Subset.rfl
  have hmeas_in : MeasurableSet (U \ Y2) :=
    (isOpen_yoccozPrincipalSubpiece h hang R d₀ k).measurableSet.diff
      (isOpen_yoccozPrincipalPiece h hang R d₀ (k + 2)).measurableSet
  have hΓ_out' : Γ_out ⊆ enclosingCurves (Y1 \ Y2) Y2 :=
    hΓ_out.trans (enclosingCurves_mono hsub_out hY2U)
  have hΓ_in' : Γ_in ⊆ enclosingCurves (Y1 \ Y2) Y2 :=
    hΓ_in.trans (enclosingCurves_mono hsub_in Subset.rfl)
  exact grotzsch_add hsub_out hsub_in hmeas_in hdisj hΓ_out' hΓ_in'

/-- **Concrete positive modulus lower bound from round-annulus containment**:
whenever `0 < r < R_out`, `Y_{k+1} ⊆ closedBall 0 r`, and `ball 0 R_out ⊆ Y_k`,
the `k`-th Yoccoz principal annulus has strictly positive enclosing-curve modulus
at least `stdModulus r R_out = (1 / (2 * π)) * log (R_out / r) > 0`. -/
public theorem pos_curveModulus_yoccozPrincipalAnnulus_of_ball_containment
    {c : ℂ} {angles : Finset ℂ} {R : ℝ} {d₀ k : ℕ} {r R_out : ℝ}
    (hr : 0 < r) (hR : r < R_out)
    (hK : yoccozPrincipalPiece c angles R d₀ (k + 1) ⊆ closedBall (0 : ℂ) r)
    (hU : ball (0 : ℂ) R_out ⊆ yoccozPrincipalPiece c angles R d₀ k) :
    0 < ENNReal.ofReal (stdModulus r R_out) ∧
    ENNReal.ofReal (stdModulus r R_out) ≤
      curveModulus (yoccozPrincipalAnnulus c angles R d₀ k)
        (enclosingCurves (yoccozPrincipalAnnulus c angles R d₀ k)
          (yoccozPrincipalPiece c angles R d₀ (k + 1))) := by
  have hpos : 0 < stdModulus r R_out := by
    unfold stdModulus
    rw [roundModulus_of_le hr hR.le]
    exact div_pos (Real.log_pos ((one_lt_div hr).mpr hR)) (by positivity)
  refine ⟨ENNReal.ofReal_pos.mpr hpos, ?_⟩
  exact stdModulus_le_curveModulus_enclosing hr hR hK hU

/-! ### 5. Infinite-index, post-non-central, and outer-subannulus reductions of `hjump` -/

/-- **General infinite-index modulus shrinkage**:
if ANY infinite set `S : Set ℕ` of principal-nest levels has uniform positive
enclosing-curve modulus `m₀ > 0`, then `⋂ k, closure (principalPiece k) = {x₀}`.
This removes the requirement that the jump occur specifically at the non-central index `k`
rather than at the post-non-central index `k + 1` (or any other infinite subsequence). -/
public theorem iInter_closure_principalPiece_eq_singleton_of_infinite_jump
    {f : ℂ → ℂ} {U₀ Γ_cut : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    (hf : Continuous f) (hU₀ : IsOpen U₀) (hΓ_cl : IsClosed Γ_cut)
    (hvol0 : volume (principalPiece f U₀ Γ_cut d₀ x₀ 0) ≠ ⊤)
    (hx₀ : ∀ k, x₀ ∈ principalPiece f U₀ Γ_cut d₀ x₀ k)
    {S : Set ℕ} (hS : S.Infinite)
    (Γk : ℕ → Set (ℝ → ℂ))
    (hΓk : ∀ k, Γk k ⊆ enclosingCurves
      (principalAnnulus f U₀ Γ_cut d₀ x₀ k)
      (principalPiece f U₀ Γ_cut d₀ x₀ (k + 1)))
    {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hjump : ∀ k ∈ S,
      ENNReal.ofReal m₀ ≤ curveModulus (principalAnnulus f U₀ Γ_cut d₀ x₀ k) (Γk k)) :
    (⋂ k : ℕ, closure (principalPiece f U₀ Γ_cut d₀ x₀ k)) = {x₀} := by
  classical
  let Γn : ℕ → Set (ℝ → ℂ) := fun n ↦
    enclosingCurves
      (principalPiece f U₀ Γ_cut d₀ x₀ 0 \ principalPiece f U₀ Γ_cut d₀ x₀ n)
      (principalPiece f U₀ Γ_cut d₀ x₀ n)
  have hsub_Γ : ∀ n, ∀ k < n, Γk k ⊆ Γn n := by
    intro n k hkn
    refine (hΓk k).trans (enclosingCurves_mono ?_ ?_)
    · exact sdiff_subset_sdiff
        (principalPiece_antitone f U₀ Γ_cut d₀ x₀ (Nat.zero_le k))
        (principalPiece_antitone f U₀ Γ_cut d₀ x₀ (Nat.succ_le_of_lt hkn))
    · exact principalPiece_antitone f U₀ Γ_cut d₀ x₀ (Nat.succ_le_of_lt hkn)
  let cnt : ℕ → ℕ := fun n ↦ ((Finset.range n).filter (· ∈ S)).card
  have hcnt_tendsto : Tendsto cnt atTop atTop := by
    have hstep : ∀ M : ℕ, ∃ n : ℕ, M ≤ cnt n := by
      intro M
      induction M with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ m ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨k, hkS, hkn⟩ := hS.exists_gt n
        refine ⟨k + 1, ?_⟩
        have hsub : (Finset.range n).filter (· ∈ S) ⊂ (Finset.range (k + 1)).filter (· ∈ S) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkS⟩,
              fun h ↦ by have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega⟩
          · intro x hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hx1) (by omega)), hx2⟩
        have hlt := Finset.card_lt_card hsub
        dsimp only [cnt] at hn ⊢
        omega
    refine tendsto_atTop_atTop.mpr fun M ↦ ?_
    obtain ⟨n, hn⟩ := hstep M
    refine ⟨n, fun m hm ↦ le_trans hn (Finset.card_le_card fun x hx ↦ ?_)⟩
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx1) hm), hx2⟩
  have hlower : ∀ n : ℕ,
      ENNReal.ofReal (m₀ * (cnt n : ℝ)) ≤
        curveModulus
          (principalPiece f U₀ Γ_cut d₀ x₀ 0 \ principalPiece f U₀ Γ_cut d₀ x₀ n) (Γn n) := by
    intro n
    have hsum := grotzsch_principalNest_sum (d₀ := d₀) (x₀ := x₀) hf hU₀ hΓ_cl n (Γn n) Γk (hsub_Γ n)
    have h1 : ENNReal.ofReal (m₀ * (cnt n : ℝ)) =
        ∑ _k ∈ (Finset.range n).filter (· ∈ S), ENNReal.ofReal m₀ := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul hm₀.le,
        ENNReal.ofReal_natCast, mul_comm]
    have h2 : ∑ _k ∈ (Finset.range n).filter (· ∈ S), ENNReal.ofReal m₀ ≤
        ∑ k ∈ (Finset.range n).filter (· ∈ S),
          curveModulus (principalAnnulus f U₀ Γ_cut d₀ x₀ k) (Γk k) :=
      Finset.sum_le_sum fun k hk ↦ hjump k (Finset.mem_filter.mp hk).2
    have h3 : ∑ k ∈ (Finset.range n).filter (· ∈ S),
          curveModulus (principalAnnulus f U₀ Γ_cut d₀ x₀ k) (Γk k) ≤
        ∑ k ∈ Finset.range n,
          curveModulus (principalAnnulus f U₀ Γ_cut d₀ x₀ k) (Γk k) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact (h1 ▸ h2).trans (h3.trans hsum)
  have hmod : Tendsto (fun n ↦ curveModulus
      (principalPiece f U₀ Γ_cut d₀ x₀ 0 \ principalPiece f U₀ Γ_cut d₀ x₀ n) (Γn n))
      atTop (𝓝 ⊤) := by
    have hreal : Tendsto (fun n ↦ m₀ * (cnt n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hm₀ (tendsto_natCast_atTop_atTop.comp hcnt_tendsto)
    exact tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_atTop.comp hreal)
      (Eventually.of_forall hlower)
  exact iInter_closure_eq_singleton_of_tendsto_curveModulus hvol0
    (mem_iInter.mpr fun k ↦ subset_closure (hx₀ k)) (fun _ ↦ Subset.rfl) hmod

/-- **Post-non-central shrinkage & zero area for the Yoccoz principal nest**:
if there are infinitely many non-central returns `k` and each **post-non-central**
annulus `A_{k+1} = Y_{k+1} \ Y_{k+2}` has enclosing-curve modulus at least `m₀ > 0`,
then `⋂ k, closure (Y_k) = {0}` and `volume (⋂ k, Y_k) = 0`. -/
public theorem iInter_closure_yoccozPrincipalPiece_eq_singleton_of_post_noncentral
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    {R : ℝ} {d₀ : ℕ}
    (h0 : ∀ k, (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ k)
    (hnc : ∀ N, ∃ k ≥ N,
      ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k)
    (Γk : ℕ → Set (ℝ → ℂ))
    (hΓk : ∀ k, Γk k ⊆ enclosingCurves
      (yoccozPrincipalAnnulus c angles R d₀ k)
      (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hjump : ∀ k,
      ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k →
      ENNReal.ofReal m₀ ≤ curveModulus (yoccozPrincipalAnnulus c angles R d₀ (k + 1)) (Γk (k + 1))) :
    (⋂ k : ℕ, closure (yoccozPrincipalPiece c angles R d₀ k)) = {0} := by
  let S : Set ℕ := {j | ∃ k, j = k + 1 ∧
    ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k}
  have hS : S.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨k, hkN, hknc⟩ := hnc N
    exact ⟨k + 1, ⟨k, rfl, hknc⟩, by omega⟩
  refine iInter_closure_principalPiece_eq_singleton_of_infinite_jump
    (continuous_quad c) (isOpen_equipotentialDomain c R) (isClosed_yoccozBarrier h hang R)
    (volume_yoccozPrincipalPiece_ne_top c angles R d₀ 0) h0 hS Γk hΓk hm₀ ?_
  rintro j ⟨k, rfl, hknc⟩
  exact hjump k hknc

public theorem volume_iInter_yoccozPrincipalPiece_eq_zero_of_post_noncentral_modulus
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    {R : ℝ} {d₀ : ℕ}
    (h0 : ∀ k, (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ k)
    (hnc : ∀ N, ∃ k ≥ N,
      ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k)
    (Γk : ℕ → Set (ℝ → ℂ))
    (hΓk : ∀ k, Γk k ⊆ enclosingCurves
      (yoccozPrincipalAnnulus c angles R d₀ k)
      (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hjump : ∀ k,
      ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k →
      ENNReal.ofReal m₀ ≤ curveModulus (yoccozPrincipalAnnulus c angles R d₀ (k + 1)) (Γk (k + 1))) :
    volume (⋂ k : ℕ, yoccozPrincipalPiece c angles R d₀ k) = 0 := by
  have hsing := iInter_closure_yoccozPrincipalPiece_eq_singleton_of_post_noncentral
    h hang h0 hnc Γk hΓk hm₀ hjump
  have hsub : (⋂ k : ℕ, yoccozPrincipalPiece c angles R d₀ k) ⊆ {0} := by
    rw [← hsing]
    exact iInter_mono fun _ ↦ subset_closure
  exact measure_mono_null hsub (measure_singleton 0)

/-- **Outer-subannulus reduction of `hjump`**:
combining `grotzsch_yoccozPrincipalAnnulus_split` with
`volume_iInter_yoccozPrincipalPiece_eq_zero_of_post_noncentral_modulus`, it suffices
for each non-central return `k` that the **outer subannulus** `Y_{k+1} \ U_k`
(where `U_k = P_{d_k + r_{k+1}}(0)`) has enclosing-curve modulus at least `m₀ > 0`. -/
public theorem volume_iInter_yoccozPrincipalPiece_eq_zero_of_outer_subannulus_modulus
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    {R : ℝ} {d₀ : ℕ}
    (h0 : ∀ k, (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ k)
    (hrec : ∀ k, (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k))
    (hnc : ∀ N, ∃ k ≥ N,
      ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k)
    {m₀ : ℝ} (hm₀ : 0 < m₀)
    (houter : ∀ k,
      ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k →
      ENNReal.ofReal m₀ ≤
        curveModulus
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
          (enclosingCurves
            (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
            (yoccozPrincipalSubpiece c angles R d₀ k))) :
    volume (⋂ k : ℕ, yoccozPrincipalPiece c angles R d₀ k) = 0 := by
  refine volume_iInter_yoccozPrincipalPiece_eq_zero_of_post_noncentral_modulus
    h hang h0 hnc
    (fun k ↦ enclosingCurves (yoccozPrincipalAnnulus c angles R d₀ k)
      (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    (fun _ ↦ Subset.rfl) hm₀ ?_
  intro k hknc
  have hsplit := grotzsch_yoccozPrincipalAnnulus_split h hang R d₀ k (hrec (k + 1))
    (Γ_out := enclosingCurves
      (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
      (yoccozPrincipalSubpiece c angles R d₀ k))
    (Γ_in := ∅) Subset.rfl (empty_subset _)
  exact (houter k hknc).trans (le_self_add.trans hsplit)


/-- **Two-term principal-nest modulus recurrence**:
combining `grotzsch_yoccozPrincipalAnnulus_split` with
`curveModulus_iter_quad_le_two_mul_of_double_lift` and
`zero_not_mem_iter_yoccozPrincipalSubpiece` on the inner subannulus `I_k = U_k \ Y_{k+2}`:
`2 * mod(Y_{k+1} \ U_k) + mod((quad c)^[r_{k+1}] '' (U_k \ Y_{k+2})) ≤ 2 * mod(A_{k+1})`. -/
public theorem two_mul_outer_add_image_inner_le_two_mul_succ
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    {R : ℝ} {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (h0_succ2 : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 2))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    {Γ_out Γ' Γ'' : Set (ℝ → ℂ)}
    (hΓ_out : Γ_out ⊆ enclosingCurves
      (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
      (yoccozPrincipalSubpiece c angles R d₀ k))
    (hinj : InjOn ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1) - 1])
      (quad c '' (yoccozPrincipalSubpiece c angles R d₀ k \
        yoccozPrincipalPiece c angles R d₀ (k + 2))))
    (hlift1 : ∀ γ'' ∈ Γ'', ∃ γ' ∈ Γ',
      (∀ t ∈ Icc (0 : ℝ) 1, γ' t ∈ quad c '' (yoccozPrincipalSubpiece c angles R d₀ k \
        yoccozPrincipalPiece c angles R d₀ (k + 2))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1) - 1] (γ' t) = γ'' t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt γ''
          (deriv ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1) - 1]) (γ' t) *
            deriv γ' t) t))
    (hlift2 : ∀ γ' ∈ Γ', ∃ γ ∈ enclosingCurves
        (yoccozPrincipalSubpiece c angles R d₀ k \ yoccozPrincipalPiece c angles R d₀ (k + 2))
        (yoccozPrincipalPiece c angles R d₀ (k + 2)),
      Measurable γ ∧ Measurable (deriv γ) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        γ (t / 2) ∈ (yoccozPrincipalSubpiece c angles R d₀ k \
          yoccozPrincipalPiece c angles R d₀ (k + 2)) ∧
        γ (t / 2 + 1 / 2) = -γ (t / 2) ∧
        γ (t / 2 + 1 / 2) ∈ (yoccozPrincipalSubpiece c angles R d₀ k \
          yoccozPrincipalPiece c angles R d₀ (k + 2))) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, quad c (γ (t / 2)) = γ' t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        ‖deriv γ' t‖ = ‖2 * γ (t / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2)‖) ∧
        ‖deriv γ' t‖ = ‖2 * γ (t / 2 + 1 / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2 + 1 / 2)‖))) :
    2 * curveModulus
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
        Γ_out +
      curveModulus
        ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)] ''
          (yoccozPrincipalSubpiece c angles R d₀ k \ yoccozPrincipalPiece c angles R d₀ (k + 2)))
        Γ'' ≤
    2 * curveModulus (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
      (enclosingCurves (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
        (yoccozPrincipalPiece c angles R d₀ (k + 2))) := by
  set I := yoccozPrincipalSubpiece c angles R d₀ k \ yoccozPrincipalPiece c angles R d₀ (k + 2)
  have hI_meas : MeasurableSet I :=
    (isOpen_yoccozPrincipalSubpiece h hang R d₀ k).measurableSet.diff
      (isOpen_yoccozPrincipalPiece h hang R d₀ (k + 2)).measurableSet
  have hI0 : (0 : ℂ) ∉ I := fun h0 ↦ h0.2 h0_succ2
  have hr_pos : 1 ≤ yoccozPrincipalReturnTime c angles R d₀ (k + 1) :=
    returnTime_pos hrec_succ
  have hpull : curveModulus ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)] '' I) Γ'' ≤
      2 * curveModulus I (enclosingCurves I (yoccozPrincipalPiece c angles R d₀ (k + 2))) :=
    curveModulus_iter_quad_le_two_mul_of_double_lift hr_pos hI_meas hI0
      (fun j hj1 hjr z hz ↦ zero_not_mem_iter_yoccozPrincipalSubpiece hcut hrec_succ hj1 hjr hz.1)
      hinj hlift1 hlift2
  have hsplit := grotzsch_yoccozPrincipalAnnulus_split h hang R d₀ k hrec_succ hΓ_out Subset.rfl
  calc 2 * curveModulus
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
          Γ_out +
        curveModulus ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)] '' I) Γ''
      ≤ 2 * curveModulus
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
          Γ_out +
        2 * curveModulus I (enclosingCurves I (yoccozPrincipalPiece c angles R d₀ (k + 2))) :=
        add_le_add_right hpull _
    _ = 2 * (curveModulus
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
          Γ_out +
        curveModulus I (enclosingCurves I (yoccozPrincipalPiece c angles R d₀ (k + 2)))) := by
        rw [mul_add]
    _ ≤ 2 * curveModulus (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
          (enclosingCurves (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
            (yoccozPrincipalPiece c angles R d₀ (k + 2))) :=
        mul_le_mul_right hsplit 2

end
end MandelbrotArea.Periods.Parapuzzle
