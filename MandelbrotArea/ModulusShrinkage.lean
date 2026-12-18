module

public import MandelbrotArea.BranchedModulus
public import MandelbrotArea.Parapuzzle
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Enclosing-curve modulus shrinkage, trivial fibers, and pullback modulus lower bounds

Removes standing hypotheses from `BranchedModulus.lean` and `Parapuzzle.lean` for
`goal:4f6cde68` (Avila–Moreira Theorem B.1), and adds unconditional annulus modulus lower bounds:

1. **Hahn–Banach convex-hull enclosure** (`boundedComponent_subset_closure_convexHull`):
   every point whose connected component in `Sᶜ` is bounded lies in `closure (convexHull ℝ S)`.
2. **Closed-curve length–diameter inequality** (`two_mul_dist_le_lineLen_of_closed`,
   `two_mul_dist_le_lineLen_of_enclosing`):
   every closed `C¹` curve `γ` enclosing `K` satisfies
   `ENNReal.ofReal (2 * dist x y) ≤ lineLen (fun _ ↦ 1) γ` for all `x, y ∈ closure K`.
3. **Unconditional modulus-to-diameter, modulus-to-area, and trivial-fiber theorems**
   (`four_mul_dist_sq_mul_curveModulus_le_volume`,
    `four_mul_diam_sq_mul_curveModulus_le_volume`,
    `volume_mul_curveModulus_le_pi_div_four_mul_volume`,
    `iInter_closure_eq_singleton_of_tendsto_curveModulus`,
    `volume_iInter_eq_zero_of_tendsto_curveModulus`):
   modulus divergence on enclosing curves inside a finite-volume domain unconditionally
   forces `⋂ n, closure (P n) = {x₀}`, `diam (P n) → 0`, and `volume (⋂ n, P n) = 0`.
4. **Discharging `hbound` in `BranchedModulus.lean`**
   (`iInter_closure_yoccozPrincipalPiece_eq_singleton_of_noncentral`,
    `volume_iInter_yoccozPrincipalPiece_eq_zero_of_noncentral_modulus`):
   infinitely many non-central returns with uniform positive enclosing-curve modulus jump
   `m₀ > 0` unconditionally imply BOTH trivial critical fiber `{0}` and zero area, with
   no exponential volume-decay hypothesis `hbound`.
5. **Discharging `hX_triv` in `Parapuzzle.lean`**
   (`parapuzzle_fiber_eq_singleton_of_tendsto_curveModulus`,
    `toParapuzzleChain_of_tendsto_curveModulus`,
    `volume_eq_zero_of_parapuzzle_modulus_and_density`):
   divergent enclosing-curve modulus on concrete parapuzzle annuli discharges the trivial
   fiber hypothesis `hX_triv` of `Parapuzzle.toParapuzzleChain`.
6. **Unconditional round-annulus containment lower bound**
   (`stdModulus_le_curveModulus_enclosing`):
   if `K ⊆ closedBall z r` and `ball z R ⊆ U` (`0 < r < R`), then
   `ENNReal.ofReal (stdModulus r R) ≤ curveModulus (U \ K) (enclosingCurves (U \ K) K)`.
7. **Sharp degree-`d` holomorphic pullback lower bound**
   (`curveModulus_le_deg_mul_of_holomorphic_pullback`):
   if `f` is holomorphic on `A` and partitioned into `d ≥ 1` pairwise disjoint measurable
   injective branches, then `curveModulus (f '' A) Γ' ≤ d * curveModulus A Γ` whenever
   every `γ' ∈ Γ'` admits a pushforward-length-dominating lift `γ ∈ Γ`.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Renorm Renorm.Julia

/-! ### 1. Hahn–Banach convex-hull enclosure -/

/-- Every point whose connected component in `Sᶜ` is bounded lies in `closure (convexHull ℝ S)`. -/
public theorem boundedComponent_subset_closure_convexHull {S : Set ℂ} {z : ℂ}
    (hbdd : Bornology.IsBounded (connectedComponentIn Sᶜ z)) :
    z ∈ closure (convexHull ℝ S) := by
  by_contra hz
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hcc : connectedComponentIn (∅ : Set ℂ)ᶜ z = univ := by
      rw [compl_empty]
      exact eq_univ_of_univ_subset
        (isPreconnected_univ.subset_connectedComponentIn (mem_univ z) Subset.rfl)
    rw [hcc] at hbdd
    obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
    have hmem : ((max C 0 + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) C := hC (mem_univ _)
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at hmem
    linarith [le_max_left C 0]
  · have hconv : Convex ℝ (closure (convexHull ℝ S)) := (convex_convexHull ℝ S).closure
    obtain ⟨f, u, hfz, hfu⟩ := geometric_hahn_banach_point_closed hconv isClosed_closure hz
    let H : Set ℂ := {w | f w < u}
    have hzH : z ∈ H := hfz
    have hH_sub : H ⊆ Sᶜ := by
      intro w hw hwS
      have hmem : w ∈ closure (convexHull ℝ S) := subset_closure (subset_convexHull ℝ S hwS)
      exact lt_asymm hw (hfu w hmem)
    have hH_conv : Convex ℝ H := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      change f (a • w₁ + b • w₂) < u
      have hw₁' : f w₁ < u := hw₁
      have hw₂' : f w₂ < u := hw₂
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1; simpa using hw₂'
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * f w₁ < a * u := mul_lt_mul_of_pos_left hw₁' ha_pos
        have h2 : b * f w₂ ≤ b * u := mul_le_mul_of_nonneg_left hw₂'.le hb
        have hu : a * u + b * u = u := by linear_combination u * hab
        linarith
    have hH_cc : H ⊆ connectedComponentIn Sᶜ z :=
      hH_conv.isPreconnected.subset_connectedComponentIn hzH hH_sub
    have hfx₀ : u < f x₀ := hfu x₀ (subset_closure (subset_convexHull ℝ S hx₀))
    set v : ℂ := x₀ - z
    have hfv : 0 < f v := by
      change 0 < f (x₀ - z)
      rw [map_sub]
      linarith
    have hv0 : v ≠ 0 := by
      intro hv
      rw [hv, map_zero] at hfv
      exact lt_irrefl 0 hfv
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    obtain ⟨C, hC⟩ := hbdd.subset_closedBall z
    let t : ℝ := (max C 0 + 1) / ‖v‖
    have ht : 0 ≤ t := by positivity
    have hmemH : z - t • v ∈ H := by
      change f (z - t • v) < u
      rw [map_sub, map_smul, smul_eq_mul]
      nlinarith
    have hdist : dist (z - t • v) z ≤ C := by
      have := hC (hH_cc hmemH)
      rwa [mem_closedBall] at this
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht,
      div_mul_cancel₀ _ hnv.ne'] at hdist
    linarith [le_max_left C 0]

/-- Every pair of points in `closure (convexHull ℝ S)` (`S` bounded) has distance at most `diam S`. -/
public lemma dist_le_diam_of_mem_closure_convexHull {S : Set ℂ} (hS : Bornology.IsBounded S)
    {x y : ℂ} (hx : x ∈ closure (convexHull ℝ S)) (hy : y ∈ closure (convexHull ℝ S)) :
    dist x y ≤ diam S := by
  have h1 : ∀ s ∈ S, closure (convexHull ℝ S) ⊆ closedBall s (diam S) := fun s hs ↦
    closure_minimal (convexHull_min (fun t ht ↦ by
      rw [mem_closedBall]
      exact dist_le_diam_of_mem hS ht hs) (convex_closedBall s (diam S))) isClosed_closedBall
  have h2 : S ⊆ closedBall x (diam S) := fun s hs ↦ by
    have := h1 s hs hx
    rwa [mem_closedBall, dist_comm] at this
  have h3 : closure (convexHull ℝ S) ⊆ closedBall x (diam S) :=
    closure_minimal (convexHull_min h2 (convex_closedBall x (diam S))) isClosed_closedBall
  have := h3 hy
  rwa [mem_closedBall, dist_comm] at this

/-! ### 2. Closed-curve length–diameter inequality -/

private lemma ofReal_dist_le_lintegral_deriv {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hdiff : ∀ t ∈ Icc a b, HasDerivAt γ (deriv γ t) t)
    (hcont : ContinuousOn (deriv γ) (Icc a b)) :
    ENNReal.ofReal ‖γ b - γ a‖ ≤ ∫⁻ t in Icc a b, ENNReal.ofReal ‖deriv γ t‖ := by
  have hint : IntervalIntegrable (deriv γ) volume a b :=
    (hcont.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hftc : ∫ t in a..b, deriv γ t = γ b - γ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hdiff t (by rwa [uIcc_of_le hab] at ht)) hint
  have hnorm : ‖γ b - γ a‖ ≤ ∫ t in a..b, ‖deriv γ t‖ := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  have hint_norm : IntegrableOn (fun t ↦ ‖deriv γ t‖) (Ioc a b) volume :=
    (hcont.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hofReal : ENNReal.ofReal (∫ t in a..b, ‖deriv γ t‖) =
      ∫⁻ t in Icc a b, ENNReal.ofReal ‖deriv γ t‖ := by
    rw [intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal hint_norm (Eventually.of_forall fun _ ↦ norm_nonneg _),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  calc ENNReal.ofReal ‖γ b - γ a‖
      ≤ ENNReal.ofReal (∫ t in a..b, ‖deriv γ t‖) := ENNReal.ofReal_le_ofReal hnorm
    _ = ∫⁻ t in Icc a b, ENNReal.ofReal ‖deriv γ t‖ := hofReal

/-- **Closed-curve length–diameter inequality**: for any closed `C¹` curve `γ : ℝ → ℂ`
(`γ 0 = γ 1`), every pair of points `γ t₁, γ t₂` (`t₁, t₂ ∈ [0, 1]`) satisfies
`ENNReal.ofReal (2 * dist (γ t₁) (γ t₂)) ≤ lineLen (fun _ ↦ 1) γ`. -/
public theorem two_mul_dist_le_lineLen_of_closed {γ : ℝ → ℂ}
    (hclosed : γ 0 = γ 1)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (deriv γ t) t)
    (hcont : ContinuousOn (deriv γ) (Icc (0 : ℝ) 1))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (2 * dist (γ t₁) (γ t₂)) ≤ lineLen (fun _ ↦ 1) γ := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [dist_comm]
    exact this ht₂ ht₁ (le_of_not_ge hle)
  have h0t₁ : (0 : ℝ) ≤ t₁ := ht₁.1
  have ht₂1 : t₂ ≤ 1 := ht₂.2
  have hsub1 : Icc 0 t₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht₁.2
  have hsub2 : Icc t₁ t₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht₁.1 ht₂.2
  have hsub3 : Icc t₂ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ht₂.1
  have harc1 : ENNReal.ofReal ‖γ t₂ - γ t₁‖ ≤ ∫⁻ t in Icc t₁ t₂, ENNReal.ofReal ‖deriv γ t‖ :=
    ofReal_dist_le_lintegral_deriv hle (fun t ht ↦ hdiff t (hsub2 ht)) (hcont.mono hsub2)
  have harc0 : ENNReal.ofReal ‖γ t₁ - γ 0‖ ≤ ∫⁻ t in Icc 0 t₁, ENNReal.ofReal ‖deriv γ t‖ :=
    ofReal_dist_le_lintegral_deriv h0t₁ (fun t ht ↦ hdiff t (hsub1 ht)) (hcont.mono hsub1)
  have harc2 : ENNReal.ofReal ‖γ 1 - γ t₂‖ ≤ ∫⁻ t in Icc t₂ 1, ENNReal.ofReal ‖deriv γ t‖ :=
    ofReal_dist_le_lintegral_deriv ht₂1 (fun t ht ↦ hdiff t (hsub3 ht)) (hcont.mono hsub3)
  have htri : ‖γ t₂ - γ t₁‖ ≤ ‖γ t₁ - γ 0‖ + ‖γ 1 - γ t₂‖ := by
    have hEq : γ t₂ - γ t₁ = -(γ t₁ - γ 0) - (γ 1 - γ t₂) := by
      rw [hclosed]; ring
    calc ‖γ t₂ - γ t₁‖
        = ‖-(γ t₁ - γ 0) + -(γ 1 - γ t₂)‖ := by rw [hEq, sub_eq_add_neg]
      _ ≤ ‖-(γ t₁ - γ 0)‖ + ‖-(γ 1 - γ t₂)‖ := norm_add_le _ _
      _ = ‖γ t₁ - γ 0‖ + ‖γ 1 - γ t₂‖ := by rw [norm_neg, norm_neg]
  have hsum_int :
      (∫⁻ t in Icc 0 t₁, ENNReal.ofReal ‖deriv γ t‖) +
      (∫⁻ t in Icc t₁ t₂, ENNReal.ofReal ‖deriv γ t‖) +
      (∫⁻ t in Icc t₂ 1, ENNReal.ofReal ‖deriv γ t‖) =
      lineLen (fun _ ↦ 1) γ := by
    unfold lineLen
    simp only [one_mul]
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← Measure.restrict_congr_set (s := Ioc t₁ t₂) (t := Icc t₁ t₂) Ioc_ae_eq_Icc,
      ← Measure.restrict_congr_set (s := Ioc t₂ 1) (t := Icc t₂ 1) Ioc_ae_eq_Icc,
      ← Measure.restrict_congr_set (s := Ioc (0 : ℝ) 1) (t := Icc (0 : ℝ) 1) Ioc_ae_eq_Icc]
    have hdisj12 : Disjoint (Ioc 0 t₁) (Ioc t₁ t₂) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1.2 hx2.1
    have hdisj123 : Disjoint (Ioc 0 t₁ ∪ Ioc t₁ t₂) (Ioc t₂ 1) := by
      rw [Set.disjoint_union_left]
      exact ⟨Set.disjoint_left.mpr fun x hx1 hx3 ↦ not_lt.mpr (hx1.2.trans hle) hx3.1,
        Set.disjoint_left.mpr fun x hx2 hx3 ↦ not_lt.mpr hx2.2 hx3.1⟩
    rw [← lintegral_union measurableSet_Ioc hdisj12,
      ← lintegral_union measurableSet_Ioc hdisj123,
      Ioc_union_Ioc_eq_Ioc h0t₁ hle, Ioc_union_Ioc_eq_Ioc (h0t₁.trans hle) ht₂1]
  calc ENNReal.ofReal (2 * dist (γ t₁) (γ t₂))
      = ENNReal.ofReal (‖γ t₂ - γ t₁‖ + ‖γ t₂ - γ t₁‖) := by
        rw [dist_comm, Complex.dist_eq, two_mul]
    _ = ENNReal.ofReal ‖γ t₂ - γ t₁‖ + ENNReal.ofReal ‖γ t₂ - γ t₁‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ ENNReal.ofReal ‖γ t₂ - γ t₁‖ + ENNReal.ofReal (‖γ t₁ - γ 0‖ + ‖γ 1 - γ t₂‖) := by
        gcongr
    _ = ENNReal.ofReal ‖γ t₁ - γ 0‖ + ENNReal.ofReal ‖γ t₂ - γ t₁‖ +
          ENNReal.ofReal ‖γ 1 - γ t₂‖ := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]; ring
    _ ≤ (∫⁻ t in Icc 0 t₁, ENNReal.ofReal ‖deriv γ t‖) +
        (∫⁻ t in Icc t₁ t₂, ENNReal.ofReal ‖deriv γ t‖) +
        (∫⁻ t in Icc t₂ 1, ENNReal.ofReal ‖deriv γ t‖) := by
        gcongr
    _ = lineLen (fun _ ↦ 1) γ := hsum_int

/-! ### 3. Enclosing curves and unconditional modulus-to-diameter/area shrinkage -/

/-- A closed `C¹` curve `γ` in `A` that encloses `K` in `closure (convexHull ℝ (γ '' [0, 1]))`. -/
public structure EnclosingCurve (A K : Set ℂ) (γ : ℝ → ℂ) : Prop where
  maps_to : γ '' Icc (0 : ℝ) 1 ⊆ A
  closed : γ 0 = γ 1
  hasDeriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (deriv γ t) t
  contDeriv : ContinuousOn (deriv γ) (Icc (0 : ℝ) 1)
  encloses : K ⊆ closure (convexHull ℝ (γ '' Icc (0 : ℝ) 1))

/-- The canonical family of closed `C¹` curves in `A` enclosing `K`. -/
@[expose] public def enclosingCurves (A K : Set ℂ) : Set (ℝ → ℂ) :=
  {γ | EnclosingCurve A K γ}

public lemma enclosingCurves_mono {A₁ A₂ K₁ K₂ : Set ℂ} (hA : A₁ ⊆ A₂) (hK : K₂ ⊆ K₁) :
    enclosingCurves A₁ K₁ ⊆ enclosingCurves A₂ K₂ := fun _ hγ ↦
  ⟨hγ.maps_to.trans hA, hγ.closed, hγ.hasDeriv, hγ.contDeriv, hK.trans hγ.encloses⟩

/-- Any closed `C¹` curve `γ` in `A` that separates every point of `K` from `∞`
(i.e. every `x ∈ K` has a bounded connected component in `(γ '' [0, 1])ᶜ`) belongs to
`enclosingCurves A K`. -/
public theorem enclosingCurve_of_separates_infty {A K : Set ℂ} {γ : ℝ → ℂ}
    (hmaps : γ '' Icc (0 : ℝ) 1 ⊆ A)
    (hclosed : γ 0 = γ 1)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (deriv γ t) t)
    (hcont : ContinuousOn (deriv γ) (Icc (0 : ℝ) 1))
    (hsep : ∀ x ∈ K, Bornology.IsBounded (connectedComponentIn (γ '' Icc (0 : ℝ) 1)ᶜ x)) :
    EnclosingCurve A K γ where
  maps_to := hmaps
  closed := hclosed
  hasDeriv := hdiff
  contDeriv := hcont
  encloses x hx := boundedComponent_subset_closure_convexHull (hsep x hx)

/-- An enclosing curve of `K` automatically encloses `closure K`. -/
public lemma EnclosingCurve.encloses_closure {A K : Set ℂ} {γ : ℝ → ℂ}
    (hγ : EnclosingCurve A K γ) :
    closure K ⊆ closure (convexHull ℝ (γ '' Icc (0 : ℝ) 1)) :=
  closure_minimal hγ.encloses isClosed_closure

/-- Every curve `γ ∈ enclosingCurves A K` has Euclidean length at least `2 * dist x y`
for all `x, y ∈ closure K`. -/
public theorem two_mul_dist_le_lineLen_of_enclosing {A K : Set ℂ} {γ : ℝ → ℂ}
    (hγ : EnclosingCurve A K γ) {x y : ℂ} (hx : x ∈ closure K) (hy : y ∈ closure K) :
    ENNReal.ofReal (2 * dist x y) ≤ lineLen (fun _ ↦ 1) γ := by
  by_cases htop : lineLen (fun _ ↦ 1) γ = ⊤
  · rw [htop]; exact le_top
  · have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
      fun t ht ↦ (hγ.hasDeriv t ht).continuousAt.continuousWithinAt
    have hcomp : IsCompact (γ '' Icc (0 : ℝ) 1) := isCompact_Icc.image_of_continuousOn hγ_cont
    have hdist : dist x y ≤ diam (γ '' Icc (0 : ℝ) 1) :=
      dist_le_diam_of_mem_closure_convexHull hcomp.isBounded
        (hγ.encloses_closure hx) (hγ.encloses_closure hy)
    set L : ℝ := (lineLen (fun _ ↦ 1) γ).toReal
    have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
    have hL_eq : ENNReal.ofReal L = lineLen (fun _ ↦ 1) γ := ENNReal.ofReal_toReal htop
    have hdiam_le : diam (γ '' Icc (0 : ℝ) 1) ≤ L / 2 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      have hlen := two_mul_dist_le_lineLen_of_closed hγ.closed hγ.hasDeriv hγ.contDeriv ht₁ ht₂
      rw [← hL_eq] at hlen
      have hle := (ENNReal.ofReal_le_ofReal_iff hL_nn).mp hlen
      linarith
    rw [← hL_eq]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Unconditional modulus-to-distance inequality**: for any `Γ ⊆ enclosingCurves (U₀ \ K) K`
and any `x, y ∈ closure K`,
`ENNReal.ofReal ((2 * dist x y) ^ 2) * curveModulus (U₀ \ K) Γ ≤ volume U₀`. -/
public theorem four_mul_dist_sq_mul_curveModulus_le_volume {U₀ K : Set ℂ} {Γ : Set (ℝ → ℂ)}
    (hΓ : Γ ⊆ enclosingCurves (U₀ \ K) K) {x y : ℂ} (hx : x ∈ closure K) (hy : y ∈ closure K) :
    ENNReal.ofReal ((2 * dist x y) ^ 2) * curveModulus (U₀ \ K) Γ ≤ volume U₀ := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hd : 0 < 2 * dist x y := mul_pos two_pos (dist_pos.mpr hxy)
    have h1 : ENNReal.ofReal ((2 * dist x y) ^ 2) * curveModulus (U₀ \ K) Γ ≤ volume (U₀ \ K) :=
      curveModulus_le_volume_div_sq hd fun γ hγ ↦
        two_mul_dist_le_lineLen_of_enclosing (hΓ hγ) hx hy
    exact h1.trans (measure_mono sdiff_subset)

/-- **Unconditional modulus-to-diameter inequality**: for any bounded `K` and
`Γ ⊆ enclosingCurves (U₀ \ K) K`,
`ENNReal.ofReal (4 * diam K ^ 2) * curveModulus (U₀ \ K) Γ ≤ volume U₀`. -/
public theorem four_mul_diam_sq_mul_curveModulus_le_volume {U₀ K : Set ℂ} {Γ : Set (ℝ → ℂ)}
    (hΓ : Γ ⊆ enclosingCurves (U₀ \ K) K) :
    ENNReal.ofReal (4 * diam K ^ 2) * curveModulus (U₀ \ K) Γ ≤ volume U₀ := by
  by_cases hd0 : diam K = 0
  · simp [hd0]
  · have hd_pos : 0 < 2 * diam K := mul_pos two_pos (lt_of_le_of_ne diam_nonneg (Ne.symm hd0))
    have hlen : ∀ γ ∈ Γ, ENNReal.ofReal (2 * diam K) ≤ lineLen (fun _ ↦ 1) γ := by
      intro γ hγ
      by_cases htop : lineLen (fun _ ↦ 1) γ = ⊤
      · rw [htop]; exact le_top
      · set L : ℝ := (lineLen (fun _ ↦ 1) γ).toReal
        have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
        have hL_eq : ENNReal.ofReal L = lineLen (fun _ ↦ 1) γ := ENNReal.ofReal_toReal htop
        have hdiam_le : diam K ≤ L / 2 := by
          refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
          have h := two_mul_dist_le_lineLen_of_enclosing (hΓ hγ)
            (subset_closure hx) (subset_closure hy)
          rw [← hL_eq] at h
          have hle := (ENNReal.ofReal_le_ofReal_iff hL_nn).mp h
          linarith
        rw [← hL_eq]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have h1 : ENNReal.ofReal ((2 * diam K) ^ 2) * curveModulus (U₀ \ K) Γ ≤ volume (U₀ \ K) :=
      curveModulus_le_volume_div_sq hd_pos hlen
    have hsq : (2 * diam K) ^ 2 = 4 * diam K ^ 2 := by ring
    rw [hsq] at h1
    exact h1.trans (measure_mono sdiff_subset)

/-- **Unconditional modulus-to-volume inequality**: for any bounded `K` and
`Γ ⊆ enclosingCurves (U₀ \ K) K`,
`volume K * curveModulus (U₀ \ K) Γ ≤ ENNReal.ofReal (π / 4) * volume U₀`. -/
public theorem volume_mul_curveModulus_le_pi_div_four_mul_volume {U₀ K : Set ℂ} {Γ : Set (ℝ → ℂ)}
    (hΓ : Γ ⊆ enclosingCurves (U₀ \ K) K) (hK : Bornology.IsBounded K) :
    volume K * curveModulus (U₀ \ K) Γ ≤ ENNReal.ofReal (π / 4) * volume U₀ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · have hsub : K ⊆ closedBall x₀ (diam K) := fun y hy ↦ by
      rw [mem_closedBall]
      exact dist_le_diam_of_mem hK hy hx₀
    have hvol : volume K ≤ ENNReal.ofReal (π * diam K ^ 2) := by
      calc volume K ≤ volume (closedBall x₀ (diam K)) := measure_mono hsub
        _ = ENNReal.ofReal (diam K) ^ 2 * ↑NNReal.pi := Complex.volume_closedBall x₀ (diam K)
        _ = ENNReal.ofReal (π * diam K ^ 2) := by
            have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π := by
              rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
            rw [hpi, ← ENNReal.ofReal_pow diam_nonneg, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    have h4 := four_mul_diam_sq_mul_curveModulus_le_volume hΓ
    calc volume K * curveModulus (U₀ \ K) Γ
        ≤ ENNReal.ofReal (π * diam K ^ 2) * curveModulus (U₀ \ K) Γ := by gcongr
      _ = ENNReal.ofReal (π / 4) *
            (ENNReal.ofReal (4 * diam K ^ 2) * curveModulus (U₀ \ K) Γ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
      _ ≤ ENNReal.ofReal (π / 4) * volume U₀ := by gcongr

/-- **Unconditional trivial fibers from modulus divergence**:
for any nested sequence `P : ℕ → Set ℂ` inside a finite-volume set `U₀` with
`x₀ ∈ ⋂ n, closure (P n)`, if `curveModulus (U₀ \ P n) (Γ n) → ⊤` on enclosing curve
families `Γ n ⊆ enclosingCurves (U₀ \ P n) (P n)`, then `⋂ n, closure (P n) = {x₀}`. -/
public theorem iInter_closure_eq_singleton_of_tendsto_curveModulus
    {U₀ : Set ℂ} (hU₀ : volume U₀ ≠ ⊤) {P : ℕ → Set ℂ} {x₀ : ℂ}
    (hx₀ : x₀ ∈ ⋂ n : ℕ, closure (P n))
    {Γ : ℕ → Set (ℝ → ℂ)}
    (hΓ : ∀ n, Γ n ⊆ enclosingCurves (U₀ \ P n) (P n))
    (hmod : Tendsto (fun n ↦ curveModulus (U₀ \ P n) (Γ n)) atTop (𝓝 ⊤)) :
    (⋂ n : ℕ, closure (P n)) = {x₀} := by
  apply Subset.antisymm
  · intro y hy
    rw [mem_singleton_iff]
    by_contra hne
    have hc_pos : 0 < ENNReal.ofReal ((2 * dist y x₀) ^ 2) :=
      ENNReal.ofReal_pos.mpr (sq_pos_of_pos (mul_pos two_pos (dist_pos.mpr hne)))
    have htop : Tendsto (fun n ↦ ENNReal.ofReal ((2 * dist y x₀) ^ 2) *
        curveModulus (U₀ \ P n) (Γ n)) atTop (𝓝 ⊤) := by
      have h := ENNReal.Tendsto.const_mul hmod
        (a := ENNReal.ofReal ((2 * dist y x₀) ^ 2)) (Or.inr ENNReal.ofReal_ne_top)
      rwa [ENNReal.mul_top hc_pos.ne'] at h
    have hle : ∀ n, ENNReal.ofReal ((2 * dist y x₀) ^ 2) *
        curveModulus (U₀ \ P n) (Γ n) ≤ volume U₀ := fun n ↦
      four_mul_dist_sq_mul_curveModulus_le_volume (hΓ n)
        (mem_iInter.mp hy n) (mem_iInter.mp hx₀ n)
    have htop_le : (⊤ : ℝ≥0∞) ≤ volume U₀ := le_of_tendsto htop (Eventually.of_forall hle)
    exact hU₀ (top_unique htop_le)
  · exact singleton_subset_iff.mpr hx₀

/-- **Unconditional zero area from modulus divergence**: under the same hypotheses,
`volume (⋂ n, P n) = 0` (and `volume (⋂ n, closure (P n)) = 0`). -/
public theorem volume_iInter_eq_zero_of_tendsto_curveModulus
    {U₀ : Set ℂ} (hU₀ : volume U₀ ≠ ⊤) {P : ℕ → Set ℂ}
    {Γ : ℕ → Set (ℝ → ℂ)}
    (hΓ : ∀ n, Γ n ⊆ enclosingCurves (U₀ \ P n) (P n))
    (hmod : Tendsto (fun n ↦ curveModulus (U₀ \ P n) (Γ n)) atTop (𝓝 ⊤)) :
    volume (⋂ n : ℕ, P n) = 0 := by
  rcases (⋂ n : ℕ, closure (P n)).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · have hsub : (⋂ n : ℕ, P n) ⊆ ∅ := by
      rw [← hemp]
      exact iInter_mono fun _ ↦ subset_closure
    rw [subset_empty_iff.mp hsub, measure_empty]
  · have hsing := iInter_closure_eq_singleton_of_tendsto_curveModulus hU₀ hx₀ hΓ hmod
    have hsub : (⋂ n : ℕ, P n) ⊆ {x₀} := by
      rw [← hsing]
      exact iInter_mono fun _ ↦ subset_closure
    exact measure_mono_null hsub (measure_singleton x₀)

/-! ### 4. Discharging `hbound` in `BranchedModulus.lean` -/

/-- **Trivial critical fiber for the concrete Yoccoz principal nest (no `hbound` needed)**:
if the critical point `0` has infinitely many non-central returns and each non-central
principal annulus `principalAnnulus k` has enclosing-curve modulus at least `m₀ > 0`,
then `⋂ k, closure (yoccozPrincipalPiece c angles R d₀ k) = {0}`. -/
public theorem iInter_closure_principalPiece_eq_singleton_of_noncentral
    {f : ℂ → ℂ} {U₀ Γ_cut : Set ℂ} {d₀ : ℕ} {x₀ : ℂ}
    (hf : Continuous f) (hU₀ : IsOpen U₀) (hΓ_cl : IsClosed Γ_cut)
    (hvol0 : volume (principalPiece f U₀ Γ_cut d₀ x₀ 0) ≠ ⊤)
    (hx₀ : ∀ k, x₀ ∈ principalPiece f U₀ Γ_cut d₀ x₀ k)
    (hnc : ∀ N, ∃ k ≥ N, ¬IsCentralReturn f U₀ Γ_cut d₀ x₀ k)
    (Γk : ℕ → Set (ℝ → ℂ))
    (hΓk : ∀ k, Γk k ⊆ enclosingCurves
      (principalAnnulus f U₀ Γ_cut d₀ x₀ k)
      (principalPiece f U₀ Γ_cut d₀ x₀ (k + 1)))
    {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hjump : ∀ k, ¬IsCentralReturn f U₀ Γ_cut d₀ x₀ k →
      ENNReal.ofReal m₀ ≤ curveModulus (principalAnnulus f U₀ Γ_cut d₀ x₀ k) (Γk k)) :
    (⋂ k : ℕ, closure (principalPiece f U₀ Γ_cut d₀ x₀ k)) = {x₀} := by
  let Γn : ℕ → Set (ℝ → ℂ) := fun n ↦
    enclosingCurves
      (principalPiece f U₀ Γ_cut d₀ x₀ 0 \ principalPiece f U₀ Γ_cut d₀ x₀ n)
      (principalPiece f U₀ Γ_cut d₀ x₀ n)
  have hsub_Γ : ∀ n, ∀ k < n, Γk k ⊆ Γn n := by
    intro n k hkn
    refine (hΓk k).trans (enclosingCurves_mono ?_ ?_)
    · have hk0 := principalPiece_antitone f U₀ Γ_cut d₀ x₀ (Nat.zero_le k)
      have hnk := principalPiece_antitone f U₀ Γ_cut d₀ x₀ (Nat.succ_le_of_lt hkn)
      exact sdiff_subset_sdiff hk0 hnk
    · exact principalPiece_antitone f U₀ Γ_cut d₀ x₀ (Nat.succ_le_of_lt hkn)
  have hmod : Tendsto (fun n ↦ curveModulus
      (principalPiece f U₀ Γ_cut d₀ x₀ 0 \ principalPiece f U₀ Γ_cut d₀ x₀ n) (Γn n))
      atTop (𝓝 ⊤) := by
    have hcnt : Tendsto (fun n ↦ m₀ * (noncentralCount f U₀ Γ_cut d₀ x₀ n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hm₀
        (tendsto_natCast_atTop_atTop.comp (tendsto_noncentralCount_of_infinitely_many_noncentral hnc))
    have hofReal : Tendsto (fun n ↦ ENNReal.ofReal (m₀ * (noncentralCount f U₀ Γ_cut d₀ x₀ n : ℝ)))
        atTop (𝓝 ⊤) := ENNReal.tendsto_ofReal_atTop.comp hcnt
    exact tendsto_nhds_top_mono hofReal (Eventually.of_forall fun n ↦
      grotzsch_principalNest_linear_of_noncentral hf hU₀ hΓ_cl n (Γn n) Γk
        (hsub_Γ n) hm₀.le (fun k _ hk ↦ hjump k hk))
  exact iInter_closure_eq_singleton_of_tendsto_curveModulus hvol0
    (mem_iInter.mpr fun k ↦ subset_closure (hx₀ k)) (fun _ ↦ Subset.rfl) hmod

/-- **Trivial critical fiber for the concrete Yoccoz principal nest (no `hbound` needed)**:
if the critical point `0` has infinitely many non-central returns and each non-central
principal annulus `principalAnnulus k` has enclosing-curve modulus at least `m₀ > 0`,
then `⋂ k, closure (yoccozPrincipalPiece c angles R d₀ k) = {0}`. -/
public theorem iInter_closure_yoccozPrincipalPiece_eq_singleton_of_noncentral
    {c : ℂ} {angles : Finset ℂ} {R : ℝ} {d₀ : ℕ}
    (hshr : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (h0 : ∀ k, (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ k)
    (hnc : ∀ N, ∃ k ≥ N,
      ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k)
    (Γk : ℕ → Set (ℝ → ℂ))
    (hΓk : ∀ k, Γk k ⊆ enclosingCurves
      (principalAnnulus (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k)
      (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hjump : ∀ k,
      ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k →
      ENNReal.ofReal m₀ ≤ curveModulus
        (principalAnnulus (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k)
        (Γk k)) :
    (⋂ k : ℕ, closure (yoccozPrincipalPiece c angles R d₀ k)) = {0} :=
  iInter_closure_principalPiece_eq_singleton_of_noncentral
    ((continuous_pow 2).add continuous_const)
    (isOpen_equipotentialDomain c R)
    (isClosed_yoccozBarrier hshr hang R)
    (volume_yoccozPrincipalPiece_ne_top c angles R d₀ 0)
    h0 hnc Γk hΓk hm₀ hjump

/-- **Discharging `hbound` in `volume_iInter_yoccozPrincipalPiece_eq_zero_of_noncentral`**:
infinitely many non-central returns with uniform positive enclosing-curve modulus jump `m₀ > 0`
unconditionally force `volume (⋂ k, yoccozPrincipalPiece c angles R d₀ k) = 0`, with no
exponential volume-decay assumption `hbound`. -/
public theorem volume_iInter_yoccozPrincipalPiece_eq_zero_of_noncentral_modulus
    {c : ℂ} {angles : Finset ℂ} {R : ℝ} {d₀ : ℕ}
    (hshr : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (h0 : ∀ k, (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ k)
    (hnc : ∀ N, ∃ k ≥ N,
      ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k)
    (Γk : ℕ → Set (ℝ → ℂ))
    (hΓk : ∀ k, Γk k ⊆ enclosingCurves
      (principalAnnulus (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k)
      (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hjump : ∀ k,
      ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k →
      ENNReal.ofReal m₀ ≤ curveModulus
        (principalAnnulus (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k)
        (Γk k)) :
    volume (⋂ k : ℕ, yoccozPrincipalPiece c angles R d₀ k) = 0 := by
  have hsing := iInter_closure_yoccozPrincipalPiece_eq_singleton_of_noncentral
    hshr hang h0 hnc Γk hΓk hm₀ hjump
  have hsub : (⋂ k : ℕ, yoccozPrincipalPiece c angles R d₀ k) ⊆ {0} := by
    rw [← hsing]
    exact iInter_mono fun _ ↦ subset_closure
  exact measure_mono_null hsub (measure_singleton 0)

/-! ### 5. Discharging `hX_triv` in `Parapuzzle.lean` -/

/-- **Trivial parapuzzle fiber from modulus divergence**:
if `c` lies in every concrete parapuzzle cut domain `paramCutDomain R Γ n` and the
enclosing-curve modulus of `paramEquipotential (R 0) \ parapuzzlePiece R Γ n c` diverges
to `⊤`, then `(⋂ n, closure (parapuzzlePiece R Γ n c)) = {c}`. -/
public theorem parapuzzle_fiber_eq_singleton_of_tendsto_curveModulus
    {R : ℕ → ℝ} {Γ : ℕ → Set ℂ} {c : ℂ}
    (hc_dom : ∀ n, c ∈ paramCutDomain R Γ n)
    {Γc : ℕ → Set (ℝ → ℂ)}
    (hΓc : ∀ n, Γc n ⊆ enclosingCurves
      (paramEquipotential (R 0) \ parapuzzlePiece R Γ n c) (parapuzzlePiece R Γ n c))
    (hmod : Tendsto (fun n ↦ curveModulus
      (paramEquipotential (R 0) \ parapuzzlePiece R Γ n c) (Γc n)) atTop (𝓝 ⊤)) :
    (⋂ n : ℕ, closure (parapuzzlePiece R Γ n c)) = {c} :=
  iInter_closure_eq_singleton_of_tendsto_curveModulus
    (volume_paramEquipotential_ne_top (R 0))
    (mem_iInter.mpr fun n ↦ subset_closure (mem_parapuzzlePiece_self (hc_dom n)))
    hΓc hmod

/-- **Constructing `ParapuzzleChain` without assuming `hX_triv`**:
replaces the trivial-fiber hypothesis of `Parapuzzle.toParapuzzleChain` with divergent
enclosing-curve modulus on concrete parapuzzle annuli. -/
@[expose] public def toParapuzzleChain_of_tendsto_curveModulus
    {R : ℕ → ℝ} {Γ : ℕ → Set ℂ} {X : Set ℂ}
    (hR : Antitone R) (hΓ_closed : ∀ n, IsClosed (Γ n)) (hΓ_mono : Monotone Γ)
    (hX_dom : ∀ n, ∀ c ∈ X, c ∈ paramCutDomain R Γ n)
    (hX_mod : ∀ c ∈ X, ∃ Γc : ℕ → Set (ℝ → ℂ),
      (∀ n, Γc n ⊆ enclosingCurves
        (paramEquipotential (R 0) \ parapuzzlePiece R Γ n c) (parapuzzlePiece R Γ n c)) ∧
      Tendsto (fun n ↦ curveModulus
        (paramEquipotential (R 0) \ parapuzzlePiece R Γ n c) (Γc n)) atTop (𝓝 ⊤)) :
    ParapuzzleChain (paramEquipotential (R 0)) X :=
  toParapuzzleChain hR hΓ_closed hΓ_mono hX_dom fun c hc ↦ by
    obtain ⟨Γc, hΓc, hmod⟩ := hX_mod c hc
    exact parapuzzle_fiber_eq_singleton_of_tendsto_curveModulus (fun n ↦ hX_dom n c hc) hΓc hmod

/-- **Zero area from divergent parapuzzle modulus + uniform density `< 1`**
(discharges `hX_triv` from `volume_eq_zero_of_uniform_parapuzzle_density`). -/
public theorem volume_eq_zero_of_parapuzzle_modulus_and_density
    {R : ℕ → ℝ} {Γ : ℕ → Set ℂ} {X : Set ℂ}
    (hR : Antitone R) (hΓ_closed : ∀ n, IsClosed (Γ n)) (hΓ_mono : Monotone Γ)
    (hX_dom : ∀ n, ∀ c ∈ X, c ∈ paramCutDomain R Γ n)
    (hX_mod : ∀ c ∈ X, ∃ Γc : ℕ → Set (ℝ → ℂ),
      (∀ n, Γc n ⊆ enclosingCurves
        (paramEquipotential (R 0) \ parapuzzlePiece R Γ n c) (parapuzzlePiece R Γ n c)) ∧
      Tendsto (fun n ↦ curveModulus
        (paramEquipotential (R 0) \ parapuzzlePiece R Γ n c) (Γc n)) atTop (𝓝 ⊤))
    {α : ℝ} (hα : α < 1) {k : ℕ}
    (hdens : ∀ j > k, ∀ c ∈ X,
      volume (X ∩ parapuzzlePiece R Γ j c) ≤
        ENNReal.ofReal α * volume (parapuzzlePiece R Γ j c)) :
    volume X = 0 :=
  volume_eq_zero_of_uniform_parapuzzle_density hR hΓ_closed hΓ_mono hX_dom
    (fun c hc ↦ by
      obtain ⟨Γc, hΓc, hmod⟩ := hX_mod c hc
      exact parapuzzle_fiber_eq_singleton_of_tendsto_curveModulus (fun n ↦ hX_dom n c hc) hΓc hmod)
    hα hdens

/-! ### 6. Unconditional round-annulus containment modulus lower bound -/

private lemma unit_mem_circleCurve_image (z : ℂ) {s : ℝ} {u : ℂ} (hu : ‖u‖ = 1) :
    z + (s : ℂ) * u ∈ circleCurve z s '' Icc (0 : ℝ) 1 := by
  set θ : ℝ := Complex.arg u
  have hθ_lo : -π < θ := Complex.neg_pi_lt_arg u
  have hθ_hi : θ ≤ π := Complex.arg_le_pi u
  have h2pi : 0 < 2 * π := Real.two_pi_pos
  let t : ℝ := (θ + π) / (2 * π)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) h2pi.le, (div_le_one h2pi).mpr (by linarith)⟩
  refine ⟨t, ht, ?_⟩
  unfold circleCurve
  congr 1
  have hu_eq : u = Complex.exp (θ * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at this
    exact this.symm
  rw [hu_eq]
  congr 1
  have harg : 2 * π * t - π = θ := by
    dsimp only [t]
    rw [mul_div_cancel₀ _ h2pi.ne']
    ring
  rw [harg]

/-- Every point in `closedBall z s` lies in the convex hull of the circle `circleCurve z s '' [0, 1]`. -/
public lemma closedBall_subset_convexHull_circleCurve (z : ℂ) {s : ℝ} (hs : 0 < s) :
    closedBall z s ⊆ convexHull ℝ (circleCurve z s '' Icc (0 : ℝ) 1) := by
  intro w hw
  rw [mem_closedBall, Complex.dist_eq] at hw
  by_cases hwz : w = z
  · subst w
    have hp : z + (s : ℂ) * 1 ∈ circleCurve z s '' Icc (0 : ℝ) 1 :=
      unit_mem_circleCurve_image z (by simp)
    have hm : z + (s : ℂ) * (-1) ∈ circleCurve z s '' Icc (0 : ℝ) 1 :=
      unit_mem_circleCurve_image z (by simp)
    have hconv : (1 / 2 : ℝ) • (z + (s : ℂ) * 1) + (1 / 2 : ℝ) • (z + (s : ℂ) * (-1)) =
        z := by
      simp only [Complex.real_smul]
      push_cast; ring
    have hmem := convex_convexHull ℝ _ (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hm)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rwa [hconv] at hmem
  · have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
    let u : ℂ := (w - z) / (‖w - z‖ : ℂ)
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
    have hp : z + (s : ℂ) * u ∈ circleCurve z s '' Icc (0 : ℝ) 1 :=
      unit_mem_circleCurve_image z hu
    have hm : z + (s : ℂ) * (-u) ∈ circleCurve z s '' Icc (0 : ℝ) 1 :=
      unit_mem_circleCurve_image z (by rw [norm_neg, hu])
    let a : ℝ := (s + ‖w - z‖) / (2 * s)
    let b : ℝ := (s - ‖w - z‖) / (2 * s)
    have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
    have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp; ring
    have hcomb : a • (z + (s : ℂ) * u) + b • (z + (s : ℂ) * (-u)) = w := by
      simp only [Complex.real_smul]
      have hsu : ((a : ℂ) - (b : ℂ)) * (s : ℂ) * u = w - z := by
        have hab_sub : a - b = ‖w - z‖ / s := by dsimp only [a, b]; field_simp; ring
        have h1 : ((a : ℂ) - (b : ℂ)) * (s : ℂ) = (‖w - z‖ : ℂ) := by
          have hreal : (a - b) * s = ‖w - z‖ := by rw [hab_sub, div_mul_cancel₀ _ hs.ne']
          exact_mod_cast hreal
        rw [h1]
        dsimp only [u]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')
      calc (a : ℂ) * (z + (s : ℂ) * u) + (b : ℂ) * (z + (s : ℂ) * (-u))
          = ((a : ℂ) + (b : ℂ)) * z + ((a : ℂ) - (b : ℂ)) * (s : ℂ) * u := by ring
        _ = 1 * z + (w - z) := by rw [show (a : ℂ) + (b : ℂ) = 1 from by exact_mod_cast hab, hsu]
        _ = w := by ring
    rw [← hcomb]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hm) ha hb hab

private lemma hasDerivAt_circleCurve (z : ℂ) (s t : ℝ) :
    HasDerivAt (circleCurve z s)
      ((s : ℂ) * (Complex.exp (((2 * π * t - π : ℝ) : ℂ) * Complex.I) * (2 * ↑π * Complex.I))) t := by
  unfold circleCurve
  have hlin : HasDerivAt (fun x : ℝ ↦ (((2 * π * x - π : ℝ) : ℂ) * Complex.I))
      (2 * ↑π * Complex.I) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * π * x - π) (2 * π) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * π)).sub_const π
    have h2 : HasDerivAt (fun x : ℝ ↦ ((2 * π * x - π : ℝ) : ℂ)) (2 * ↑π) t := by
      simpa using h1.ofReal_comp
    simpa using h2.mul_const Complex.I
  exact ((hlin.cexp).const_mul (s : ℂ)).const_add z

/-- Every concentric circle `circleCurve z s` (`r < s < R`) in `roundAnnulus z r R ⊆ U \ K`
(where `K ⊆ closedBall z r` and `ball z R ⊆ U`) belongs to `enclosingCurves (U \ K) K`. -/
public theorem circleCurve_mem_enclosingCurves {U K : Set ℂ} {z : ℂ} {r s R : ℝ}
    (hr : 0 < r) (hrs : r < s) (hsR : s < R)
    (hK : K ⊆ closedBall z r) (hU : ball z R ⊆ U) :
    circleCurve z s ∈ enclosingCurves (U \ K) K := by
  have hs : 0 < s := hr.trans hrs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, _, rfl⟩
    have hnorm : ‖circleCurve z s t - z‖ = s := norm_circleCurve_sub z hs.le t
    refine ⟨hU ?_, fun hxK ↦ ?_⟩
    · rw [mem_ball, Complex.dist_eq, hnorm]; exact hsR
    · have := hK hxK
      rw [mem_closedBall, Complex.dist_eq, hnorm] at this
      linarith
  · unfold circleCurve
    simp only [mul_zero, zero_sub, mul_one, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]
    have h2 : (2 * π - π : ℝ) = π := by ring
    rw [h2, Complex.exp_pi_mul_I]
  · intro t _
    have hd := hasDerivAt_circleCurve z s t
    rwa [hd.deriv]
  · have hderiv_eq : deriv (circleCurve z s) =
        fun t : ℝ ↦ (s : ℂ) * (Complex.exp (((2 * π * t - π : ℝ) : ℂ) * Complex.I) *
          (2 * ↑π * Complex.I)) := funext fun t ↦ (hasDerivAt_circleCurve z s t).deriv
    rw [hderiv_eq]
    have hinner : Continuous fun t : ℝ ↦ (((2 * π * t - π : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub continuous_const)).mul
        continuous_const
    exact (continuous_const.mul ((Complex.continuous_exp.comp hinner).mul continuous_const)).continuousOn
  · exact hK.trans ((closedBall_subset_closedBall hrs.le).trans
      ((closedBall_subset_convexHull_circleCurve z hs).trans subset_closure))

/-- **Unconditional round-annulus containment lower bound**:
if `K ⊆ closedBall z r` and `ball z R ⊆ U` (`0 < r < R`), then the enclosing-curve modulus
of `U \ K` is at least `stdModulus r R = (1 / (2 * π)) * log (R / r) > 0`. -/
public theorem stdModulus_le_curveModulus_enclosing {U K : Set ℂ} {z : ℂ} {r R : ℝ}
    (hr : 0 < r) (hR : r < R) (hK : K ⊆ closedBall z r) (hU : ball z R ⊆ U) :
    ENNReal.ofReal (stdModulus r R) ≤ curveModulus (U \ K) (enclosingCurves (U \ K) K) := by
  rw [← curveModulus_roundAnnulus_eq_stdModulus z hr hR.le]
  refine curveModulus_mono ?_ ?_
  · intro w hw
    refine ⟨hU hw.2, fun hwK ↦ ?_⟩
    have := hK hwK
    rw [mem_closedBall] at this
    linarith [hw.1]
  · rintro _ ⟨s, ⟨hrs, hsR⟩, rfl⟩
    exact circleCurve_mem_enclosingCurves hr hrs hsR hK hU

/-! ### 7. Sharp degree-`d` holomorphic pullback modulus lower bound -/

/-- Sum-of-branches pushforward metric on `f '' A` from `d` injective branches `U : Fin d → Set ℂ`
of a holomorphic map `f` with derivative `f'`. -/
@[expose] public def pushforwardSum {d : ℕ} (f f' : ℂ → ℂ) (U : Fin d → Set ℂ)
    (ρ : ℂ → ℝ≥0∞) (w : ℂ) : ℝ≥0∞ :=
  ∑ i : Fin d, (f '' U i).indicator
    (fun w ↦ ρ (Function.invFunOn f (U i) w) / ENNReal.ofReal ‖f' (Function.invFunOn f (U i) w)‖) w

private lemma fin_sum_sq_le_card_mul_sum_sq {d : ℕ} (a : Fin d → ℝ≥0∞) :
    (∑ i : Fin d, a i) ^ 2 ≤ (d : ℝ≥0∞) * ∑ i : Fin d, a i ^ 2 := by
  have h1 : (∑ i : Fin d, a i) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, a i * a j := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have h2 : ∀ i j : Fin d, 2 * (a i * a j) ≤ a i ^ 2 + a j ^ 2 := by
    intro i j
    by_cases hi : a i = ⊤
    · rw [hi]; by_cases hj : a j = 0 <;> simp [hj]
    · by_cases hj : a j = ⊤
      · rw [hj]; by_cases hi0 : a i = 0 <;> simp [hi0]
      · lift a i to NNReal using hi with x
        lift a j to NNReal using hj with y
        norm_cast
        have hreal : (2 : ℝ) * ((x : ℝ) * (y : ℝ)) ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ((x : ℝ) - (y : ℝ))]
        exact_mod_cast hreal
  have h3 : (2 : ℝ≥0∞) * (∑ i : Fin d, a i) ^ 2 ≤
      (2 : ℝ≥0∞) * ((d : ℝ≥0∞) * ∑ i : Fin d, a i ^ 2) := by
    calc (2 : ℝ≥0∞) * (∑ i : Fin d, a i) ^ 2
        = ∑ i : Fin d, ∑ j : Fin d, 2 * (a i * a j) := by
          rw [h1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, (a i ^ 2 + a j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h2 i j
      _ = (∑ i : Fin d, ∑ _j : Fin d, a i ^ 2) + (∑ _i : Fin d, ∑ j : Fin d, a j ^ 2) := by
          simp only [Finset.sum_add_distrib]
      _ = (d : ℝ≥0∞) * (∑ i : Fin d, a i ^ 2) + (d : ℝ≥0∞) * (∑ j : Fin d, a j ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
      _ = 2 * ((d : ℝ≥0∞) * ∑ i : Fin d, a i ^ 2) := by rw [two_mul]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h3

/-- **Sharp degree-`d` holomorphic pullback lower bound**:
if `A` is partitioned into `d ≥ 1` pairwise disjoint measurable injective branches `U i` of a
holomorphic map `f` (with `f' z ≠ 0` on each `U i`), and for every admissible metric `ρ`
for `Γ`, the sum-of-branches pushforward metric `pushforwardSum f f' U ρ` is admissible
for `Γ'`, then `curveModulus (f '' A) Γ' ≤ d * curveModulus A Γ`. -/
public theorem curveModulus_le_deg_mul_of_holomorphic_pullback {d : ℕ} (hd : 0 < d)
    {A : Set ℂ} {Γ Γ' : Set (ℝ → ℂ)} {f f' : ℂ → ℂ} {U : Fin d → Set ℂ}
    (hU_meas : ∀ i, MeasurableSet (U i))
    (hU_img_meas : ∀ i, MeasurableSet (f '' U i))
    (hU_sub : ∀ i, U i ⊆ A)
    (hU_disj : Pairwise (Disjoint on U))
    (hf_deriv : ∀ i, ∀ z ∈ U i, HasDerivAt f (f' z) z)
    (hf_inj : ∀ i, InjOn f (U i))
    (hf'_ne : ∀ i, ∀ z ∈ U i, f' z ≠ 0)
    (hbranch_meas : ∀ ρ : ℂ → ℝ≥0∞, Measurable ρ → ∀ i : Fin d,
      Measurable ((f '' U i).indicator
        (fun w ↦ ρ (Function.invFunOn f (U i) w) / ENNReal.ofReal ‖f' (Function.invFunOn f (U i) w)‖)))
    (hpush_adm : ∀ ρ : ℂ → ℝ≥0∞, AdmissibleMetric Γ ρ →
      ∀ γ' ∈ Γ', 1 ≤ lineLen (pushforwardSum f f' U ρ) γ') :
    curveModulus (f '' A) Γ' ≤ (d : ℝ≥0∞) * curveModulus A Γ := by
  have hpush_meas : ∀ ρ : ℂ → ℝ≥0∞, Measurable ρ → Measurable (pushforwardSum f f' U ρ) :=
    fun ρ hρ ↦ Finset.measurable_sum _ fun i _ ↦ hbranch_meas ρ hρ i
  have hle_each : ∀ ρ : ℂ → ℝ≥0∞, AdmissibleMetric Γ ρ →
      curveModulus (f '' A) Γ' ≤ (d : ℝ≥0∞) * metricArea A ρ := by
    intro ρ hρ
    have hρ'_adm : AdmissibleMetric Γ' (pushforwardSum f f' U ρ) :=
      ⟨hpush_meas ρ hρ.1, hpush_adm ρ hρ⟩
    refine (curveModulus_le hρ'_adm).trans ?_
    unfold metricArea
    have hpt : ∀ w, pushforwardSum f f' U ρ w ^ 2 ≤
        (d : ℝ≥0∞) * ∑ i : Fin d, ((f '' U i).indicator
          (fun w ↦ ρ (Function.invFunOn f (U i) w) /
            ENNReal.ofReal ‖f' (Function.invFunOn f (U i) w)‖) w) ^ 2 :=
      fun w ↦ fin_sum_sq_le_card_mul_sum_sq _
    have hbranch : ∀ i : Fin d,
        ∫⁻ w in f '' A, ((f '' U i).indicator
          (fun w ↦ ρ (Function.invFunOn f (U i) w) /
            ENNReal.ofReal ‖f' (Function.invFunOn f (U i) w)‖) w) ^ 2 ≤
        ∫⁻ z in U i, ρ z ^ 2 := by
      intro i
      have hsq_ind : ∀ w, ((f '' U i).indicator
          (fun w ↦ ρ (Function.invFunOn f (U i) w) /
            ENNReal.ofReal ‖f' (Function.invFunOn f (U i) w)‖) w) ^ 2 =
          (f '' U i).indicator
            (fun w ↦ (ρ (Function.invFunOn f (U i) w) /
              ENNReal.ofReal ‖f' (Function.invFunOn f (U i) w)‖) ^ 2) w := by
        intro w; by_cases hw : w ∈ f '' U i <;> simp [hw]
      simp_rw [hsq_ind]
      calc ∫⁻ w in f '' A, (f '' U i).indicator
              (fun w ↦ (ρ (Function.invFunOn f (U i) w) /
                ENNReal.ofReal ‖f' (Function.invFunOn f (U i) w)‖) ^ 2) w
          ≤ ∫⁻ w, (f '' U i).indicator
              (fun w ↦ (ρ (Function.invFunOn f (U i) w) /
                ENNReal.ofReal ‖f' (Function.invFunOn f (U i) w)‖) ^ 2) w :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ w in f '' U i,
              (ρ (Function.invFunOn f (U i) w) /
                ENNReal.ofReal ‖f' (Function.invFunOn f (U i) w)‖) ^ 2 :=
            lintegral_indicator (hU_img_meas i) _
        _ = ∫⁻ z in U i, ENNReal.ofReal |(complexMulCLM (f' z)).det| *
              (ρ (Function.invFunOn f (U i) (f z)) /
                ENNReal.ofReal ‖f' (Function.invFunOn f (U i) (f z))‖) ^ 2 :=
            lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hU_meas i)
              (fun z hz ↦ (hasFDerivAt_of_hasDerivAt (hf_deriv i z hz)).hasFDerivWithinAt)
              (hf_inj i) _
        _ = ∫⁻ z in U i, ρ z ^ 2 := by
            refine setLIntegral_congr_fun (hU_meas i) fun z hz ↦ ?_
            rw [(hf_inj i).leftInvOn_invFunOn hz, det_complexMulCLM,
              abs_of_nonneg (sq_nonneg _)]
            have hne : ENNReal.ofReal ‖f' z‖ ≠ 0 :=
              (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (hf'_ne i z hz))).ne'
            have htop : ENNReal.ofReal ‖f' z‖ ≠ ⊤ := ENNReal.ofReal_ne_top
            rw [ENNReal.div_eq_inv_mul, mul_pow, ENNReal.ofReal_pow (norm_nonneg _),
              ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hne htop, one_pow, one_mul]
    have hsum_le : ∑ i : Fin d, ∫⁻ w in f '' A, ((f '' U i).indicator
          (fun w ↦ ρ (Function.invFunOn f (U i) w) /
            ENNReal.ofReal ‖f' (Function.invFunOn f (U i) w)‖) w) ^ 2 ≤
        ∑ i : Fin d, ∫⁻ z in U i, ρ z ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hbranch i
    have hsub_le : ∫⁻ z in ⋃ i : Fin d, U i, ρ z ^ 2 ≤ ∫⁻ z in A, ρ z ^ 2 :=
      lintegral_mono_set (iUnion_subset hU_sub)
    calc ∫⁻ w in f '' A, pushforwardSum f f' U ρ w ^ 2
        ≤ ∫⁻ w in f '' A, (d : ℝ≥0∞) * ∑ i : Fin d, ((f '' U i).indicator
            (fun w ↦ ρ (Function.invFunOn f (U i) w) /
              ENNReal.ofReal ‖f' (Function.invFunOn f (U i) w)‖) w) ^ 2 :=
          lintegral_mono hpt
      _ = (d : ℝ≥0∞) * ∑ i : Fin d, ∫⁻ w in f '' A, ((f '' U i).indicator
            (fun w ↦ ρ (Function.invFunOn f (U i) w) /
              ENNReal.ofReal ‖f' (Function.invFunOn f (U i) w)‖) w) ^ 2 := by
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top d), lintegral_finsetSum']
          intro i _
          exact ((hbranch_meas ρ hρ.1 i).pow_const 2).aemeasurable.mono_measure
            Measure.restrict_le_self
      _ ≤ (d : ℝ≥0∞) * ∑ i : Fin d, ∫⁻ z in U i, ρ z ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le bot_le
      _ = (d : ℝ≥0∞) * ∫⁻ z in ⋃ i : Fin d, U i, ρ z ^ 2 := by
          rw [lintegral_iUnion hU_meas hU_disj, tsum_fintype]
      _ ≤ (d : ℝ≥0∞) * ∫⁻ z in A, ρ z ^ 2 :=
          mul_le_mul_of_nonneg_left hsub_le bot_le
  unfold curveModulus
  rw [ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.mpr hd.ne') (ENNReal.natCast_ne_top d)]
  refine le_iInf fun ρ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.mpr hd.ne') (ENNReal.natCast_ne_top d)]
  exact le_iInf fun hρ ↦ hle_each ρ hρ

/-! ### 8. Concrete lift theorems discharging `hpush_adm` -/

/-- **Unconditional 1-to-1 holomorphic lift pullback bound**:
if `f` is holomorphic on `A` partitioned into `d ≥ 1` pairwise disjoint measurable injective
branches `U i` with `f' z ≠ 0`, and every target curve `γ' ∈ Γ'` has a lift `γ ∈ Γ` in
`⋃ i, U i` with `f ∘ γ = γ'`, then `curveModulus (f '' A) Γ' ≤ d * curveModulus A Γ`. -/
public theorem curveModulus_le_deg_mul_of_holomorphic_lift {d : ℕ} (hd : 0 < d)
    {A : Set ℂ} {Γ Γ' : Set (ℝ → ℂ)} {f f' : ℂ → ℂ} {U : Fin d → Set ℂ}
    (hU_meas : ∀ i, MeasurableSet (U i))
    (hU_img_meas : ∀ i, MeasurableSet (f '' U i))
    (hU_sub : ∀ i, U i ⊆ A)
    (hU_disj : Pairwise (Disjoint on U))
    (hf_deriv : ∀ i, ∀ z ∈ U i, HasDerivAt f (f' z) z)
    (hf_inj : ∀ i, InjOn f (U i))
    (hf'_ne : ∀ i, ∀ z ∈ U i, f' z ≠ 0)
    (hbranch_meas : ∀ ρ : ℂ → ℝ≥0∞, Measurable ρ → ∀ i : Fin d,
      Measurable ((f '' U i).indicator
        (fun w ↦ ρ (Function.invFunOn f (U i) w) / ENNReal.ofReal ‖f' (Function.invFunOn f (U i) w)‖)))
    (hlift : ∀ γ' ∈ Γ', ∃ γ ∈ Γ,
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ⋃ i : Fin d, U i) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f (γ t) = γ' t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ' (f' (γ t) * deriv γ t) t)) :
    curveModulus (f '' A) Γ' ≤ (d : ℝ≥0∞) * curveModulus A Γ := by
  refine curveModulus_le_deg_mul_of_holomorphic_pullback hd hU_meas hU_img_meas hU_sub hU_disj
    hf_deriv hf_inj hf'_ne hbranch_meas fun ρ hρ γ' hγ' ↦ ?_
  obtain ⟨γ, hγ, hγU, hcomp, hderiv'⟩ := hlift γ' hγ'
  refine (hρ.2 γ hγ).trans ?_
  unfold lineLen
  refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hγU t ht)
  have hmem : γ' t ∈ f '' U i := ⟨γ t, hi, hcomp t ht⟩
  have hterm : ρ (γ t) / ENNReal.ofReal ‖f' (γ t)‖ ≤ pushforwardSum f f' U ρ (γ' t) := by
    unfold pushforwardSum
    calc ρ (γ t) / ENNReal.ofReal ‖f' (γ t)‖
        = (f '' U i).indicator
            (fun w ↦ ρ (Function.invFunOn f (U i) w) /
              ENNReal.ofReal ‖f' (Function.invFunOn f (U i) w)‖) (γ' t) := by
          rw [indicator_of_mem hmem, ← hcomp t ht, (hf_inj i).leftInvOn_invFunOn hi]
      _ ≤ ∑ j : Fin d, (f '' U j).indicator
            (fun w ↦ ρ (Function.invFunOn f (U j) w) /
              ENNReal.ofReal ‖f' (Function.invFunOn f (U j) w)‖) (γ' t) :=
          Finset.single_le_sum (f := fun j ↦ (f '' U j).indicator
            (fun w ↦ ρ (Function.invFunOn f (U j) w) /
              ENNReal.ofReal ‖f' (Function.invFunOn f (U j) w)‖) (γ' t))
            (fun _ _ ↦ bot_le) (Finset.mem_univ i)
  have hnorm' : ‖deriv γ' t‖ = ‖f' (γ t)‖ * ‖deriv γ t‖ := by
    rw [(hderiv' t ht).deriv, norm_mul]
  have hne : ENNReal.ofReal ‖f' (γ t)‖ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (hf'_ne i (γ t) hi))).ne'
  have htop : ENNReal.ofReal ‖f' (γ t)‖ ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ρ (γ t) * ENNReal.ofReal ‖deriv γ t‖
      = (ρ (γ t) / ENNReal.ofReal ‖f' (γ t)‖) *
          (ENNReal.ofReal ‖f' (γ t)‖ * ENNReal.ofReal ‖deriv γ t‖) := by
        rw [ENNReal.div_eq_inv_mul]
        calc ρ (γ t) * ENNReal.ofReal ‖deriv γ t‖
            = ((ENNReal.ofReal ‖f' (γ t)‖)⁻¹ * ENNReal.ofReal ‖f' (γ t)‖) *
                (ρ (γ t) * ENNReal.ofReal ‖deriv γ t‖) := by
              rw [ENNReal.inv_mul_cancel hne htop, one_mul]
          _ = (ENNReal.ofReal ‖f' (γ t)‖)⁻¹ * ρ (γ t) *
                (ENNReal.ofReal ‖f' (γ t)‖ * ENNReal.ofReal ‖deriv γ t‖) := by ring
    _ = (ρ (γ t) / ENNReal.ofReal ‖f' (γ t)‖) * ENNReal.ofReal ‖deriv γ' t‖ := by
        rw [hnorm', ENNReal.ofReal_mul (norm_nonneg _)]
    _ ≤ pushforwardSum f f' U ρ (γ' t) * ENNReal.ofReal ‖deriv γ' t‖ := by
        gcongr

/-- **Unconditional 2-sheeted covering lift pullback bound** (sharp constant `2`,
e.g. for `quad c` on concentric annuli around the critical point `0`):
if `A` has two disjoint measurable injective branches `U 0, U 1` of `f` and every target
curve `γ' ∈ Γ'` has a measurable lift `γ ∈ Γ` whose two halves `t ↦ γ (t / 2)` and
`t ↦ γ (t / 2 + 1 / 2)` lie in opposite branches `{U 0, U 1}` (in either order, for
`t ∈ Ioo 0 1`) and project onto `γ'`, then
`curveModulus (f '' A) Γ' ≤ 2 * curveModulus A Γ`. -/
public theorem curveModulus_le_two_mul_of_double_lift
    {A : Set ℂ} {Γ Γ' : Set (ℝ → ℂ)} {f f' : ℂ → ℂ} {U : Fin 2 → Set ℂ}
    (hU_meas : ∀ i, MeasurableSet (U i))
    (hU_img_meas : ∀ i, MeasurableSet (f '' U i))
    (hU_sub : ∀ i, U i ⊆ A)
    (hU_disj : Pairwise (Disjoint on U))
    (hf_deriv : ∀ i, ∀ z ∈ U i, HasDerivAt f (f' z) z)
    (hf_inj : ∀ i, InjOn f (U i))
    (hf'_ne : ∀ i, ∀ z ∈ U i, f' z ≠ 0)
    (hbranch_meas : ∀ ρ : ℂ → ℝ≥0∞, Measurable ρ → ∀ i : Fin 2,
      Measurable ((f '' U i).indicator
        (fun w ↦ ρ (Function.invFunOn f (U i) w) / ENNReal.ofReal ‖f' (Function.invFunOn f (U i) w)‖)))
    (hlift : ∀ γ' ∈ Γ', ∃ γ ∈ Γ,
      Measurable γ ∧ Measurable (deriv γ) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        (γ (t / 2) ∈ U 0 ∧ γ (t / 2 + 1 / 2) ∈ U 1) ∨
        (γ (t / 2) ∈ U 1 ∧ γ (t / 2 + 1 / 2) ∈ U 0)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, f (γ (t / 2)) = γ' t ∧ f (γ (t / 2 + 1 / 2)) = γ' t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        ‖deriv γ' t‖ = ‖f' (γ (t / 2))‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2)‖) ∧
        ‖deriv γ' t‖ = ‖f' (γ (t / 2 + 1 / 2))‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2 + 1 / 2)‖))) :
    curveModulus (f '' A) Γ' ≤ 2 * curveModulus A Γ := by
  have hcast : ((2 : ℕ) : ℝ≥0∞) = 2 := by norm_num
  rw [← hcast]
  refine curveModulus_le_deg_mul_of_holomorphic_pullback (d := 2) (by norm_num)
    hU_meas hU_img_meas hU_sub hU_disj hf_deriv hf_inj hf'_ne hbranch_meas fun ρ hρ γ' hγ' ↦ ?_
  obtain ⟨γ, hγ, hγ_meas, hγ'_meas, hmemU, hcomp, hnorm'⟩ := hlift γ' hγ'
  refine (hρ.2 γ hγ).trans ?_
  unfold lineLen
  let g : ℝ → ℝ≥0∞ := fun u ↦ ρ (γ u) * ENNReal.ofReal ‖deriv γ u‖
  have hg_meas : Measurable g :=
    (hρ.1.comp hγ_meas).mul (ENNReal.measurable_ofReal.comp hγ'_meas.norm)
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 / 2 : ℝ) * g (t / 2) + ENNReal.ofReal (1 / 2 : ℝ) * g (t / 2 + 1 / 2) ≤
        pushforwardSum f f' U ρ (γ' t) * ENNReal.ofReal ‖deriv γ' t‖ := by
    intro t ht
    obtain ⟨h0c, h1c⟩ := hcomp t ht
    obtain ⟨h0n, h1n⟩ := hnorm' t ht
    have hsum_and_ne :
        pushforwardSum f f' U ρ (γ' t) =
          ρ (γ (t / 2)) / ENNReal.ofReal ‖f' (γ (t / 2))‖ +
          ρ (γ (t / 2 + 1 / 2)) / ENNReal.ofReal ‖f' (γ (t / 2 + 1 / 2))‖ ∧
        f' (γ (t / 2)) ≠ 0 ∧ f' (γ (t / 2 + 1 / 2)) ≠ 0 := by
      rcases hmemU t ht with ⟨h0U, h1U⟩ | ⟨h0U, h1U⟩
      · have hm0 : γ' t ∈ f '' U 0 := ⟨γ (t / 2), h0U, h0c⟩
        have hm1 : γ' t ∈ f '' U 1 := ⟨γ (t / 2 + 1 / 2), h1U, h1c⟩
        refine ⟨?_, hf'_ne 0 _ h0U, hf'_ne 1 _ h1U⟩
        unfold pushforwardSum
        rw [Fin.sum_univ_two, indicator_of_mem hm0, indicator_of_mem hm1]
        congr 1
        · rw [← h0c, (hf_inj 0).leftInvOn_invFunOn h0U]
        · rw [← h1c, (hf_inj 1).leftInvOn_invFunOn h1U]
      · have hm0 : γ' t ∈ f '' U 0 := ⟨γ (t / 2 + 1 / 2), h1U, h1c⟩
        have hm1 : γ' t ∈ f '' U 1 := ⟨γ (t / 2), h0U, h0c⟩
        refine ⟨?_, hf'_ne 1 _ h0U, hf'_ne 0 _ h1U⟩
        unfold pushforwardSum
        rw [Fin.sum_univ_two, indicator_of_mem hm0, indicator_of_mem hm1, add_comm]
        congr 1
        · rw [← h0c, (hf_inj 1).leftInvOn_invFunOn h0U]
        · rw [← h1c, (hf_inj 0).leftInvOn_invFunOn h1U]
    obtain ⟨hsum, hne0_f, hne1_f⟩ := hsum_and_ne
    rw [hsum, add_mul]
    have hterm0 : ENNReal.ofReal (1 / 2 : ℝ) * g (t / 2) =
        (ρ (γ (t / 2)) / ENNReal.ofReal ‖f' (γ (t / 2))‖) * ENNReal.ofReal ‖deriv γ' t‖ := by
      have hne : ENNReal.ofReal ‖f' (γ (t / 2))‖ ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hne0_f)).ne'
      have htop : ENNReal.ofReal ‖f' (γ (t / 2))‖ ≠ ⊤ := ENNReal.ofReal_ne_top
      dsimp only [g]
      rw [h0n, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (by norm_num),
        ENNReal.div_eq_inv_mul]
      calc ENNReal.ofReal (1 / 2 : ℝ) * (ρ (γ (t / 2)) * ENNReal.ofReal ‖deriv γ (t / 2)‖)
          = ((ENNReal.ofReal ‖f' (γ (t / 2))‖)⁻¹ * ENNReal.ofReal ‖f' (γ (t / 2))‖) *
              (ρ (γ (t / 2)) * (ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal ‖deriv γ (t / 2)‖)) := by
            rw [ENNReal.inv_mul_cancel hne htop, one_mul]; ring
        _ = (ENNReal.ofReal ‖f' (γ (t / 2))‖)⁻¹ * ρ (γ (t / 2)) *
              (ENNReal.ofReal ‖f' (γ (t / 2))‖ *
                (ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal ‖deriv γ (t / 2)‖)) := by ring
    have hterm1 : ENNReal.ofReal (1 / 2 : ℝ) * g (t / 2 + 1 / 2) =
        (ρ (γ (t / 2 + 1 / 2)) / ENNReal.ofReal ‖f' (γ (t / 2 + 1 / 2))‖) * ENNReal.ofReal ‖deriv γ' t‖ := by
      have hne : ENNReal.ofReal ‖f' (γ (t / 2 + 1 / 2))‖ ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hne1_f)).ne'
      have htop : ENNReal.ofReal ‖f' (γ (t / 2 + 1 / 2))‖ ≠ ⊤ := ENNReal.ofReal_ne_top
      dsimp only [g]
      rw [h1n, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (by norm_num),
        ENNReal.div_eq_inv_mul]
      calc ENNReal.ofReal (1 / 2 : ℝ) * (ρ (γ (t / 2 + 1 / 2)) * ENNReal.ofReal ‖deriv γ (t / 2 + 1 / 2)‖)
          = ((ENNReal.ofReal ‖f' (γ (t / 2 + 1 / 2))‖)⁻¹ * ENNReal.ofReal ‖f' (γ (t / 2 + 1 / 2))‖) *
              (ρ (γ (t / 2 + 1 / 2)) *
                (ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal ‖deriv γ (t / 2 + 1 / 2)‖)) := by
            rw [ENNReal.inv_mul_cancel hne htop, one_mul]; ring
        _ = (ENNReal.ofReal ‖f' (γ (t / 2 + 1 / 2))‖)⁻¹ * ρ (γ (t / 2 + 1 / 2)) *
              (ENNReal.ofReal ‖f' (γ (t / 2 + 1 / 2))‖ *
                (ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal ‖deriv γ (t / 2 + 1 / 2)‖)) := by ring
    rw [hterm0, hterm1]
  have hsplit : ∫⁻ u in Icc (0 : ℝ) 1, g u =
      (∫⁻ u in Icc (0 : ℝ) (1 / 2), g u) + (∫⁻ u in Icc (1 / 2 : ℝ) 1, g u) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← Measure.restrict_congr_set (s := Ioc (0 : ℝ) (1 / 2)) (t := Icc (0 : ℝ) (1 / 2)) Ioc_ae_eq_Icc,
      ← Measure.restrict_congr_set (s := Ioc (1 / 2 : ℝ) 1) (t := Icc (1 / 2 : ℝ) 1) Ioc_ae_eq_Icc]
    have hdisj : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioc (1 / 2 : ℝ) 1) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1.2 hx2.1
    rw [← lintegral_union measurableSet_Ioc hdisj,
      Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
  have hch1 : ∫⁻ u in Icc (0 : ℝ) (1 / 2), g u =
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (1 / 2 : ℝ) * g (t / 2) := by
    have himg : (fun t : ℝ ↦ (1 / 2 : ℝ) * t) '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) (1 / 2) := by
      ext u; constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · intro ⟨hu0, hu1⟩; exact ⟨2 * u, ⟨by linarith, by linarith⟩, by ring⟩
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
      (fun t _ ↦ ((hasDerivAt_id' t).const_mul (1 / 2 : ℝ)).hasDerivWithinAt)
      (fun t₁ _ t₂ _ h ↦ by linarith) g]
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    simp [div_eq_inv_mul, mul_comm]
  have hch2 : ∫⁻ u in Icc (1 / 2 : ℝ) 1, g u =
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (1 / 2 : ℝ) * g (t / 2 + 1 / 2) := by
    have himg : (fun t : ℝ ↦ (1 / 2 : ℝ) * t + 1 / 2) '' Icc (0 : ℝ) 1 = Icc (1 / 2 : ℝ) 1 := by
      ext u; constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · intro ⟨hu0, hu1⟩; exact ⟨2 * u - 1, ⟨by linarith, by linarith⟩, by ring⟩
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
      (fun t _ ↦ (((hasDerivAt_id' t).const_mul (1 / 2 : ℝ)).add_const (1 / 2 : ℝ)).hasDerivWithinAt)
      (fun t₁ _ t₂ _ h ↦ by linarith) g]
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    simp [div_eq_inv_mul, mul_comm]
  have hadd_le :
      (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (1 / 2 : ℝ) * g (t / 2)) +
      (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (1 / 2 : ℝ) * g (t / 2 + 1 / 2)) ≤
      ∫⁻ t in Icc (0 : ℝ) 1, pushforwardSum f f' U ρ (γ' t) * ENNReal.ofReal ‖deriv γ' t‖ := by
    have hmeas_half : Measurable (fun t : ℝ ↦ ENNReal.ofReal (1 / 2 : ℝ) * g (t / 2)) :=
      measurable_const.mul (hg_meas.comp (measurable_id.div_const 2))
    rw [← lintegral_add_left hmeas_half,
      ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact setLIntegral_mono' measurableSet_Ioo hpt
  calc ∫⁻ u in Icc (0 : ℝ) 1, g u
      = (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (1 / 2 : ℝ) * g (t / 2)) +
        (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (1 / 2 : ℝ) * g (t / 2 + 1 / 2)) := by
          rw [hsplit, hch1, hch2]
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, pushforwardSum f f' U ρ (γ' t) * ENNReal.ofReal ‖deriv γ' t‖ :=
        hadd_le

end
end MandelbrotArea.Periods.Parapuzzle
