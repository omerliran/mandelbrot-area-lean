module

public import MandelbrotArea.PrincipalNestInjectivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Principal-nest surjectivity, enclosing-curve winding obstruction, and odd-winding curves

Advances `goal:4f6cde68` (Avila-Moreira Theorem B.1) beyond `PrincipalNestInjectivity.lean`:

1. **Exact pullback of Yoccoz puzzle cuts and surjectivity of `quad c` on puzzle pieces**:
   - `mapsTo_quad_yoccozBarrier` and `preimage_quad_yoccozCut`: for `R > 0` and squaring-closed
     unit-circle `angles`, `quad c ⁻¹' yoccozCut c angles R n = yoccozCut c angles R (n + 1)`.
   - `isOpen_image_quad`: `quad c` is an open map on `ℂ`.
   - `image_quad_yoccozPiece` and `image_iter_quad_yoccozPiece`: `(quad c)^[k]` maps
     `yoccozPiece c angles R n z` ONTO `yoccozPiece c angles R (n - k) ((quad c)^[k] z)`.
   - `image_iter_quad_yoccozPrincipalSubpiece`, `image_iter_quad_yoccozPrincipalPiece_succ_succ`,
     `image_iter_quad_yoccozInnerSubannulus`, and
     `sdiff_closure_subset_image_iter_quad_yoccozInnerSubannulus`:
     `(quad c)^[r_{k+1}]` maps `U_k` onto `Y_k`, `Y_{k+2}` onto `Y_{k+1}`, and
     `U_k \ Y_{k+2}` onto `Y_k \ Y_{k+1} = yoccozPrincipalAnnulus c angles R d₀ k`, with
     `Y_k \ closure Y_{k+1} ⊆ (quad c)^[r_{k+1}] '' (U_k \ closure Y_{k+2})`.
2. **Winding-number obstruction for convex-hull `EnclosingCurve`s**:
   - `exists_enclosingCurve_quad_zero_wind_no_enclosing_lift`: constructs an explicit
     1-periodic `C¹` curve `γ' ∈ enclosingCurves (quad 0 '' A) {0}` with `loopWind γ' 0 = 0`
     whose continuous single-speed and double-speed `quad 0`-lifts ALL fail to enclose `{0}`.
     This proves that the `Odd (loopWind γ' c)` hypothesis in `exists_antipodal_double_lift_quad`
     cannot be dropped under the convex-hull `EnclosingCurve` definition.
3. **The `oddWindingCurves` family**:
   - `oddWindingCurves A w`: 1-periodic `C¹` curves in `A` with `Odd (loopWind γ w)`.
   - `oddWindingCurves_subset_enclosingCurves`: contained in `enclosingCurves A K` whenever `K`
     is connected, `w ∈ K`, and `Disjoint K A`.
   - `stdModulus_le_curveModulus_oddWindingCurves`: round-annulus containment lower bound.
   - `curveModulus_quad_oddWindingCurves_le_two_mul`: unconditional factor-2 pullback bound
     `curveModulus (quad c '' A) (oddWindingCurves (quad c '' A) c) ≤ 2 * curveModulus A (oddWindingCurves A 0)`.
4. **Exact-domain two-term principal-nest modulus recurrence**:
   - `two_mul_outer_add_prev_annulus_le_two_mul_succ_of_odd_winding`: replaces the image domain
     `(quad c)^[r_{k+1}] '' (U_k \ closure Y_{k+2})` with `Y_k \ closure Y_{k+1}`.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Renorm Renorm.Julia

/-! ### 1. Exact pullback of Yoccoz cuts and surjectivity of `quad c` on puzzle pieces -/

/-- Under `Shrinking c` and squaring-closed unit-circle `angles`, `quad c` maps
`yoccozBarrier c angles R` into itself for `R > 0`. -/
public theorem mapsTo_quad_yoccozBarrier {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) (hR : 0 < R) :
    MapsTo (quad c) (yoccozBarrier c angles R) (yoccozBarrier c angles R) := by
  intro z hz
  rcases hz with hray | hext
  · simp only [yoccozRayGraph, mem_iUnion] at hray
    obtain ⟨w, hw, t, ⟨ht0, htR⟩, rfl⟩ := hray
    by_cases hthalf : t ≤ R / 2
    · left
      exact mapsTo_quad_yoccozRayGraph h hang hsq
        (mem_biUnion hw ⟨t, ⟨ht0, hthalf⟩, rfl⟩)
    · right
      have htpos : 0 < t := by linarith
      have hrc : rayCurve c w t = path c w t := by simp [rayCurve, not_le.mpr htpos]
      rw [hrc]
      have hiter := path_iter h.mem (hang w hw) htpos 1
      have hq : quad c (path c w t) = path c (w ^ 2) (2 * t) := by simpa [point] using hiter
      rw [hq]
      change value c (path c (w ^ 2) (2 * t)) ≤ Real.exp (-R)
      have hw2 : ‖w ^ 2‖ = 1 := by simp [hang w hw]
      rw [path_value h.mem hw2 (by linarith)]
      exact Real.exp_le_exp.mpr (by linarith)
  · right
    change value c (quad c z) ≤ Real.exp (-R)
    have hv : value c (quad c z) = (value c z) ^ 2 := by
      have h1 := value_iter c z 1
      simpa [point] using h1
    rw [hv]
    have hle : value c z ≤ Real.exp (-R) := hext
    have h0 : 0 ≤ value c z := (value_pos c z).le
    have hsq_le : (value c z) ^ 2 ≤ (Real.exp (-R)) ^ 2 :=
      sq_le_sq' (by linarith [Real.exp_pos (-R)]) hle
    have hexp_le : (Real.exp (-R)) ^ 2 ≤ Real.exp (-R) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast; linarith
    exact hsq_le.trans hexp_le

/-- Exact pullback of depth-`n` Yoccoz puzzle cuts under `quad c`:
`quad c ⁻¹' yoccozCut c angles R n = yoccozCut c angles R (n + 1)`. -/
public theorem preimage_quad_yoccozCut {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) (hR : 0 < R) (n : ℕ) :
    quad c ⁻¹' yoccozCut c angles R n = yoccozCut c angles R (n + 1) := by
  ext z
  simp only [mem_preimage, yoccozCut, puzzleCut, Set.mem_sdiff, mem_iUnion, Finset.mem_range, not_exists]
  constructor
  · rintro ⟨hqU, hqnot⟩
    have hzU : z ∈ equipotentialDomain c R := by
      have h1 : z ∈ equipotentialDomain c (R / 2) := by
        rwa [← preimage_quad_equipotentialDomain]
      exact equipotentialDomain_mono c (by linarith) h1
    refine ⟨hzU, fun k hk hbar ↦ ?_⟩
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hbar
      exact hqnot 0 (by omega) (by simpa using mapsTo_quad_yoccozBarrier h hang hsq hR hbar)
    | succ j =>
      rw [Function.iterate_succ_apply] at hbar
      exact hqnot j (by omega) hbar
  · rintro ⟨_, hnot⟩
    have hqnot0 : quad c z ∉ yoccozBarrier c angles R := by
      have := hnot 1 (by omega)
      simpa using this
    have hqU : quad c z ∈ equipotentialDomain c R := by
      by_contra hnotU
      exact hqnot0 (Or.inr (show value c (quad c z) ≤ Real.exp (-R) from not_lt.mp hnotU))
    refine ⟨hqU, fun j hj hbar ↦ ?_⟩
    have := hnot (j + 1) (by omega)
    rw [Function.iterate_succ_apply] at this
    exact this hbar

/-- Every quadratic polynomial `quad c` is an open map on `ℂ`. -/
public theorem isOpen_image_quad (c : ℂ) {U : Set ℂ} (hU : IsOpen U) :
    IsOpen (quad c '' U) := by
  have hopen_nz : IsOpen (quad c '' (U \ {0})) := by
    refine isOpen_image_of_open_holomorphic (hU.sdiff isClosed_singleton) (f' := fun z ↦ 2 * z) ?_ ?_
    · intro z _
      have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
        simpa [pow_one] using hasDerivAt_pow 2 z
      change HasDerivAt (fun w : ℂ ↦ w ^ 2 + c) (2 * z) z
      exact h1.add_const c
    · intro z hz
      exact mul_ne_zero (by norm_num) hz.2
  by_cases h0 : (0 : ℂ) ∈ U
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
    have hball_img : ball c (r ^ 2) ⊆ quad c '' U := by
      intro w hw
      by_cases hwc : w = c
      · exact ⟨0, h0, by simp [quad, hwc]⟩
      · have hne : w - c ≠ 0 := sub_ne_zero.mpr hwc
        let u : ℂ := Complex.exp (Complex.log (w - c) / 2)
        have hu_sq : u ^ 2 = w - c := by
          simp only [u, sq, ← Complex.exp_add, add_halves, Complex.exp_log hne]
        have hu_norm_sq : ‖u‖ ^ 2 = ‖w - c‖ := by
          rw [← norm_pow, hu_sq]
        have hwc_lt : ‖w - c‖ < r ^ 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hu_lt : ‖u‖ < r := by
          nlinarith [norm_nonneg u]
        refine ⟨u, hball (by simpa [Metric.mem_ball] using hu_lt), ?_⟩
        unfold quad; rw [hu_sq]; ring
    have heq : quad c '' U = quad c '' (U \ {0}) ∪ ball c (r ^ 2) := by
      ext w
      constructor
      · rintro ⟨z, hzU, rfl⟩
        by_cases hz0 : z = 0
        · right; subst hz0; simpa [quad] using sq_pos_of_pos hr
        · left; exact ⟨z, ⟨hzU, hz0⟩, rfl⟩
      · rintro (⟨z, hz, rfl⟩ | hw)
        · exact ⟨z, hz.1, rfl⟩
        · exact hball_img hw
    rw [heq]
    exact hopen_nz.union isOpen_ball
  · have heq : U \ {0} = U := sdiff_eq_left.mpr (disjoint_singleton_right.mpr h0)
    rwa [heq] at hopen_nz

/-- **Surjectivity of `quad c` on Yoccoz puzzle pieces**:
for `z ∈ yoccozCut c angles R (n + 1)`, `quad c` maps `yoccozPiece c angles R (n + 1) z`
ONTO `yoccozPiece c angles R n (quad c z)`. -/
public theorem image_quad_yoccozPiece {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) (hR : 0 < R) {n : ℕ} {z : ℂ}
    (hz : z ∈ yoccozCut c angles R (n + 1)) :
    quad c '' yoccozPiece c angles R (n + 1) z = yoccozPiece c angles R n (quad c z) := by
  set P := yoccozPiece c angles R (n + 1) z
  set Q := yoccozPiece c angles R n (quad c z)
  have hsub : quad c '' P ⊆ Q := (mapsTo_quad_yoccozPiece hz).image_subset
  have hne : (quad c '' P).Nonempty := ⟨quad c z, z, mem_connectedComponentIn hz, rfl⟩
  have hopen : IsOpen (quad c '' P) := isOpen_image_quad c (isOpen_yoccozPiece h hang R (n + 1) z)
  have hQ_conn : IsPreconnected Q := isPreconnected_connectedComponentIn
  have hrel_closed : Q ∩ closure (quad c '' P) ⊆ quad c '' P := by
    intro w ⟨hwQ, hwcl⟩
    rw [Metric.mem_closure_iff] at hwcl
    have hseq : ∀ m : ℕ, ∃ x ∈ P, dist w (quad c x) < (1 : ℝ) / (m + 1) := by
      intro m
      obtain ⟨y, ⟨x, hxP, rfl⟩, hdist⟩ := hwcl (1 / (m + 1)) (by positivity)
      exact ⟨x, hxP, hdist⟩
    choose x hxP hxdist using hseq
    have hP_bdd : Bornology.IsBounded P := isBounded_yoccozPiece c angles R (n + 1) z
    have hcl_cpt : IsCompact (closure P) := hP_bdd.isCompact_closure
    obtain ⟨z₀, hz₀_cl, φ, hφ_mono, hφ_lim⟩ := hcl_cpt.tendsto_subseq (fun m ↦ subset_closure (hxP m))
    have hq_lim : Tendsto (fun m ↦ quad c (x (φ m))) atTop (𝓝 (quad c z₀)) :=
      ((continuous_quad c).tendsto z₀).comp hφ_lim
    have hq_w : Tendsto (fun m ↦ quad c (x (φ m))) atTop (𝓝 w) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun m hm ↦ ?_⟩
      have hle : N ≤ φ m := hm.trans (hφ_mono.id_le m)
      have h1 : dist (quad c (x (φ m))) w < (1 : ℝ) / (φ m + 1) := by
        rw [dist_comm]; exact hxdist (φ m)
      have h2 : (1 : ℝ) / (φ m + 1) ≤ (1 : ℝ) / (N + 1) := by
        gcongr
      exact lt_of_lt_of_le h1 (h2.trans hN.le)
    have hqz₀ : quad c z₀ = w := tendsto_nhds_unique hq_lim hq_w
    have hz₀_cut : z₀ ∈ yoccozCut c angles R (n + 1) := by
      rw [← preimage_quad_yoccozCut h hang hsq hR n]
      show quad c z₀ ∈ yoccozCut c angles R n
      rw [hqz₀]
      exact puzzlePiece_subset_cut _ _ _ n (quad c z) hwQ
    set P₀ := yoccozPiece c angles R (n + 1) z₀
    have hP₀_open : IsOpen P₀ := isOpen_yoccozPiece h hang R (n + 1) z₀
    have hP₀_mem : z₀ ∈ P₀ := mem_connectedComponentIn hz₀_cut
    have hinter : (P₀ ∩ P).Nonempty := mem_closure_iff.mp hz₀_cl P₀ hP₀_open hP₀_mem
    have hP₀_eq : P₀ = P := by
      rcases yoccozPiece_laminar c angles R (n + 1) z₀ z with heq | hdisj
      · exact heq
      · exfalso; exact Set.not_disjoint_iff_nonempty_inter.mpr hinter hdisj
    exact ⟨z₀, hP₀_eq ▸ hP₀_mem, hqz₀⟩
  by_contra hne_eq
  have hdiff_ne : (Q \ quad c '' P).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hne_eq (Subset.antisymm hsub hemp)
  have hsep : (Q ∩ (quad c '' P ∩ (closure (quad c '' P))ᶜ)).Nonempty := by
    have hQ_sub : Q ⊆ quad c '' P ∪ (closure (quad c '' P))ᶜ := by
      intro y hyQ
      by_cases hycl : y ∈ closure (quad c '' P)
      · left; exact hrel_closed ⟨hyQ, hycl⟩
      · right; exact hycl
    have h1 : (Q ∩ quad c '' P).Nonempty := by
      obtain ⟨y, hy⟩ := hne; exact ⟨y, hsub hy, hy⟩
    have h2 : (Q ∩ (closure (quad c '' P))ᶜ).Nonempty := by
      obtain ⟨y, hyQ, hyP⟩ := hdiff_ne
      refine ⟨y, hyQ, fun hycl ↦ hyP (hrel_closed ⟨hyQ, hycl⟩)⟩
    exact hQ_conn (quad c '' P) (closure (quad c '' P))ᶜ hopen isClosed_closure.isOpen_compl
      hQ_sub h1 h2
  obtain ⟨y, _, hyP, hyncl⟩ := hsep
  exact hyncl (subset_closure hyP)

/-- **Iterated surjectivity of `(quad c)^[k]` on Yoccoz puzzle pieces**:
for `k ≤ n` and `z ∈ yoccozCut c angles R n`,
`(quad c)^[k] '' yoccozPiece c angles R n z = yoccozPiece c angles R (n - k) ((quad c)^[k] z)`. -/
public theorem image_iter_quad_yoccozPiece {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) (hR : 0 < R) {n k : ℕ} (hk : k ≤ n) {z : ℂ}
    (hz : z ∈ yoccozCut c angles R n) :
    (quad c)^[k] '' yoccozPiece c angles R n z =
      yoccozPiece c angles R (n - k) ((quad c)^[k] z) := by
  induction k generalizing n z with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hstep := image_quad_yoccozPiece h hang hsq hR hz
    have hqz : quad c z ∈ yoccozCut c angles R m := by
      rw [← preimage_quad_yoccozCut h hang hsq hR m] at hz; exact hz
    have hrest := ih (n := m) (by omega) hqz
    have hsub : m + 1 - (k + 1) = m - k := by omega
    rw [hsub, Function.iterate_succ_apply, Function.iterate_succ, Set.image_comp, hstep, hrest]

/-- **Surjectivity on the intermediate principal-nest subpiece `U_k`**:
`(quad c)^[r_{k+1}] '' U_k = Y_k`. -/
public theorem image_iter_quad_yoccozPrincipalSubpiece {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1))) :
    (quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)] ''
        yoccozPrincipalSubpiece c angles R d₀ k =
      yoccozPrincipalPiece c angles R d₀ k := by
  set dk := yoccozPrincipalDepth c angles R d₀ k
  set r1 := yoccozPrincipalReturnTime c angles R d₀ (k + 1)
  have himg := image_iter_quad_yoccozPiece h hang hsq hR (n := dk + r1) (k := r1) (Nat.le_add_left r1 dk) hcut
  have hsub : dk + r1 - r1 = dk := by omega
  rw [hsub] at himg
  change (quad c)^[r1] '' yoccozPiece c angles R (dk + r1) 0 = yoccozPiece c angles R dk 0
  rw [himg]
  have hret : (quad c)^[r1] 0 ∈ yoccozPrincipalPiece c angles R d₀ (k + 1) :=
    firstReturn_mem hrec_succ
  have hret_k : (quad c)^[r1] 0 ∈ yoccozPiece c angles R dk 0 :=
    principalPiece_antitone _ _ _ _ _ (Nat.le_succ k) hret
  exact (connectedComponentIn_eq hret_k).symm

/-- **Surjectivity on `Y_{k+2}`**: `(quad c)^[r_{k+1}] '' Y_{k+2} = Y_{k+1}`. -/
public theorem image_iter_quad_yoccozPrincipalPiece_succ_succ {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) (hR : 0 < R) {d₀ k : ℕ}
    (h0_succ2 : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 2))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1))) :
    (quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)] ''
        yoccozPrincipalPiece c angles R d₀ (k + 2) =
      yoccozPrincipalPiece c angles R d₀ (k + 1) := by
  set d1 := yoccozPrincipalDepth c angles R d₀ (k + 1)
  set r1 := yoccozPrincipalReturnTime c angles R d₀ (k + 1)
  have hcut2 : (0 : ℂ) ∈ yoccozCut c angles R (d1 + r1) :=
    puzzlePiece_subset_cut _ _ _ (d1 + r1) 0 h0_succ2
  have himg := image_iter_quad_yoccozPiece h hang hsq hR (n := d1 + r1) (k := r1) (Nat.le_add_left r1 d1) hcut2
  have hsub : d1 + r1 - r1 = d1 := by omega
  rw [hsub] at himg
  change (quad c)^[r1] '' yoccozPiece c angles R (d1 + r1) 0 = yoccozPiece c angles R d1 0
  rw [himg]
  have hret : (quad c)^[r1] 0 ∈ yoccozPiece c angles R d1 0 := firstReturn_mem hrec_succ
  exact (connectedComponentIn_eq hret).symm

/-- **Exact image of the inner subannulus `U_k \ Y_{k+2}`**:
`(quad c)^[r_{k+1}] '' (U_k \ Y_{k+2}) = Y_k \ Y_{k+1} = yoccozPrincipalAnnulus c angles R d₀ k`. -/
public theorem image_iter_quad_yoccozInnerSubannulus {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (h0_succ2 : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 2))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1))) :
    (quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)] ''
        (yoccozPrincipalSubpiece c angles R d₀ k \ yoccozPrincipalPiece c angles R d₀ (k + 2)) =
      yoccozPrincipalAnnulus c angles R d₀ k := by
  set r1 := yoccozPrincipalReturnTime c angles R d₀ (k + 1)
  have hr1_pos : 1 ≤ r1 := returnTime_pos hrec_succ
  have himg_U := image_iter_quad_yoccozPrincipalSubpiece h hang hsq hR hcut hrec_succ
  have himg_Y2 := image_iter_quad_yoccozPrincipalPiece_succ_succ h hang hsq hR h0_succ2 hrec_succ
  have hinj := injOn_iter_quad_image_yoccozPrincipalSubpiece h hang hsq hR hcut hrec_succ
  have hcomp : ∀ z, (quad c)^[r1] z = (quad c)^[r1 - 1] (quad c z) := fun z ↦ by
    have hr' : r1 = (r1 - 1) + 1 := by omega
    conv_lhs => rw [hr', Function.iterate_succ_apply]
  have hd2_pos : 1 ≤ yoccozPrincipalDepth c angles R d₀ (k + 2) := by
    have hstep : yoccozPrincipalDepth c angles R d₀ (k + 2) =
        yoccozPrincipalDepth c angles R d₀ (k + 1) + r1 := rfl
    omega
  ext w
  constructor
  · rintro ⟨z, ⟨hzU, hzY2⟩, rfl⟩
    change (quad c)^[r1] z ∈ yoccozPrincipalPiece c angles R d₀ k ∧
      (quad c)^[r1] z ∉ yoccozPrincipalPiece c angles R d₀ (k + 1)
    refine ⟨?_, fun hwY1 ↦ hzY2 ?_⟩
    · rw [← himg_U]; exact ⟨z, hzU, rfl⟩
    · rw [← himg_Y2] at hwY1
      obtain ⟨y, hyY2, hy_eq⟩ := hwY1
      have hyU : y ∈ yoccozPrincipalSubpiece c angles R d₀ k :=
        yoccozPrincipalPiece_succ_succ_subset_subpiece c angles R d₀ k hyY2
      have hq_eq : quad c y = quad c z := by
        refine hinj ⟨y, hyU, rfl⟩ ⟨z, hzU, rfl⟩ ?_
        rw [← hcomp y, ← hcomp z, hy_eq]
      have hsq_eq : y ^ 2 = z ^ 2 := by
        have : y ^ 2 + c = z ^ 2 + c := hq_eq
        linear_combination this
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
      · exact heq ▸ hyY2
      · have : -y ∈ yoccozPrincipalPiece c angles R d₀ (k + 2) :=
          neg_mem_yoccozPiece_zero h hang hsq hd2_pos hyY2
        have hz_eq : z = -y := by linear_combination hneg
        exact hz_eq ▸ this
  · intro hw
    have hwYk : w ∈ yoccozPrincipalPiece c angles R d₀ k := hw.1
    have hwY1 : w ∉ yoccozPrincipalPiece c angles R d₀ (k + 1) := hw.2
    rw [← himg_U] at hwYk
    obtain ⟨z, hzU, rfl⟩ := hwYk
    refine ⟨z, ⟨hzU, fun hzY2 ↦ hwY1 ?_⟩, rfl⟩
    rw [← himg_Y2]
    exact ⟨z, hzY2, rfl⟩

/-- **Open inner-subannulus coverage**:
`Y_k \ closure Y_{k+1} ⊆ (quad c)^[r_{k+1}] '' (U_k \ closure Y_{k+2})`. -/
public theorem sdiff_closure_subset_image_iter_quad_yoccozInnerSubannulus
    {c : ℂ} {angles : Finset ℂ} {R : ℝ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (h0_succ2 : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 2))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1))) :
    yoccozPrincipalPiece c angles R d₀ k \ closure (yoccozPrincipalPiece c angles R d₀ (k + 1)) ⊆
      (quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)] ''
        (yoccozPrincipalSubpiece c angles R d₀ k \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 2))) := by
  set r1 := yoccozPrincipalReturnTime c angles R d₀ (k + 1)
  have himg_U := image_iter_quad_yoccozPrincipalSubpiece h hang hsq hR hcut hrec_succ
  have himg_Y2 := image_iter_quad_yoccozPrincipalPiece_succ_succ h hang hsq hR h0_succ2 hrec_succ
  intro w ⟨hwYk, hwcl⟩
  rw [← himg_U] at hwYk
  obtain ⟨z, hzU, rfl⟩ := hwYk
  refine ⟨z, ⟨hzU, fun hzcl ↦ hwcl ?_⟩, rfl⟩
  have hcont : Continuous ((quad c)^[r1]) := (continuous_quad c).iterate r1
  have hmem : (quad c)^[r1] z ∈ closure ((quad c)^[r1] '' yoccozPrincipalPiece c angles R d₀ (k + 2)) :=
    image_closure_subset_closure_image hcont ⟨z, hzcl, rfl⟩
  rwa [himg_Y2] at hmem

/-! ### 2. Winding-number obstruction for convex-hull `EnclosingCurve`s -/

/-- Explicit smooth 1-periodic counterexample curve `γ'(t) = exp(i * (2π/3) * sin(2πt))`. -/
private noncomputable def zeroWindArc (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((2 * Real.pi / 3 : ℝ) * Real.sin (2 * Real.pi * t) : ℝ) : ℂ))

/-- Any continuous square-root lift of `t ↦ zeroWindArc (m * t)` on `[0, 1]` stays inside
one of the closed half-planes `{z | 1/2 ≤ z.re}` or `{z | z.re ≤ -1/2}`, hence cannot
enclose `0` in `closure (convexHull ℝ (γ '' [0, 1]))`. -/
private lemma not_zero_mem_closure_convexHull_of_sq_eq_zeroWindArc (m : ℝ)
    {γ : ℝ → ℂ} (hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hγ_lift : ∀ t ∈ Icc (0 : ℝ) 1, quad 0 (γ t) = zeroWindArc (m * t)) :
    (0 : ℂ) ∉ closure (convexHull ℝ (γ '' Icc (0 : ℝ) 1)) := by
  let α : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * (((Real.pi / 3 : ℝ) * Real.sin (2 * Real.pi * (m * t)) : ℝ) : ℂ))
  have hα_cont : ContinuousOn α (Icc (0 : ℝ) 1) := by dsimp [α]; fun_prop
  have hα_ne : ∀ t ∈ Icc (0 : ℝ) 1, α t ≠ 0 := fun t _ ↦ Complex.exp_ne_zero _
  have hα_sq : ∀ t : ℝ, (α t) ^ 2 = zeroWindArc (m * t) := fun t ↦ by
    simp only [α, zeroWindArc, sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hα_re : ∀ t : ℝ, (1 / 2 : ℝ) ≤ (α t).re := fun t ↦ by
    have hre : (α t).re = Real.cos ((Real.pi / 3) * Real.sin (2 * Real.pi * (m * t))) := by
      simp only [α, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    rw [hre]
    have habs : |(Real.pi / 3) * Real.sin (2 * Real.pi * (m * t))| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith [Real.abs_sin_le_one (2 * Real.pi * (m * t)), Real.pi_pos]
    have hle_pi : |(Real.pi / 3) * Real.sin (2 * Real.pi * (m * t))| ≤ Real.pi := by linarith [Real.pi_pos]
    rw [← Real.cos_abs]
    have hcos_mono : Real.cos (Real.pi / 3) ≤ Real.cos |(Real.pi / 3) * Real.sin (2 * Real.pi * (m * t))| :=
      Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, hle_pi⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
    rwa [Real.cos_pi_div_three] at hcos_mono
  have hratio_pm : ∀ t ∈ Icc (0 : ℝ) 1, γ t / α t = 1 ∨ γ t / α t = -1 := by
    intro t ht
    have hsq : (γ t) ^ 2 = (α t) ^ 2 := by
      have := hγ_lift t ht; simp only [quad, add_zero] at this; rw [this, hα_sq t]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
    · left; exact (div_eq_one_iff_eq (hα_ne t ht)).mpr h1
    · right; rw [h2, neg_div, div_self (hα_ne t ht)]
  have hratio_cont : ContinuousOn (fun t ↦ (γ t / α t).re) (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn (hγ_cont.div hα_cont hα_ne)
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, (γ t / α t).re = (γ 0 / α 0).re := by
    have hconn : IsPreconnected ((fun t ↦ (γ t / α t).re) '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ hratio_cont
    intro t ht
    by_contra hne
    have h0_mem : (γ 0 / α 0).re ∈ (fun s ↦ (γ s / α s).re) '' Icc (0 : ℝ) 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have ht_mem : (γ t / α t).re ∈ (fun s ↦ (γ s / α s).re) '' Icc (0 : ℝ) 1 := ⟨t, ht, rfl⟩
    have hsub2 : (fun s ↦ (γ s / α s).re) '' Icc (0 : ℝ) 1 ⊆ {x : ℝ | x < 0} ∪ {x : ℝ | 0 < x} := by
      rintro _ ⟨s, hs, rfl⟩
      rcases hratio_pm s hs with h1 | h2
      · right; change 0 < (γ s / α s).re; rw [h1]; simp
      · left; change (γ s / α s).re < 0; rw [h2]; simp
    have hval0 : (γ 0 / α 0).re = 1 ∨ (γ 0 / α 0).re = -1 := by
      rcases hratio_pm 0 ⟨le_rfl, zero_le_one⟩ with h1 | h2
      · left; rw [h1]; simp
      · right; rw [h2]; simp
    have hvalt : (γ t / α t).re = 1 ∨ (γ t / α t).re = -1 := by
      rcases hratio_pm t ht with h1 | h2
      · left; rw [h1]; simp
      · right; rw [h2]; simp
    have hpos_ne : (((fun s ↦ (γ s / α s).re) '' Icc (0 : ℝ) 1) ∩ {x : ℝ | 0 < x}).Nonempty := by
      rcases hval0 with h1 | h2
      · exact ⟨(γ 0 / α 0).re, h0_mem, by change 0 < (γ 0 / α 0).re; linarith⟩
      · rcases hvalt with h3 | h4
        · exact ⟨(γ t / α t).re, ht_mem, by change 0 < (γ t / α t).re; linarith⟩
        · exfalso; exact hne (by linarith)
    have hneg_ne : (((fun s ↦ (γ s / α s).re) '' Icc (0 : ℝ) 1) ∩ {x : ℝ | x < 0}).Nonempty := by
      rcases hval0 with h1 | h2
      · rcases hvalt with h3 | h4
        · exfalso; exact hne (by linarith)
        · exact ⟨(γ t / α t).re, ht_mem, by change (γ t / α t).re < 0; linarith⟩
      · exact ⟨(γ 0 / α 0).re, h0_mem, by change (γ 0 / α 0).re < 0; linarith⟩
    obtain ⟨x, _, hxneg, hxpos⟩ := hconn {x : ℝ | x < 0} {x : ℝ | 0 < x}
      (isOpen_lt continuous_id continuous_const)
      (isOpen_lt continuous_const continuous_id) hsub2 hneg_ne hpos_ne
    change x < 0 at hxneg
    change 0 < x at hxpos
    linarith
  rcases hratio_pm 0 ⟨le_rfl, zero_le_one⟩ with h0pos | h0neg
  · have hhalf : γ '' Icc (0 : ℝ) 1 ⊆ {z : ℂ | (1 / 2 : ℝ) ≤ z.re} := by
      rintro _ ⟨t, ht, rfl⟩
      have h1 : γ t / α t = 1 := by
        rcases hratio_pm t ht with h1 | h2
        · exact h1
        · exfalso; have hc := hconst t ht; rw [h2, h0pos] at hc; norm_num at hc
      have hγ_eq : γ t = α t := (div_eq_one_iff_eq (hα_ne t ht)).mp h1
      change (1 / 2 : ℝ) ≤ (γ t).re
      rw [hγ_eq]; exact hα_re t
    have hconv : Convex ℝ {z : ℂ | (1 / 2 : ℝ) ≤ z.re} := by
      intro x hx y hy a b ha hb hab
      change (1 / 2 : ℝ) ≤ x.re at hx
      change (1 / 2 : ℝ) ≤ y.re at hy
      change (1 / 2 : ℝ) ≤ (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith
    have hcl : IsClosed {z : ℂ | (1 / 2 : ℝ) ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    intro h0mem
    have hsub := closure_minimal (convexHull_min hhalf hconv) hcl h0mem
    change (1 / 2 : ℝ) ≤ (0 : ℂ).re at hsub
    norm_num at hsub
  · have hhalf : γ '' Icc (0 : ℝ) 1 ⊆ {z : ℂ | z.re ≤ -(1 / 2 : ℝ)} := by
      rintro _ ⟨t, ht, rfl⟩
      have h2 : γ t / α t = -1 := by
        rcases hratio_pm t ht with h1 | h2
        · exfalso; have hc := hconst t ht; rw [h1, h0neg] at hc; norm_num at hc
        · exact h2
      have hγ_eq : γ t = -α t := by
        have := (div_eq_iff (hα_ne t ht)).mp h2; simpa using this
      change (γ t).re ≤ -(1 / 2 : ℝ)
      rw [hγ_eq, Complex.neg_re]; linarith [hα_re t]
    have hconv : Convex ℝ {z : ℂ | z.re ≤ -(1 / 2 : ℝ)} := by
      intro x hx y hy a b ha hb hab
      change x.re ≤ -(1 / 2 : ℝ) at hx
      change y.re ≤ -(1 / 2 : ℝ) at hy
      change (a • x + b • y).re ≤ -(1 / 2 : ℝ)
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith
    have hcl : IsClosed {z : ℂ | z.re ≤ -(1 / 2 : ℝ)} := isClosed_le Complex.continuous_re continuous_const
    intro h0mem
    have hsub := closure_minimal (convexHull_min hhalf hconv) hcl h0mem
    change (0 : ℂ).re ≤ -(1 / 2 : ℝ) at hsub
    norm_num at hsub

/-- **Obstruction to dropping `Odd (loopWind γ' c)` under the convex-hull `EnclosingCurve` definition**:
for the symmetric annulus `A = {z : ℂ | 1/2 < ‖z‖ ∧ ‖z‖ < 2}`, there exists a 1-periodic `C¹`
curve `γ' ∈ enclosingCurves (quad 0 '' A) {0}` with `loopWind γ' 0 = 0` such that NO continuous
single-speed lift `γ` (`quad 0 (γ t) = γ' t`) and NO continuous double-speed lift `γ`
(`quad 0 (γ s) = γ' (2 * s)`) encloses `{0}` in `closure (convexHull ℝ (γ '' [0, 1]))`. -/
public theorem exists_enclosingCurve_quad_zero_wind_no_enclosing_lift :
    let A : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 2}
    ∃ γ' : ℝ → ℂ,
      γ' ∈ enclosingCurves (quad 0 '' A) ({0} : Set ℂ) ∧
      (∀ t : ℝ, γ' (t + 1) = γ' t) ∧
      (∀ t : ℝ, HasDerivAt γ' (deriv γ' t) t) ∧
      Continuous (deriv γ') ∧
      loopWind γ' 0 = 0 ∧
      (∀ γ : ℝ → ℂ, ContinuousOn γ (Icc (0 : ℝ) 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, quad 0 (γ t) = γ' t) →
        (0 : ℂ) ∉ closure (convexHull ℝ (γ '' Icc (0 : ℝ) 1))) ∧
      (∀ γ : ℝ → ℂ, ContinuousOn γ (Icc (0 : ℝ) 1) →
        (∀ s ∈ Icc (0 : ℝ) 1, quad 0 (γ s) = γ' (2 * s)) →
        (0 : ℂ) ∉ closure (convexHull ℝ (γ '' Icc (0 : ℝ) 1))) := by
  intro A
  have hderiv_all : ∀ t : ℝ, HasDerivAt zeroWindArc
      (zeroWindArc t * (Complex.I * (((2 * Real.pi / 3 * (2 * Real.pi) : ℝ) * Real.cos (2 * Real.pi * t) : ℝ) : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s)) (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t :=
      (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h1
    have h3 := (h2.const_mul (2 * Real.pi / 3)).ofReal_comp.const_mul Complex.I
    have h4 := (Complex.hasDerivAt_exp _).comp t h3
    change HasDerivAt zeroWindArc _ t at h4
    convert h4 using 1
    unfold zeroWindArc; push_cast; ring
  have hderiv_cont : Continuous (deriv zeroWindArc) := by
    have heq : deriv zeroWindArc = fun t : ℝ ↦
        zeroWindArc t * (Complex.I * (((2 * Real.pi / 3 * (2 * Real.pi) : ℝ) * Real.cos (2 * Real.pi * t) : ℝ) : ℂ)) :=
      funext fun t ↦ (hderiv_all t).deriv
    rw [heq]; unfold zeroWindArc; fun_prop
  refine ⟨zeroWindArc, ?_, ?_, fun t ↦ by simpa [(hderiv_all t).deriv] using hderiv_all t, hderiv_cont, ?_, ?_, ?_⟩
  · -- `zeroWindArc ∈ enclosingCurves (quad 0 '' A) {0}`
    have hmaps : zeroWindArc '' Icc (0 : ℝ) 1 ⊆ quad 0 '' A := by
      rintro _ ⟨t, _, rfl⟩
      let u : ℂ := Complex.exp (Complex.I * (((Real.pi / 3 : ℝ) * Real.sin (2 * Real.pi * t) : ℝ) : ℂ))
      refine ⟨u, ?_, ?_⟩
      · have hun : ‖u‖ = 1 := by simp only [u, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        change (1 / 2 : ℝ) < ‖u‖ ∧ ‖u‖ < 2
        rw [hun]; constructor <;> norm_num
      · unfold quad zeroWindArc
        simp only [u, add_zero, sq, ← Complex.exp_add]
        congr 1; push_cast; ring
    have hclosed : zeroWindArc 0 = zeroWindArc 1 := by
      unfold zeroWindArc
      simp [Real.sin_zero, Real.sin_two_pi]
    refine ⟨hmaps, hclosed, fun t _ ↦ by simpa [(hderiv_all t).deriv] using hderiv_all t, hderiv_cont.continuousOn, ?_⟩
    intro x hx
    rw [mem_singleton_iff] at hx
    subst hx
    refine subset_closure ?_
    have hz0 : (1 : ℂ) ∈ zeroWindArc '' Icc (0 : ℝ) 1 := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [zeroWindArc]
    have hz1 : Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) ∈ zeroWindArc '' Icc (0 : ℝ) 1 := by
      refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      unfold zeroWindArc
      have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
      rw [harg, Real.sin_pi_div_two, mul_one]
    have hz2 : Complex.exp (Complex.I * ((-(2 * Real.pi / 3) : ℝ) : ℂ)) ∈ zeroWindArc '' Icc (0 : ℝ) 1 := by
      refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      unfold zeroWindArc
      have harg : 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi := by ring
      rw [harg, Real.sin_add_pi, Real.sin_pi_div_two]
      congr 1; push_cast; ring
    have hmem0 := subset_convexHull ℝ _ hz0
    have hmem1 := subset_convexHull ℝ _ hz1
    have hmem2 := subset_convexHull ℝ _ hz2
    have hmid : (1 / 2 : ℝ) • Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) +
        (1 / 2 : ℝ) • Complex.exp (Complex.I * ((-(2 * Real.pi / 3) : ℝ) : ℂ)) =
        ((-1 / 2 : ℝ) : ℂ) := by
      have he1 : Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
          Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) + Complex.sin ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]
      have he2 : Complex.exp (Complex.I * ((-(2 * Real.pi / 3) : ℝ) : ℂ)) =
          Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) - Complex.sin ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]
        push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
      rw [he1, he2, Complex.real_smul, Complex.real_smul]
      have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
      have hcosC : Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) = (-1 / 2 : ℂ) := by
        rw [← Complex.ofReal_cos, hcos]; push_cast; ring
      rw [hcosC]; push_cast; ring
    have hmem_mid : ((-1 / 2 : ℝ) : ℂ) ∈ convexHull ℝ (zeroWindArc '' Icc (0 : ℝ) 1) := by
      rw [← hmid]
      exact (convex_convexHull ℝ _) hmem1 hmem2 (by norm_num) (by norm_num) (by norm_num)
    have hzero : (0 : ℂ) = (1 / 3 : ℝ) • (1 : ℂ) + (2 / 3 : ℝ) • ((-1 / 2 : ℝ) : ℂ) := by
      rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
    rw [hzero]
    exact (convex_convexHull ℝ _) hmem0 hmem_mid (by norm_num) (by norm_num) (by norm_num)
  · intro t
    unfold zeroWindArc
    have harg : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi]
  · let L : ℝ → ℂ := fun t ↦ Complex.I * (((2 * Real.pi / 3 : ℝ) * Real.sin (2 * Real.pi * t) : ℝ) : ℂ)
    have hcont : ContinuousOn zeroWindArc (Icc (0 : ℝ) 1) := by unfold zeroWindArc; fun_prop
    have hclosed : zeroWindArc 0 = zeroWindArc 1 := by simp [zeroWindArc, Real.sin_two_pi]
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, zeroWindArc t ≠ 0 := fun t _ ↦ Complex.exp_ne_zero _
    have hL_cont : ContinuousOn L (Icc (0 : ℝ) 1) := by dsimp [L]; fun_prop
    have hL_exp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = zeroWindArc t - 0 := fun t _ ↦ by
      simp [L, zeroWindArc]
    have hL_diff : L 1 - L 0 = (0 : ℤ) * (2 * ↑Real.pi * Complex.I) := by
      simp [L]
    exact loopWind_eq_of_lift hcont hclosed hne hL_cont hL_exp hL_diff
  · intro γ hγ_cont hγ_lift
    exact not_zero_mem_closure_convexHull_of_sq_eq_zeroWindArc 1 hγ_cont
      (fun t ht ↦ by simpa using hγ_lift t ht)
  · intro γ hγ_cont hγ_lift
    exact not_zero_mem_closure_convexHull_of_sq_eq_zeroWindArc 2 hγ_cont hγ_lift

/-! ### 3. The `oddWindingCurves` family -/

/-- 1-periodic `C¹` curve in `A` with odd winding number around `w`. -/
public structure OddWindingCurve (A : Set ℂ) (w : ℂ) (γ : ℝ → ℂ) : Prop where
  periodic : ∀ t : ℝ, γ (t + 1) = γ t
  maps_to : ∀ t : ℝ, γ t ∈ A
  hasDeriv : ∀ t : ℝ, HasDerivAt γ (deriv γ t) t
  contDeriv : Continuous (deriv γ)
  oddWind : Odd (loopWind γ w)

/-- Family of 1-periodic `C¹` curves in `A` having odd winding number around `w`. -/
@[expose] public def oddWindingCurves (A : Set ℂ) (w : ℂ) : Set (ℝ → ℂ) :=
  {γ | OddWindingCurve A w γ}

public lemma oddWindingCurves_mono {A₁ A₂ : Set ℂ} {w : ℂ} (hA : A₁ ⊆ A₂) :
    oddWindingCurves A₁ w ⊆ oddWindingCurves A₂ w := fun _ hγ ↦
  ⟨hγ.periodic, fun t ↦ hA (hγ.maps_to t), hγ.hasDeriv, hγ.contDeriv, hγ.oddWind⟩

/-- Every curve in `oddWindingCurves A w` is an `EnclosingCurve A K` whenever `K` is
connected, `w ∈ K`, and `Disjoint K A`. -/
public theorem oddWindingCurves_subset_enclosingCurves {A K : Set ℂ} {w : ℂ}
    (hK_conn : IsConnected K) (hwK : w ∈ K) (hKA : Disjoint K A) :
    oddWindingCurves A w ⊆ enclosingCurves A K := by
  intro γ hγ
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ.hasDeriv t).continuousAt
  have hclosed : γ 0 = γ 1 := by simpa using (hγ.periodic 0).symm
  have hdisj : Disjoint K (γ '' Icc (0 : ℝ) 1) := by
    refine Set.disjoint_left.mpr fun x hxK hximg ↦ ?_
    obtain ⟨t, _, rfl⟩ := hximg
    exact Set.disjoint_left.mp hKA hxK (hγ.maps_to t)
  refine ⟨fun _ ⟨t, _, ht⟩ ↦ ht ▸ hγ.maps_to t, hclosed,
    fun t _ ↦ hγ.hasDeriv t, hγ.contDeriv.continuousOn, ?_⟩
  intro x hxK
  have hwind_eq : loopWind γ x = loopWind γ w :=
    loopWind_eq_of_isPreconnected hcont.continuousOn hclosed hdisj.subset_compl_right
      hK_conn.isPreconnected hxK hwK
  have hne0 : loopWind γ x ≠ 0 := by
    rw [hwind_eq]
    intro h0
    obtain ⟨m, hm⟩ := hγ.oddWind
    omega
  have hbdd := isBounded_connectedComponentIn_of_loopWind_ne_zero hcont.continuousOn hclosed
    (Set.disjoint_left.mp hdisj hxK) hne0
  exact boundedComponent_subset_closure_convexHull hbdd

/-- Every circle `circleCurve z s` of radius `s > 0` contained in `A` lies in `oddWindingCurves A z`. -/
public theorem circleCurve_mem_oddWindingCurves {A : Set ℂ} {z : ℂ} {s : ℝ}
    (hs : 0 < s) (hsph : sphere z s ⊆ A) :
    circleCurve z s ∈ oddWindingCurves A z := by
  have hderiv_circle : ∀ t : ℝ, HasDerivAt (circleCurve z s)
      ((s : ℂ) * (Complex.exp (((2 * Real.pi * t - Real.pi : ℝ) : ℂ) * Complex.I) *
        (2 * ↑Real.pi * Complex.I))) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u - Real.pi) (2 * Real.pi) t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 * Real.pi)).sub_const Real.pi
    have h2 : HasDerivAt (fun u : ℝ ↦ (((2 * Real.pi * u - Real.pi : ℝ) : ℂ) * Complex.I))
        ((2 * ↑Real.pi : ℂ) * Complex.I) t := by
      simpa using h1.ofReal_comp.mul_const Complex.I
    have h3 := ((Complex.hasDerivAt_exp _).comp t h2).const_mul (s : ℂ)
    have h4 := h3.const_add z
    exact h4
  refine ⟨?_, ?_, fun t ↦ by simpa [(hderiv_circle t).deriv] using hderiv_circle t, ?_, ?_⟩
  · intro t
    unfold circleCurve
    congr 1; congr 1
    have h1 : (((2 * Real.pi * (t + 1) - Real.pi : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * t - Real.pi : ℝ) : ℂ) * Complex.I) + 2 * ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · intro t
    refine hsph ?_
    rw [mem_sphere, dist_eq_norm]
    unfold circleCurve
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    have hexp : ‖Complex.exp (((2 * Real.pi * t - Real.pi : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    rw [hexp, mul_one]
  · have hderiv_eq : deriv (circleCurve z s) =
        fun t : ℝ ↦ (s : ℂ) * (Complex.exp (((2 * Real.pi * t - Real.pi : ℝ) : ℂ) * Complex.I) *
          (2 * ↑Real.pi * Complex.I)) := funext fun t ↦ (hderiv_circle t).deriv
    rw [hderiv_eq]; fun_prop
  · rw [loopWind_circleCurve z hs]
    exact odd_one

/-- **Unconditional round-annulus lower bound for `oddWindingCurves`**:
if `K ⊆ closedBall z r` and `ball z R ⊆ U` (`0 < r < R`), then
`ENNReal.ofReal (stdModulus r R) ≤ curveModulus (U \ K) (oddWindingCurves (U \ K) z)`. -/
public theorem stdModulus_le_curveModulus_oddWindingCurves {U K : Set ℂ} {z : ℂ} {r R : ℝ}
    (hr : 0 < r) (hR : r < R) (hK : K ⊆ closedBall z r) (hU : ball z R ⊆ U) :
    ENNReal.ofReal (stdModulus r R) ≤ curveModulus (U \ K) (oddWindingCurves (U \ K) z) := by
  rw [← curveModulus_roundAnnulus_eq_stdModulus z hr hR.le]
  refine curveModulus_mono ?_ ?_
  · intro w hw
    refine ⟨hU hw.2, fun hwK ↦ ?_⟩
    have := hK hwK
    rw [mem_closedBall] at this
    linarith [hw.1]
  · rintro _ ⟨s, ⟨hrs, hsR⟩, rfl⟩
    refine circleCurve_mem_oddWindingCurves (lt_trans hr hrs) ?_
    intro w hw
    rw [mem_sphere] at hw
    refine ⟨hU (by rw [mem_ball, hw]; exact hsR), fun hwK ↦ ?_⟩
    have := hK hwK
    rw [mem_closedBall, hw] at this
    linarith

/-- **Unconditional factor-2 pullback bound on `oddWindingCurves` under `quad c`**:
for any symmetric `A ⊆ ℂ` with `0 ∉ A`,
`curveModulus (quad c '' A) (oddWindingCurves (quad c '' A) c) ≤ 2 * curveModulus A (oddWindingCurves A 0)`. -/
public theorem curveModulus_quad_oddWindingCurves_le_two_mul {c : ℂ} {A : Set ℂ}
    (hA : MeasurableSet A) (hA0 : (0 : ℂ) ∉ A) (hAsym : ∀ z ∈ A, -z ∈ A) :
    curveModulus (quad c '' A) (oddWindingCurves (quad c '' A) c) ≤
      2 * curveModulus A (oddWindingCurves A 0) := by
  refine curveModulus_quad_le_two_mul_of_double_lift hA hA0 ?_
  intro γ' hγ'
  have hne : ∀ t : ℝ, γ' t ≠ c := by
    intro t heq
    obtain ⟨z, hzA, hqz⟩ := hγ'.maps_to t
    have hz2 : z ^ 2 = 0 := by
      have : z ^ 2 + c = c := hqz.trans heq
      linear_combination this
    exact hA0 ((sq_eq_zero_iff.mp hz2) ▸ hzA)
  obtain ⟨L, hL_exp, hL_deriv, hL_per⟩ :=
    exists_hasDerivAt_exp_lift_periodic hγ'.periodic hne hγ'.hasDeriv hγ'.contDeriv
  let α : ℝ → ℂ := fun t ↦ Complex.exp (L t / 2)
  let γ : ℝ → ℂ := fun s ↦ α (2 * s)
  have hα_sq : ∀ t : ℝ, (α t) ^ 2 = γ' t - c := fun t ↦ by
    simp only [α, sq, ← Complex.exp_add, add_halves, hL_exp t]
  have hα_quad : ∀ t : ℝ, quad c (α t) = γ' t := fun t ↦ by
    unfold quad; rw [hα_sq t]; ring
  have hα_ne0 : ∀ t : ℝ, α t ≠ 0 := fun t ↦ Complex.exp_ne_zero _
  have hα_mem : ∀ t : ℝ, α t ∈ A := by
    intro t
    obtain ⟨z, hzA, hqz⟩ := hγ'.maps_to t
    have hsq_eq : (α t) ^ 2 = z ^ 2 := by
      have : quad c (α t) = quad c z := (hα_quad t).trans hqz.symm
      simpa [quad] using this
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
    · exact heq ▸ hzA
    · exact hneg ▸ hAsym z hzA
  have hα_ant : ∀ t : ℝ, α (t + 1) = -α t := by
    intro t
    obtain ⟨k, hk⟩ := hγ'.oddWind
    have hL1 : L (t + 1) = L t + (loopWind γ' c : ℂ) * (2 * ↑Real.pi * Complex.I) :=
      eq_add_of_sub_eq' (hL_per t)
    have hhalf : L (t + 1) / 2 = L t / 2 + (k : ℂ) * (2 * ↑Real.pi * Complex.I) + ↑Real.pi * Complex.I := by
      rw [hL1, hk]; push_cast; ring
    simp only [α, hhalf, Complex.exp_add, Complex.exp_pi_mul_I]
    have hexp_k : Complex.exp ((k : ℂ) * (2 * ↑Real.pi * Complex.I)) = 1 :=
      Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp_k, mul_one, mul_neg_one]
  have hγ_ant : ∀ s : ℝ, γ (s + 1 / 2) = -γ s := fun s ↦ by
    show α (2 * (s + 1 / 2)) = -α (2 * s)
    have : 2 * (s + 1 / 2) = 2 * s + 1 := by ring
    rw [this, hα_ant]
  have hγ_per : ∀ s : ℝ, γ (s + 1) = γ s := fun s ↦ by
    have h1 : s + 1 = (s + 1 / 2) + 1 / 2 := by ring
    rw [h1, hγ_ant, hγ_ant, neg_neg]
  have hγ_mem : ∀ s : ℝ, γ s ∈ A := fun s ↦ hα_mem (2 * s)
  have hα_deriv : ∀ t : ℝ, HasDerivAt α (deriv γ' t / (2 * α t)) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ L s / 2) ((deriv γ' t / (γ' t - c)) / 2) t :=
      (hL_deriv t).div_const 2
    have h2 := (Complex.hasDerivAt_exp (L t / 2)).comp t h1
    have hval : α t * ((deriv γ' t / (γ' t - c)) / 2) = deriv γ' t / (2 * α t) := by
      have hne1 : α t ≠ 0 := hα_ne0 t
      rw [← hα_sq t]; field_simp [hne1]
    rwa [hval] at h2
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (deriv γ' (2 * s) / α (2 * s)) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s := by
      simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
    have h2 : HasDerivAt γ ((2 : ℝ) • (deriv γ' (2 * s) / (2 * α (2 * s)))) s :=
      (hα_deriv (2 * s)).scomp s h1
    have hval : (2 : ℝ) • (deriv γ' (2 * s) / (2 * α (2 * s))) = deriv γ' (2 * s) / α (2 * s) := by
      rw [Complex.real_smul]
      have hne1 : α (2 * s) ≠ 0 := hα_ne0 (2 * s)
      field_simp [hne1]; push_cast; ring
    rwa [hval] at h2
  have hγ_deriv_eq : ∀ s : ℝ, deriv γ s = deriv γ' (2 * s) / α (2 * s) :=
    fun s ↦ (hγ_deriv s).deriv
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ_deriv s).continuousAt
  have hα_cont : Continuous α := continuous_iff_continuousAt.mpr fun t ↦ (hα_deriv t).continuousAt
  have hγ_dcont : Continuous (deriv γ) := by
    rw [show deriv γ = fun s ↦ deriv γ' (2 * s) / α (2 * s) from funext hγ_deriv_eq]
    exact (hγ'.contDeriv.comp (continuous_const.mul continuous_id)).div
      (hα_cont.comp (continuous_const.mul continuous_id)) (fun s ↦ hα_ne0 (2 * s))
  have hγ_odd : Odd (loopWind γ 0) :=
    odd_loopWind_zero_of_antipodal hγ_cont.continuousOn (by simpa using (hγ_per 0).symm)
      (fun s _ ↦ hα_ne0 (2 * s)) (fun s _ ↦ hγ_ant s)
  have hγ_ow : γ ∈ oddWindingCurves A 0 :=
    ⟨hγ_per, hγ_mem, fun s ↦ by simpa [hγ_deriv_eq s] using hγ_deriv s, hγ_dcont, hγ_odd⟩
  refine ⟨γ, hγ_ow, hγ_cont.measurable, hγ_dcont.measurable, ?_, ?_, ?_⟩
  · intro t _
    exact ⟨hγ_mem (t / 2), hγ_ant (t / 2), hγ_mem (t / 2 + 1 / 2)⟩
  · intro t _
    show quad c (α (2 * (t / 2))) = γ' t
    have : 2 * (t / 2) = t := by ring
    rw [this, hα_quad t]
  · intro t _
    have ht2 : 2 * (t / 2) = t := by ring
    have h1 : ‖2 * γ (t / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2)‖) = ‖deriv γ' t‖ := by
      rw [hγ_deriv_eq (t / 2)]
      show ‖2 * α (2 * (t / 2))‖ * ((1 / 2 : ℝ) * ‖deriv γ' (2 * (t / 2)) / α (2 * (t / 2))‖) = ‖deriv γ' t‖
      rw [ht2, norm_mul, norm_div, Complex.norm_ofNat]
      have hne1 : ‖α t‖ ≠ 0 := norm_ne_zero_iff.mpr (hα_ne0 t)
      field_simp [hne1]
    have h2 : ‖2 * γ (t / 2 + 1 / 2)‖ * ((1 / 2 : ℝ) * ‖deriv γ (t / 2 + 1 / 2)‖) = ‖deriv γ' t‖ := by
      rw [hγ_ant (t / 2), hγ_deriv_eq (t / 2 + 1 / 2)]
      have ht3 : 2 * (t / 2 + 1 / 2) = t + 1 := by ring
      have hd_per : deriv γ' (t + 1) = deriv γ' t := by
        have hshift : (fun s ↦ γ' (s + 1)) = γ' := funext hγ'.periodic
        have hd1 : HasDerivAt (fun s ↦ γ' (s + 1)) (deriv γ' (t + 1)) t := by
          simpa [Function.comp_def] using (hγ'.hasDeriv (t + 1)).scomp t ((hasDerivAt_id' t).add_const (1 : ℝ))
        rw [hshift] at hd1
        exact hd1.deriv.symm
      show ‖2 * -α (2 * (t / 2))‖ * ((1 / 2 : ℝ) * ‖deriv γ' (2 * (t / 2 + 1 / 2)) / α (2 * (t / 2 + 1 / 2))‖) = ‖deriv γ' t‖
      rw [ht2, ht3, hd_per, hα_ant t, mul_neg, norm_neg, div_neg, norm_neg, norm_mul, norm_div, Complex.norm_ofNat]
      have hne1 : ‖α t‖ ≠ 0 := norm_ne_zero_iff.mpr (hα_ne0 t)
      field_simp [hne1]
    exact ⟨h1.symm, h2.symm⟩

/-! ### 4. Exact-domain two-term principal-nest modulus recurrence -/

/-- **Exact-domain two-term principal-nest modulus recurrence**:
combines `two_mul_outer_add_image_inner_le_two_mul_succ_of_odd_winding` with
`sdiff_closure_subset_image_iter_quad_yoccozInnerSubannulus` to replace the opaque image
domain `(quad c)^[r_{k+1}] '' (U_k \ closure Y_{k+2})` by `Y_k \ closure Y_{k+1}`.
Still assumes that each curve `γ'' ∈ Γ''` is 1-periodic `C¹` and that its canonical
`(quad c)^[r_{k+1} - 1]`-pullback has odd winding number around `c`. -/
public theorem two_mul_outer_add_prev_annulus_le_two_mul_succ_of_odd_winding
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (h0_succ2 : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 2))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    {Γ_out Γ'' : Set (ℝ → ℂ)}
    (hΓ_out : Γ_out ⊆ enclosingCurves
      (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
      (yoccozPrincipalSubpiece c angles R d₀ k))
    (hΓ'' : ∀ γ'' ∈ Γ'',
      (∀ t : ℝ, γ'' (t + 1) = γ'' t) ∧
      (∀ t : ℝ, γ'' t ∈
        yoccozPrincipalPiece c angles R d₀ k \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 1))) ∧
      (∀ t : ℝ, HasDerivAt γ'' (deriv γ'' t) t) ∧
      Continuous (deriv γ'') ∧
      Odd (loopWind (Function.invFunOn ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1) - 1])
        (quad c '' (yoccozPrincipalSubpiece c angles R d₀ k \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))) ∘ γ'') c)) :
    2 * curveModulus
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
        Γ_out +
      curveModulus
        (yoccozPrincipalPiece c angles R d₀ k \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 1)))
        Γ'' ≤
    2 * curveModulus (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
      (enclosingCurves (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
        (yoccozPrincipalPiece c angles R d₀ (k + 2))) := by
  have hcov := sdiff_closure_subset_image_iter_quad_yoccozInnerSubannulus
    h hang hsq hR hcut h0_succ2 hrec_succ
  have hmono : curveModulus
      (yoccozPrincipalPiece c angles R d₀ k \
        closure (yoccozPrincipalPiece c angles R d₀ (k + 1))) Γ'' ≤
      curveModulus
        ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1)] ''
          (yoccozPrincipalSubpiece c angles R d₀ k \
            closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))) Γ'' :=
    curveModulus_mono hcov Subset.rfl
  have hrec_bound := two_mul_outer_add_image_inner_le_two_mul_succ_of_odd_winding
    h hang hsq hR hcut h0_succ2 hrec_succ hΓ_out (fun γ'' hγ'' ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hΓ'' γ'' hγ''
      exact ⟨h1, fun t ↦ hcov (h2 t), h3, h4, h5⟩)
  exact (add_le_add le_rfl hmono).trans hrec_bound

end
end MandelbrotArea.Periods.Parapuzzle
