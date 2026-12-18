module

public import MandelbrotArea.PrincipalNestHolomorphicWinding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Central-cascade return-time bounds, critical-value pullback, and univalent transport

Advances goal:4f6cde68 (Avila-Moreira Theorem B.1) beyond PrincipalNestHolomorphicWinding.lean:

1. **Central-cascade orbit exit and return-time lower bound**:
   - iter_yoccozPrincipalPiece_not_mem_of_lt_returnTime: for 1 <= s < r_a,
     (quad c)^[s] maps Y_{a+1} disjointly from Y_a.
   - cascade_orbit_mem_annulus: along a maximal central cascade [a, b] with return time r_a,
     for every 1 <= m <= b - a + 1, (quad c)^[m * r_a] 0 in Y_{b + 1 - m} \ Y_{b + 2 - m}.
   - cascade_returnTime_gt: r_{b+1} > (b - a + 1) * r_a.

2. **Critical-value subpiece avoidance and outer-subannulus pullback**:
   - yoccozCvSubpiece: W_k = P_{d_k + r_{k+1} - r_k}((quad c)^[r_k] 0) = (quad c)^[r_k] '' U_k.
   - zero_not_mem_yoccozCvSubpiece: at every non-central return k, 0 not in W_k.
   - curveModulus_cv_le_two_mul_outer: pulls back oddWindingCurves (Y_k \ closure W_k) (f^[r_k] 0)
     by (quad c)^[r_k] onto Y_{k+1} \ closure U_k, giving
     M_odd(Y_k \ closure W_k, f^[r_k] 0) <= 2 * M_odd(Y_{k+1} \ closure U_k, 0).
   - cv_modulus_add_prev_le_two_mul_succ_oddWinding: combines with the self-closing recurrence
     from PrincipalNestHolomorphicWinding to yield
     M_odd(Y_k \ closure W_k, f^[r_k] 0) + M_odd(Y_k \ closure Y_{k+1}, 0) <= 2 * M_odd(Y_{k+1} \ closure Y_{k+2}, 0).

3. **Univalent cascade transport (no 2^{-L} decay across long central cascades)**:
   - curveModulus_oddWindingCurves_le_of_iter_quad_piece_inj: general univalent pullback
     inequality on oddWindingCurves for any critical-free iterate (quad c)^[m] on a Yoccoz piece.
   - cascade_univalent_cv_modulus_le: transports Y_b \ closure W_b univalently across
     all L = b - a >= 1 central steps to the top of the cascade around x_L = f^[(L + 1) * r_a] 0,
     with factor 1 (no 2^{-L} loss).
   - cascade_top_modulus_add_prev_le_two_mul_succ: combines univalent transport with the
     critical-value recurrence.

4. **Scale-invariant aspect-ratio reduction of hjump for zero area**:
   - volume_iInter_yoccozPrincipalPiece_eq_zero_of_cv_aspect_ratio: replaces fixed-radius
     ball containment with a scale-invariant aspect ratio lambda > 1 (allowing r_b -> 0) on the
     critical-value annulus Y_b \ closure W_b at non-central returns.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real BigOperators

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Renorm Renorm.Julia

/-! ### 1. Central-cascade orbit exit and return-time lower bound -/

/-- For 1 <= s < r_a, (quad c)^[s] maps Y_{a+1} disjointly from Y_a. -/
public theorem iter_yoccozPrincipalPiece_not_mem_of_lt_returnTime
    {c : ℂ} {angles : Finset ℂ} {R : ℝ} {d₀ a s : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R (yoccozPrincipalDepth c angles R d₀ (a + 1)))
    (hs1 : 1 ≤ s) (hsr : s < yoccozPrincipalReturnTime c angles R d₀ a)
    {z : ℂ} (hz : z ∈ yoccozPrincipalPiece c angles R d₀ (a + 1)) :
    (quad c)^[s] z ∉ yoccozPrincipalPiece c angles R d₀ a := by
  intro hmem
  set da := yoccozPrincipalDepth c angles R d₀ a
  set ra := yoccozPrincipalReturnTime c angles R d₀ a
  have hcut' : (0 : ℂ) ∈ yoccozCut c angles R (da + ra) := hcut
  have hz' : z ∈ yoccozPiece c angles R (da + ra) 0 := hz
  have hmap : (quad c)^[s] z ∈ yoccozPiece c angles R (da + ra - s) ((quad c)^[s] 0) :=
    mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R) (by omega) hcut' hz'
  have hnest : (quad c)^[s] z ∈ yoccozPiece c angles R da ((quad c)^[s] 0) :=
    yoccozPiece_nested c angles R (by omega) _ hmap
  have hfs_self : (quad c)^[s] 0 ∈ yoccozPiece c angles R da ((quad c)^[s] 0) := by
    have h0 := mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R) (k := s)
      (n := da + ra) (by omega) hcut' (mem_connectedComponentIn hcut')
    exact yoccozPiece_nested c angles R (by omega) _ h0
  have heq : yoccozPiece c angles R da ((quad c)^[s] 0) = yoccozPiece c angles R da 0 := by
    rcases yoccozPiece_laminar c angles R da ((quad c)^[s] 0) 0 with h_eq | hdisj
    · exact h_eq
    · exact False.elim ((Set.disjoint_left.mp hdisj) hnest hmem)
  have hret_s : (quad c)^[s] 0 ∈ yoccozPiece c angles R da 0 := heq ▸ hfs_self
  exact not_mem_of_lt_returnTime hs1 hsr hret_s

/-- Injectivity of (quad c)^[r_k - 1] on quad c '' Y_{k+1}. -/
public theorem injOn_iter_quad_image_yoccozPrincipalPiece_succ
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R (yoccozPrincipalDepth c angles R d₀ (k + 1)))
    (hrec : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k)) :
    InjOn ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ k - 1])
      (quad c '' yoccozPrincipalPiece c angles R d₀ (k + 1)) := by
  set dk := yoccozPrincipalDepth c angles R d₀ k
  set rk := yoccozPrincipalReturnTime c angles R d₀ k
  have hrk_pos : 1 ≤ rk := returnTime_pos hrec
  have h0_cut : (0 : ℂ) ∈ yoccozCut c angles R (dk + rk) := hcut
  have hc_cut : c ∈ yoccozCut c angles R (dk + rk - 1) := by
    have hpre := preimage_quad_yoccozCut h hang hsq hR (dk + rk - 1)
    have hsub : dk + rk - 1 + 1 = dk + rk := by omega
    rw [hsub] at hpre
    have hmem : (0 : ℂ) ∈ quad c ⁻¹' yoccozCut c angles R (dk + rk - 1) :=
      (Set.ext_iff.mp hpre 0).mpr h0_cut
    simpa [quad] using hmem
  have himg_sub : quad c '' yoccozPrincipalPiece c angles R d₀ (k + 1) ⊆
      yoccozPiece c angles R (dk + rk - 1) c := by
    have hq0 : quad c 0 = c := by simp [quad]
    rintro _ ⟨z, hz, rfl⟩
    have hmap := mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R)
      (k := 1) (n := dk + rk) (by omega) h0_cut hz
    simpa [hq0] using hmap
  refine (injOn_iter_quad_yoccozPiece_of_orbit_zero_not_mem h hang hsq hR (rk - 1) (dk + rk - 1)
    (by omega) c hc_cut ?_).mono himg_sub
  intro j hj h0_mem
  have hiter_c : (quad c)^[j] c = (quad c)^[j + 1] 0 := by
    calc (quad c)^[j] c = (quad c)^[j] (quad c 0) := by simp [quad]
      _ = (quad c)^[j + 1] 0 := (Function.iterate_succ_apply (quad c) j 0).symm
  rw [hiter_c] at h0_mem
  have hdepth_eq : dk + rk - 1 - j = dk + rk - (j + 1) := by omega
  rw [hdepth_eq] at h0_mem
  have hfj_self : (quad c)^[j + 1] 0 ∈ yoccozPiece c angles R (dk + rk - (j + 1)) ((quad c)^[j + 1] 0) :=
    mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R) (by omega) h0_cut
      (mem_connectedComponentIn h0_cut)
  have h0_cut_d : (0 : ℂ) ∈ yoccozCut c angles R (dk + rk - (j + 1)) :=
    puzzleCut_antitone _ _ _ (by omega) h0_cut
  have h0_self : (0 : ℂ) ∈ yoccozPiece c angles R (dk + rk - (j + 1)) 0 :=
    mem_connectedComponentIn h0_cut_d
  have heq : yoccozPiece c angles R (dk + rk - (j + 1)) ((quad c)^[j + 1] 0) =
      yoccozPiece c angles R (dk + rk - (j + 1)) 0 := by
    rcases yoccozPiece_laminar c angles R (dk + rk - (j + 1)) ((quad c)^[j + 1] 0) 0 with h1 | hdisj
    · exact h1
    · exact False.elim ((Set.disjoint_left.mp hdisj) h0_mem h0_self)
  have hfj_in_0 : (quad c)^[j + 1] 0 ∈ yoccozPiece c angles R (dk + rk - (j + 1)) 0 :=
    heq ▸ hfj_self
  have hfj_in_Yk : (quad c)^[j + 1] 0 ∈ yoccozPiece c angles R dk 0 :=
    yoccozPiece_nested c angles R (show dk ≤ dk + rk - (j + 1) by omega) 0 hfj_in_0
  exact not_mem_of_lt_returnTime (k := j + 1) (by omega) (show j + 1 < rk by omega) hfj_in_Yk

/-- Surjectivity (quad c)^[r_k] '' Y_{k+1} = Y_k. -/
public theorem image_iter_quad_yoccozPrincipalPiece_succ
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R (yoccozPrincipalDepth c angles R d₀ (k + 1)))
    (hrec : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k)) :
    (quad c)^[yoccozPrincipalReturnTime c angles R d₀ k] ''
        yoccozPrincipalPiece c angles R d₀ (k + 1) =
      yoccozPrincipalPiece c angles R d₀ k := by
  set dk := yoccozPrincipalDepth c angles R d₀ k
  set rk := yoccozPrincipalReturnTime c angles R d₀ k
  have himg := image_iter_quad_yoccozPiece h hang hsq hR (n := dk + rk) (k := rk)
    (Nat.le_add_left rk dk) hcut
  have hsub : dk + rk - rk = dk := by omega
  rw [hsub] at himg
  change (quad c)^[rk] '' yoccozPiece c angles R (dk + rk) 0 = yoccozPiece c angles R dk 0
  rw [himg]
  have hret : (quad c)^[rk] 0 ∈ yoccozPiece c angles R dk 0 := firstReturn_mem hrec
  exact (connectedComponentIn_eq hret).symm

/-- Along a central cascade [a, b] with common return time r_a, the iterate (quad c)^[m * r_a] 0
walks outward one principal annulus per step: for every 1 <= m <= b - a + 1,
(quad c)^[m * r_a] 0 in Y_{b + 1 - m} \ Y_{b + 2 - m}. -/
public theorem cascade_orbit_mem_annulus
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ a b : ℕ}
    (hcut : ∀ k, a ≤ k → k ≤ b →
      (0 : ℂ) ∈ yoccozCut c angles R (yoccozPrincipalDepth c angles R d₀ (k + 1)))
    (hrec : ∀ k, (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k))
    (hcasc : IsCentralCascade (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 a b) :
    ∀ m, 1 ≤ m → m ≤ b - a + 1 →
      (quad c)^[m * yoccozPrincipalReturnTime c angles R d₀ a] 0 ∈
        yoccozPrincipalPiece c angles R d₀ (b + 1 - m) \
          yoccozPrincipalPiece c angles R d₀ (b + 2 - m) := by
  have hconst := (principalReturnTime_const_on_cascade hrec hcasc).1
  set ra := yoccozPrincipalReturnTime c angles R d₀ a
  intro m hm1 hmb
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hrb : yoccozPrincipalReturnTime c angles R d₀ b = ra := hconst b hcasc.1 le_rfl
      rw [show 0 + 1 = 1 by rfl, one_mul, show b + 1 - 1 = b by omega, show b + 2 - 1 = b + 1 by omega]
      refine ⟨?_, ?_⟩
      · rw [← hrb]; exact firstReturn_mem (hrec b)
      · intro hmem
        apply hcasc.2.2
        change (quad c)^[yoccozPrincipalReturnTime c angles R d₀ b] 0 ∈
          yoccozPrincipalPiece c angles R d₀ (b + 1)
        rw [hrb]; exact hmem
    · have hm1' : 1 ≤ m := by omega
      have hprev := ih hm1' (by omega)
      set k := b - m
      have hka : a ≤ k := by omega
      have hkb : k < b := by omega
      have hk1 : b + 1 - m = k + 1 := by omega
      have hk2 : b + 2 - m = k + 2 := by omega
      have hk0 : b + 1 - (m + 1) = k := by omega
      have hk1' : b + 2 - (m + 1) = k + 1 := by omega
      rw [hk1, hk2] at hprev
      rw [hk0, hk1']
      have hrk : yoccozPrincipalReturnTime c angles R d₀ k = ra := hconst k hka (by omega)
      have hrk1 : yoccozPrincipalReturnTime c angles R d₀ (k + 1) = ra := hconst (k + 1) (by omega) (by omega)
      have hiter_eq : (quad c)^[(m + 1) * ra] 0 = (quad c)^[ra] ((quad c)^[m * ra] 0) := by
        rw [show (m + 1) * ra = ra + m * ra by ring, Function.iterate_add_apply]
      rw [hiter_eq]
      refine ⟨?_, ?_⟩
      · have hmap := mapsTo_iterate_yoccozPrincipalPiece (hcut k hka (by omega)) (hrec k) hprev.1
        rwa [hrk] at hmap
      · intro hmem_k1
        have himg_k1 : (quad c)^[ra] '' yoccozPrincipalPiece c angles R d₀ (k + 2) =
            yoccozPrincipalPiece c angles R d₀ (k + 1) := by
          rw [← hrk1]
          exact image_iter_quad_yoccozPrincipalPiece_succ h hang hsq hR
            (hcut (k + 1) (by omega) (by omega)) (hrec (k + 1))
        obtain ⟨w, hw_k2, hw_eq⟩ := (Set.ext_iff.mp himg_k1 _).mpr hmem_k1
        have hw_k1 : w ∈ yoccozPrincipalPiece c angles R d₀ (k + 1) :=
          principalPiece_antitone _ _ _ _ _ (Nat.le_succ (k + 1)) hw_k2
        have hinj : InjOn ((quad c)^[ra - 1])
            (quad c '' yoccozPrincipalPiece c angles R d₀ (k + 1)) := by
          rw [← hrk]
          exact injOn_iter_quad_image_yoccozPrincipalPiece_succ h hang hsq hR
            (hcut k hka (by omega)) (hrec k)
        have hra_pos : 1 ≤ ra := returnTime_pos (hrec a)
        have hcomp : ∀ z, (quad c)^[ra - 1] (quad c z) = (quad c)^[ra] z := fun z ↦ by
          have hr' : ra = (ra - 1) + 1 := by omega
          conv_rhs => rw [hr', Function.iterate_succ_apply]
        have hq_eq : quad c w = quad c ((quad c)^[m * ra] 0) :=
          hinj ⟨w, hw_k1, rfl⟩ ⟨(quad c)^[m * ra] 0, hprev.1, rfl⟩
            (by rw [hcomp, hcomp, hw_eq])
        have hsq_eq : w ^ 2 = ((quad c)^[m * ra] 0) ^ 2 := by
          unfold quad at hq_eq; exact add_right_cancel hq_eq
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
        · exact hprev.2 (heq ▸ hw_k2)
        · have hd2_pos : 1 ≤ yoccozPrincipalDepth c angles R d₀ (k + 2) := by
            have : yoccozPrincipalDepth c angles R d₀ (k + 2) =
                yoccozPrincipalDepth c angles R d₀ (k + 1) + ra := by rw [← hrk1]; rfl
            omega
          have hneg_mem : -w ∈ yoccozPrincipalPiece c angles R d₀ (k + 2) :=
            neg_mem_yoccozPiece_zero h hang hsq hd2_pos hw_k2
          have hx_eq : (quad c)^[m * ra] 0 = -w := by rw [hneg, neg_neg]
          exact hprev.2 (hx_eq ▸ hneg_mem)

/-- **Unconditional central-cascade return-time lower bound**:
across a maximal central cascade [a, b] of length L = b - a, the next return time satisfies
r_{b+1} > (b - a + 1) * r_a. -/
public theorem cascade_returnTime_gt
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ a b : ℕ}
    (hcut : ∀ k, a ≤ k → k ≤ b →
      (0 : ℂ) ∈ yoccozCut c angles R (yoccozPrincipalDepth c angles R d₀ (k + 1)))
    (hrec : ∀ k, (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k))
    (hcasc : IsCentralCascade (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 a b) :
    (b - a + 1) * yoccozPrincipalReturnTime c angles R d₀ a <
      yoccozPrincipalReturnTime c angles R d₀ (b + 1) := by
  set ra := yoccozPrincipalReturnTime c angles R d₀ a
  set rb1 := yoccozPrincipalReturnTime c angles R d₀ (b + 1)
  have hra_pos : 1 ≤ ra := returnTime_pos (hrec a)
  have hrb1_pos : 1 ≤ rb1 := returnTime_pos (hrec (b + 1))
  by_contra hle
  push Not at hle
  have hret_mem : (quad c)^[rb1] 0 ∈ yoccozPrincipalPiece c angles R d₀ (b + 1) :=
    firstReturn_mem (hrec (b + 1))
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = rb1 / ra := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = rb1 % ra := ⟨_, rfl⟩
  have hdiv : rb1 = q * ra + s := by
    have hdm := Nat.div_add_mod rb1 ra
    rw [← hq_def, ← hs_def] at hdm
    linarith [mul_comm ra q]
  have hs_lt : s < ra := by rw [hs_def]; exact Nat.mod_lt rb1 (by omega)
  by_cases hs0 : s = 0
  · have hq1 : 1 ≤ q := by
      by_contra hq0
      have hq0' : q = 0 := by omega
      rw [hq0', hs0] at hdiv; simp at hdiv; omega
    have hqb : q ≤ b - a + 1 := by
      have : q * ra ≤ (b - a + 1) * ra := by rw [hs0] at hdiv; linarith
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have horb := cascade_orbit_mem_annulus h hang hsq hR hcut hrec hcasc q hq1 hqb
    rw [show rb1 = q * ra by rw [hs0] at hdiv; omega] at hret_mem
    have hsub : yoccozPrincipalPiece c angles R d₀ (b + 1) ⊆
        yoccozPrincipalPiece c angles R d₀ (b + 2 - q) :=
      principalPiece_antitone _ _ _ _ _ (by omega)
    exact horb.2 (hsub hret_mem)
  · have hs1 : 1 ≤ s := by omega
    by_cases hq0 : q = 0
    · have hrb1_eq : rb1 = s := by rw [hdiv, hq0]; simp
      rw [hrb1_eq] at hret_mem
      have hmem_a : (quad c)^[s] 0 ∈ yoccozPrincipalPiece c angles R d₀ a :=
        principalPiece_antitone _ _ _ _ _ (Nat.le_succ_of_le hcasc.1) hret_mem
      exact not_mem_of_lt_returnTime hs1 hs_lt hmem_a
    · have hq1 : 1 ≤ q := by omega
      have hqb : q ≤ b - a := by
        by_contra hgt
        have h1 : b - a + 1 ≤ q := by omega
        have h2 : (b - a + 1) * ra ≤ q * ra := Nat.mul_le_mul_right ra h1
        have h3 : (b - a + 1) * ra < rb1 := by linarith
        omega
      have horb := cascade_orbit_mem_annulus h hang hsq hR hcut hrec hcasc q hq1 (by omega)
      have hmem_a1 : (quad c)^[q * ra] 0 ∈ yoccozPrincipalPiece c angles R d₀ (a + 1) :=
        principalPiece_antitone _ _ _ _ _ (by omega) horb.1
      have hnot_a : (quad c)^[s] ((quad c)^[q * ra] 0) ∉ yoccozPrincipalPiece c angles R d₀ a :=
        iter_yoccozPrincipalPiece_not_mem_of_lt_returnTime (hcut a le_rfl hcasc.1) hs1 hs_lt hmem_a1
      have hiter_eq : (quad c)^[s] ((quad c)^[q * ra] 0) = (quad c)^[rb1] 0 := by
        rw [← Function.iterate_add_apply, show s + q * ra = rb1 by linarith]
      rw [hiter_eq] at hnot_a
      exact hnot_a (principalPiece_antitone _ _ _ _ _ (by omega) hret_mem)

/-! ### 2. Critical-value subpiece avoidance and outer-subannulus pullback -/

/-- Critical-value image subpiece W_k = P_{d_k + r_{k+1} - r_k}((quad c)^[r_k] 0) = (quad c)^[r_k] '' U_k. -/
@[expose] public def yoccozCvSubpiece (c : ℂ) (angles : Finset ℂ) (R : ℝ) (d₀ k : ℕ) : Set ℂ :=
  yoccozPiece c angles R
    (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1) -
      yoccozPrincipalReturnTime c angles R d₀ k)
    ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ k] 0)

public lemma isOpen_yoccozCvSubpiece {c : ℂ} {angles : Finset ℂ}
    (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1) (R : ℝ) (d₀ k : ℕ) :
    IsOpen (yoccozCvSubpiece c angles R d₀ k) :=
  isOpen_yoccozPiece h hang R _ _

/-- At every non-central return k, the critical-value subpiece W_k = (quad c)^[r_k] '' U_k
does NOT contain 0. -/
public theorem zero_not_mem_yoccozCvSubpiece {c : ℂ} {angles : Finset ℂ} {R : ℝ} {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (hrec : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    (hnc : ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k) :
    (0 : ℂ) ∉ yoccozCvSubpiece c angles R d₀ k := by
  intro h0_mem
  set dk := yoccozPrincipalDepth c angles R d₀ k
  set rk := yoccozPrincipalReturnTime c angles R d₀ k
  set r1 := yoccozPrincipalReturnTime c angles R d₀ (k + 1)
  have hlt : rk < r1 := (not_isCentralReturn_iff_returnTime_lt hrec hrec_succ).mp hnc
  set m := r1 - rk
  have hm1 : 1 ≤ m := by omega
  have hdepth_eq : dk + r1 - rk = dk + m := by omega
  change (0 : ℂ) ∈ yoccozPiece c angles R (dk + r1 - rk) ((quad c)^[rk] 0) at h0_mem
  rw [hdepth_eq] at h0_mem
  have hfk_self : (quad c)^[rk] 0 ∈ yoccozPiece c angles R (dk + m) ((quad c)^[rk] 0) := by
    have h := mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R) (k := rk)
      (n := dk + r1) (by omega) hcut (mem_connectedComponentIn hcut)
    rwa [hdepth_eq] at h
  have h0_cut_m : (0 : ℂ) ∈ yoccozCut c angles R (dk + m) :=
    puzzleCut_antitone _ _ _ (by omega) hcut
  have h0_self : (0 : ℂ) ∈ yoccozPiece c angles R (dk + m) 0 := mem_connectedComponentIn h0_cut_m
  have heq : yoccozPiece c angles R (dk + m) ((quad c)^[rk] 0) = yoccozPiece c angles R (dk + m) 0 := by
    rcases yoccozPiece_laminar c angles R (dk + m) ((quad c)^[rk] 0) 0 with h1 | hdisj
    · exact h1
    · exact False.elim ((Set.disjoint_left.mp hdisj) h0_mem h0_self)
  have hfk_in_0 : (quad c)^[rk] 0 ∈ yoccozPiece c angles R (dk + m) 0 := heq ▸ hfk_self
  by_cases hm_rk : rk ≤ m
  · have hfk_in_Y1 : (quad c)^[rk] 0 ∈ yoccozPiece c angles R (dk + rk) 0 :=
      yoccozPiece_nested c angles R (by omega) 0 hfk_in_0
    exact hnc hfk_in_Y1
  · have hm_lt : m < rk := by omega
    have hmap_m := mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R) (k := m)
      (n := dk + m) (by omega) h0_cut_m hfk_in_0
    rw [show dk + m - m = dk by omega, ← Function.iterate_add_apply,
        show m + rk = r1 by omega] at hmap_m
    have hr1_in_Yk : (quad c)^[r1] 0 ∈ yoccozPiece c angles R dk 0 :=
      principalPiece_antitone _ _ _ _ _ (Nat.le_succ k) (firstReturn_mem hrec_succ)
    have hfm_self : (quad c)^[m] 0 ∈ yoccozPiece c angles R dk ((quad c)^[m] 0) := by
      have h := mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R) (k := m)
        (n := dk + m) (by omega) h0_cut_m (mem_connectedComponentIn h0_cut_m)
      rwa [show dk + m - m = dk by omega] at h
    have heq_k : yoccozPiece c angles R dk ((quad c)^[m] 0) = yoccozPiece c angles R dk 0 := by
      rcases yoccozPiece_laminar c angles R dk ((quad c)^[m] 0) 0 with h1 | hdisj
      · exact h1
      · exact False.elim ((Set.disjoint_left.mp hdisj) hmap_m hr1_in_Yk)
    have hfm_in_Yk : (quad c)^[m] 0 ∈ yoccozPiece c angles R dk 0 := heq_k ▸ hfm_self
    exact not_mem_of_lt_returnTime hm1 hm_lt hfm_in_Yk

/-- Surjectivity (quad c)^[r_k] '' U_k = W_k. -/
public theorem image_iter_quad_yoccozPrincipalSubpiece_at_rk
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1))) :
    (quad c)^[yoccozPrincipalReturnTime c angles R d₀ k] ''
        yoccozPrincipalSubpiece c angles R d₀ k =
      yoccozCvSubpiece c angles R d₀ k := by
  have hle : yoccozPrincipalReturnTime c angles R d₀ k ≤
      yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1) := by
    have hmono : yoccozPrincipalReturnTime c angles R d₀ k ≤
        yoccozPrincipalReturnTime c angles R d₀ (k + 1) :=
      principalReturnTime_mono (Nat.le_succ k) hrec_succ
    omega
  exact image_iter_quad_yoccozPiece h hang hsq hR hle hcut

/-- Covering of the critical-value annulus Y_k \ closure W_k by (quad c)^[r_k] '' (Y_{k+1} \ closure U_k). -/
public theorem sdiff_closure_yoccozCvSubpiece_subset_image
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (hrec : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1))) :
    yoccozPrincipalPiece c angles R d₀ k \ closure (yoccozCvSubpiece c angles R d₀ k) ⊆
      (quad c)^[yoccozPrincipalReturnTime c angles R d₀ k] ''
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \
          closure (yoccozPrincipalSubpiece c angles R d₀ k)) := by
  intro y ⟨hy_Yk, hy_not⟩
  have hle_d : yoccozPrincipalDepth c angles R d₀ (k + 1) ≤
      yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1) := by
    have hmono : yoccozPrincipalReturnTime c angles R d₀ k ≤
        yoccozPrincipalReturnTime c angles R d₀ (k + 1) :=
      principalReturnTime_mono (Nat.le_succ k) hrec_succ
    change yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ k ≤ _
    omega
  have hcut1 : (0 : ℂ) ∈ yoccozCut c angles R (yoccozPrincipalDepth c angles R d₀ (k + 1)) :=
    puzzleCut_antitone _ _ _ hle_d hcut
  have himg_Y := image_iter_quad_yoccozPrincipalPiece_succ h hang hsq hR hcut1 hrec
  obtain ⟨z, hz_Y1, hz_eq⟩ := (Set.ext_iff.mp himg_Y y).mpr hy_Yk
  refine ⟨z, ⟨hz_Y1, fun hz_cl ↦ hy_not ?_⟩, hz_eq⟩
  have hcont : Continuous ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ k]) :=
    (continuous_quad c).iterate _
  have hcl_sub : (quad c)^[yoccozPrincipalReturnTime c angles R d₀ k] ''
      closure (yoccozPrincipalSubpiece c angles R d₀ k) ⊆
      closure (yoccozCvSubpiece c angles R d₀ k) := by
    rw [← image_iter_quad_yoccozPrincipalSubpiece_at_rk h hang hsq hR hcut hrec_succ]
    exact image_closure_subset_closure_image hcont
  exact hcl_sub ⟨z, hz_cl, hz_eq⟩

/-- **Critical-value outer-subannulus modulus pullback**:
at any level k, the odd-winding modulus of the critical-value annulus Y_k \ closure W_k
around (quad c)^[r_k] 0 is bounded by twice the odd-winding modulus of the outer subannulus
Y_{k+1} \ closure U_k around 0. -/
public theorem curveModulus_cv_le_two_mul_outer
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (h0_succ : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 1))
    (h0_sub : (0 : ℂ) ∈ yoccozPrincipalSubpiece c angles R d₀ k)
    (hrec : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1))) :
    curveModulus
        (yoccozPrincipalPiece c angles R d₀ k \ closure (yoccozCvSubpiece c angles R d₀ k))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ k \ closure (yoccozCvSubpiece c angles R d₀ k))
          ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ k] 0)) ≤
    2 * curveModulus
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \
          closure (yoccozPrincipalSubpiece c angles R d₀ k))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \
            closure (yoccozPrincipalSubpiece c angles R d₀ k)) 0) := by
  set Y_k := yoccozPrincipalPiece c angles R d₀ k
  set Y_1 := yoccozPrincipalPiece c angles R d₀ (k + 1)
  set U_k := yoccozPrincipalSubpiece c angles R d₀ k
  set W_k := yoccozCvSubpiece c angles R d₀ k
  set rk := yoccozPrincipalReturnTime c angles R d₀ k
  set w₀ : ℂ := (quad c)^[rk] 0
  set O_open := Y_1 \ closure U_k
  set g : ℂ → ℂ := (quad c)^[rk - 1]
  have hrk_pos : 1 ≤ rk := returnTime_pos hrec
  have hle_d : yoccozPrincipalDepth c angles R d₀ (k + 1) ≤
      yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1) := by
    have hmono : rk ≤ yoccozPrincipalReturnTime c angles R d₀ (k + 1) :=
      principalReturnTime_mono (Nat.le_succ k) hrec_succ
    change yoccozPrincipalDepth c angles R d₀ k + rk ≤ _
    omega
  have hcut1 : (0 : ℂ) ∈ yoccozCut c angles R (yoccozPrincipalDepth c angles R d₀ (k + 1)) :=
    puzzleCut_antitone _ _ _ hle_d hcut
  have hcomp_g : ∀ z, g (quad c z) = (quad c)^[rk] z := fun z ↦ by
    have hr' : rk = (rk - 1) + 1 := by omega
    conv_rhs => rw [hr', Function.iterate_succ_apply]
  have hO_open : IsOpen O_open :=
    (isOpen_yoccozPrincipalPiece h hang R d₀ (k + 1)).sdiff isClosed_closure
  have hqO_open : IsOpen (quad c '' O_open) := isOpen_image_quad c hO_open
  have hV_open : IsOpen (quad c '' Y_1) :=
    isOpen_image_quad c (isOpen_yoccozPrincipalPiece h hang R d₀ (k + 1))
  have hV_img : g '' (quad c '' Y_1) = Y_k := by
    rw [← Set.image_comp, show g ∘ quad c = (quad c)^[rk] from funext hcomp_g]
    exact image_iter_quad_yoccozPrincipalPiece_succ h hang hsq hR hcut1 hrec
  have hg_inj_V : InjOn g (quad c '' Y_1) :=
    injOn_iter_quad_image_yoccozPrincipalPiece_succ h hang hsq hR hcut1 hrec
  have hg_inj : InjOn g (quad c '' O_open) :=
    hg_inj_V.mono (Set.image_mono sdiff_subset)
  have hg_deriv : ∀ w ∈ quad c '' Y_1, HasDerivAt g (deriv g w) w := fun w _ ↦ by
    have hd := hasDerivAt_iter_quad c (rk - 1) w
    simpa [g, hd.deriv] using hd
  have hdg_cont : Continuous (deriv g) := by
    rw [show deriv g = fun z ↦ ∏ j ∈ Finset.range (rk - 1), 2 * (quad c)^[j] z from
      funext fun z ↦ (hasDerivAt_iter_quad c (rk - 1) z).deriv]
    exact continuous_iter_quad_deriv c (rk - 1)
  have hg'_ne_V : ∀ w ∈ quad c '' Y_1, deriv g w ≠ 0 := by
    rintro w ⟨z, hzY, rfl⟩
    refine deriv_iter_quad_ne_zero_of_orbit_ne_zero fun j hj ↦ ?_
    have hiter : (quad c)^[j] (quad c z) = (quad c)^[j + 1] z := (Function.iterate_succ_apply _ _ _).symm
    rw [hiter]
    exact zero_not_mem_iter_yoccozPrincipalPiece hcut1 (by omega) (by omega) hzY
  have hg'_ne : ∀ w ∈ quad c '' O_open, deriv g w ≠ 0 :=
    fun w hw ↦ hg'_ne_V w (Set.image_mono sdiff_subset hw)
  have hcov := sdiff_closure_yoccozCvSubpiece_subset_image h hang hsq hR hcut hrec hrec_succ
  have himg_O : (quad c)^[rk] '' O_open = g '' (quad c '' O_open) := by
    rw [← Set.image_comp, show g ∘ quad c = (quad c)^[rk] from funext hcomp_g]
  have hstep1 : curveModulus (Y_k \ closure W_k) (oddWindingCurves (Y_k \ closure W_k) w₀) ≤
      curveModulus (g '' (quad c '' O_open)) (oddWindingCurves (Y_k \ closure W_k) w₀) :=
    curveModulus_mono (himg_O ▸ hcov) Subset.rfl
  let h_inv : ℂ → ℂ := Function.invFunOn g (quad c '' Y_1)
  have hh_deriv : ∀ y ∈ Y_k, HasDerivAt h_inv (deriv g (h_inv y))⁻¹ y := fun y hy ↦
    hasDerivAt_invFunOn_of_open_holomorphic_inj hV_open hg_deriv hg_inj_V hg'_ne_V (hV_img.symm ▸ hy)
  have hh_diff : DifferentiableOn ℂ h_inv Y_k := fun y hy ↦
    (hh_deriv y hy).differentiableAt.differentiableWithinAt
  have hh_inj : InjOn h_inv Y_k := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hy₁' : y₁ ∈ g '' (quad c '' Y_1) := hV_img.symm ▸ hy₁
    have hy₂' : y₂ ∈ g '' (quad c '' Y_1) := hV_img.symm ▸ hy₂
    have h1 : g (h_inv y₁) = y₁ := Function.invFunOn_eq hy₁'
    have h2 : g (h_inv y₂) = y₂ := Function.invFunOn_eq hy₂'
    rw [← h1, ← h2, heq]
  have hc_mem : c ∈ quad c '' Y_1 := ⟨0, h0_succ, by simp [quad]⟩
  have hgc : g c = w₀ := by
    have : quad c 0 = c := by simp [quad]
    rw [← this, hcomp_g]
  have hw₀_Wk : w₀ ∈ W_k := by
    change (quad c)^[rk] 0 ∈ yoccozCvSubpiece c angles R d₀ k
    rw [← image_iter_quad_yoccozPrincipalSubpiece_at_rk h hang hsq hR hcut hrec_succ]
    exact ⟨0, h0_sub, rfl⟩
  have hw₀_Yk : w₀ ∈ Y_k := firstReturn_mem hrec
  have hh_w0 : h_inv w₀ = c := by
    have h1 : h_inv (g c) = c := hg_inj_V (Function.invFunOn_mem ⟨c, hc_mem, rfl⟩) hc_mem
      (Function.invFunOn_eq ⟨c, hc_mem, rfl⟩)
    rwa [hgc] at h1
  have hh'_w0 : deriv h_inv w₀ ≠ 0 := by
    rw [(hh_deriv w₀ hw₀_Yk).deriv, hh_w0]
    exact inv_ne_zero (hg'_ne_V c hc_mem)
  have hstep2 :
      curveModulus (g '' (quad c '' O_open)) (oddWindingCurves (Y_k \ closure W_k) w₀) ≤
        curveModulus (quad c '' O_open) (oddWindingCurves (quad c '' O_open) c) := by
    refine curveModulus_le_of_holomorphic_inj_lift hqO_open.measurableSet
      (fun w hw ↦ hg_deriv w (Set.image_mono sdiff_subset hw))
      hdg_cont.measurable hg_inj hg'_ne ?_
    intro γ'' hγ''
    let α : ℝ → ℂ := Function.invFunOn g (quad c '' O_open) ∘ γ''
    have hcl : γ'' 0 = γ'' 1 := by simpa using (hγ''.periodic 0).symm
    have hmem_t : ∀ t : ℝ, γ'' t ∈ g '' (quad c '' O_open) := fun t ↦
      himg_O ▸ hcov (hγ''.maps_to t)
    have hα_maps : ∀ t : ℝ, α t ∈ quad c '' O_open := fun t ↦ Function.invFunOn_mem (hmem_t t)
    have hα_per : ∀ t : ℝ, α (t + 1) = α t := fun t ↦ by
      simp [α, Function.comp_def, hγ''.periodic t]
    have hα_deriv : ∀ t : ℝ, HasDerivAt α ((deriv g (α t))⁻¹ * deriv γ'' t) t := fun t ↦ by
      have hinv := hasDerivAt_invFunOn_of_open_holomorphic_inj hqO_open
        (fun w hw ↦ hg_deriv w (Set.image_mono sdiff_subset hw)) hg_inj hg'_ne (hmem_t t)
      have hc := hinv.scomp t (hγ''.hasDeriv t)
      rw [smul_eq_mul, mul_comm] at hc
      exact hc
    have hα_cont : Continuous α :=
      continuous_iff_continuousAt.mpr fun t ↦ (hα_deriv t).continuousAt
    have hα_cont_d : Continuous (deriv α) := by
      have heq : deriv α = fun t ↦ (deriv g (α t))⁻¹ * deriv γ'' t :=
        funext fun t ↦ (hα_deriv t).deriv
      rw [heq]
      exact ((hdg_cont.comp hα_cont).inv₀ (fun t ↦ hg'_ne (α t) (hα_maps t))).mul hγ''.contDeriv
    have hinv_eq : ∀ t ∈ Icc (0 : ℝ) 1, α t = h_inv (γ'' t) := fun t _ ↦ by
      have h1_mem : α t ∈ quad c '' Y_1 := Set.image_mono sdiff_subset (hα_maps t)
      have h1_eq : g (α t) = γ'' t := Function.invFunOn_eq (hmem_t t)
      have hmem_V : γ'' t ∈ g '' (quad c '' Y_1) := hV_img.symm ▸ (hγ''.maps_to t).1
      exact hg_inj_V h1_mem (Function.invFunOn_mem hmem_V)
        (h1_eq.trans (Function.invFunOn_eq hmem_V).symm)
    have hγ''_cont : ContinuousOn γ'' (Icc (0 : ℝ) 1) :=
      fun t _ ↦ (hγ''.hasDeriv t).continuousAt.continuousWithinAt
    have hα_odd : Odd (loopWind α c) := by
      have hlw_congr : loopWind α c = loopWind (h_inv ∘ γ'') c := by
        have hhγ_cont : ContinuousOn (h_inv ∘ γ'') (Icc (0 : ℝ) 1) :=
          hh_diff.continuousOn.comp hγ''_cont (fun t _ ↦ (hγ''.maps_to t).1)
        have hhγ_ne : ∀ t ∈ Icc (0 : ℝ) 1, (h_inv ∘ γ'') t ≠ c := by
          intro t _ heq
          have : γ'' t = w₀ := hh_inj (hγ''.maps_to t).1 hw₀_Yk (heq.trans hh_w0.symm)
          exact (hγ''.maps_to t).2 (this ▸ subset_closure hw₀_Wk)
        obtain ⟨L, hL_c, hL_e⟩ := exists_continuousOn_exp_lift (hhγ_cont.sub continuousOn_const)
          (fun t ht ↦ sub_ne_zero.mpr (hhγ_ne t ht))
        have hspec := loopWind_spec hhγ_cont (by simp [hcl]) hhγ_ne hL_c hL_e
        refine loopWind_eq_of_lift (hhγ_cont.congr (fun t ht ↦ hinv_eq t ht))
          (by simp [α, Function.comp_def, hcl])
          (fun t ht ↦ by rw [hinv_eq t ht]; exact hhγ_ne t ht)
          hL_c (fun t ht ↦ by simpa [hinv_eq t ht] using hL_e t ht) hspec
      rw [hlw_congr, ← hh_w0]
      have hcomp_lw := loopWind_comp_of_holomorphic_injOn
        (isOpen_yoccozPiece h hang R _ 0)
        ((isBounded_equipotentialDomain c R).subset (yoccozPiece_subset_equipotentialDomain c angles R _ 0))
        (isConnected_compl_yoccozPiece h hang hR _ 0)
        hh_diff hh_inj hw₀_Yk hh'_w0
        (fun _ ⟨t, _, ht⟩ ↦ ht ▸ (hγ''.maps_to t).1)
        hcl
        (fun t _ heq ↦ (hγ''.maps_to t).2 (heq ▸ subset_closure hw₀_Wk))
        (fun t _ ↦ hγ''.hasDeriv t) hγ''.contDeriv.continuousOn
      rw [hcomp_lw]
      exact hγ''.oddWind
    refine ⟨α, ⟨hα_per, hα_maps, fun t ↦ by simpa [(hα_deriv t).deriv] using hα_deriv t,
      hα_cont_d, hα_odd⟩, fun t _ ↦ hα_maps t, fun t _ ↦ Function.invFunOn_eq (hmem_t t), fun t _ ↦ ?_⟩
    have hmul_eq : deriv g (α t) * deriv α t = deriv γ'' t := by
      rw [(hα_deriv t).deriv]
      have hne : deriv g (α t) ≠ 0 := hg'_ne (α t) (hα_maps t)
      field_simp [hne]
    rw [hmul_eq]
    exact hγ''.hasDeriv t
  have hO0 : (0 : ℂ) ∉ O_open := fun h0 ↦ h0.2 (subset_closure h0_sub)
  have hO_sym : ∀ z ∈ O_open, -z ∈ O_open := by
    intro z ⟨hzY, hzU⟩
    have hd1_pos : 1 ≤ yoccozPrincipalDepth c angles R d₀ (k + 1) := by
      change 1 ≤ yoccozPrincipalDepth c angles R d₀ k + rk; omega
    have hdU_pos : 1 ≤ yoccozPrincipalDepth c angles R d₀ k +
        yoccozPrincipalReturnTime c angles R d₀ (k + 1) := by omega
    refine ⟨neg_mem_yoccozPiece_zero h hang hsq hd1_pos hzY, fun hnegU ↦ hzU ?_⟩
    have hneg_cl : Neg.neg '' closure U_k ⊆ closure U_k := by
      calc Neg.neg '' closure U_k ⊆ closure (Neg.neg '' U_k) :=
            image_closure_subset_closure_image continuous_neg
        _ ⊆ closure U_k := closure_mono (by
            rintro _ ⟨w, hw, rfl⟩
            exact neg_mem_yoccozPiece_zero h hang hsq hdU_pos hw)
    simpa using hneg_cl ⟨-z, hnegU, rfl⟩
  have hstep3 : curveModulus (quad c '' O_open) (oddWindingCurves (quad c '' O_open) c) ≤
      2 * curveModulus O_open (oddWindingCurves O_open 0) :=
    curveModulus_quad_oddWindingCurves_le_two_mul hO_open.measurableSet hO0 hO_sym
  exact (hstep1.trans hstep2).trans hstep3

/-- **Critical-value two-term principal-nest modulus recurrence**:
M_odd(Y_k \ closure W_k, f^[r_k] 0) + M_odd(Y_k \ closure Y_{k+1}, 0) <= 2 * M_odd(Y_{k+1} \ closure Y_{k+2}, 0). -/
public theorem cv_modulus_add_prev_le_two_mul_succ_oddWinding
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (h0_succ : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 1))
    (h0_succ2 : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 2))
    (hrec : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1))) :
    curveModulus
        (yoccozPrincipalPiece c angles R d₀ k \ closure (yoccozCvSubpiece c angles R d₀ k))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ k \ closure (yoccozCvSubpiece c angles R d₀ k))
          ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ k] 0)) +
      curveModulus
        (yoccozPrincipalPiece c angles R d₀ k \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 1)))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ k \
            closure (yoccozPrincipalPiece c angles R d₀ (k + 1))) 0) ≤
    2 * curveModulus
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \
            closure (yoccozPrincipalPiece c angles R d₀ (k + 2))) 0) := by
  have h0_sub : (0 : ℂ) ∈ yoccozPrincipalSubpiece c angles R d₀ k :=
    yoccozPrincipalPiece_succ_succ_subset_subpiece c angles R d₀ k h0_succ2
  have hcv := curveModulus_cv_le_two_mul_outer h hang hsq hR hcut h0_succ h0_sub hrec hrec_succ
  have hsub_out : yoccozPrincipalPiece c angles R d₀ (k + 1) \
        closure (yoccozPrincipalSubpiece c angles R d₀ k) ⊆
      yoccozPrincipalPiece c angles R d₀ (k + 1) \
        (yoccozPrincipalSubpiece c angles R d₀ k ∪
          closure (yoccozPrincipalPiece c angles R d₀ (k + 2))) := by
    intro z ⟨hzY, hzcl⟩
    refine ⟨hzY, fun hu ↦ hzcl ?_⟩
    rcases hu with hU | hcl2
    · exact subset_closure hU
    · exact closure_mono (yoccozPrincipalPiece_succ_succ_subset_subpiece c angles R d₀ k) hcl2
  have hmono : curveModulus
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \
          closure (yoccozPrincipalSubpiece c angles R d₀ k))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \
            closure (yoccozPrincipalSubpiece c angles R d₀ k)) 0) ≤
      curveModulus
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \
          (yoccozPrincipalSubpiece c angles R d₀ k ∪
            closure (yoccozPrincipalPiece c angles R d₀ (k + 2))))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \
            (yoccozPrincipalSubpiece c angles R d₀ k ∪
              closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))) 0) :=
    curveModulus_mono_domain_family hsub_out (oddWindingCurves_mono hsub_out)
  have hrec2 := two_mul_outer_add_prev_annulus_le_two_mul_succ_oddWinding_closed
    h hang hsq hR hcut h0_succ h0_succ2 hrec_succ
  calc _ ≤ 2 * curveModulus _ _ + curveModulus _ _ :=
        add_le_add (hcv.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))) le_rfl
    _ ≤ _ := hrec2

/-! ### 3. Univalent cascade transport (no 2^{-L} decay across long central cascades) -/

/-- **General univalent pullback on oddWindingCurves for a critical-free Yoccoz piece**:
if (quad c)^[m] has no critical hits on the forward orbit of P_n(x) for 0 <= j < m,
then for any nested subpiece P_{n_in}(x) <= P_n(x),
M_odd(P_{n-m}(f^[m] x) \ closure P_{n_in-m}(f^[m] x), f^[m] x) <= M_odd(P_n(x) \ closure P_{n_in}(x), x). -/
public theorem curveModulus_oddWindingCurves_le_of_iter_quad_piece_inj
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R)
    {m n n_in : ℕ} (hmn : m ≤ n) (hnn : n ≤ n_in) {x : ℂ}
    (hx_in : x ∈ yoccozCut c angles R n_in)
    (hcrit : ∀ j < m, (0 : ℂ) ∉ yoccozPiece c angles R (n - j) ((quad c)^[j] x)) :
    curveModulus
        (yoccozPiece c angles R (n - m) ((quad c)^[m] x) \
          closure (yoccozPiece c angles R (n_in - m) ((quad c)^[m] x)))
        (oddWindingCurves
          (yoccozPiece c angles R (n - m) ((quad c)^[m] x) \
            closure (yoccozPiece c angles R (n_in - m) ((quad c)^[m] x)))
          ((quad c)^[m] x)) ≤
    curveModulus
        (yoccozPiece c angles R n x \ closure (yoccozPiece c angles R n_in x))
        (oddWindingCurves
          (yoccozPiece c angles R n x \ closure (yoccozPiece c angles R n_in x)) x) := by
  set P_out := yoccozPiece c angles R n x
  set P_in := yoccozPiece c angles R n_in x
  set Q_out := yoccozPiece c angles R (n - m) ((quad c)^[m] x)
  set Q_in := yoccozPiece c angles R (n_in - m) ((quad c)^[m] x)
  set A_dom := P_out \ closure P_in
  set A_img := Q_out \ closure Q_in
  set g : ℂ → ℂ := (quad c)^[m]
  have hx : x ∈ yoccozCut c angles R n := puzzleCut_antitone _ _ _ hnn hx_in
  have hP_open : IsOpen P_out := isOpen_yoccozPiece h hang R n x
  have hA_open : IsOpen A_dom := hP_open.sdiff isClosed_closure
  have himg_out : g '' P_out = Q_out := image_iter_quad_yoccozPiece h hang hsq hR hmn hx
  have himg_in : g '' P_in = Q_in := image_iter_quad_yoccozPiece h hang hsq hR (by omega) hx_in
  have hcov : A_img ⊆ g '' A_dom := by
    intro y ⟨hyQ, hyNot⟩
    obtain ⟨z, hzP, hz_eq⟩ := (Set.ext_iff.mp himg_out y).mpr hyQ
    refine ⟨z, ⟨hzP, fun hzcl ↦ hyNot ?_⟩, hz_eq⟩
    have hcl_sub : g '' closure P_in ⊆ closure Q_in := by
      rw [← himg_in]
      exact image_closure_subset_closure_image ((continuous_quad c).iterate m)
    exact hcl_sub ⟨z, hzcl, hz_eq⟩
  have hg_inj_P : InjOn g P_out :=
    injOn_iter_quad_yoccozPiece_of_orbit_zero_not_mem h hang hsq hR m n hmn x hx hcrit
  have hg_inj : InjOn g A_dom := hg_inj_P.mono sdiff_subset
  have hg_deriv : ∀ w ∈ P_out, HasDerivAt g (deriv g w) w := fun w _ ↦ by
    have hd := hasDerivAt_iter_quad c m w
    simpa [g, hd.deriv] using hd
  have hdg_cont : Continuous (deriv g) := by
    rw [show deriv g = fun z ↦ ∏ j ∈ Finset.range m, 2 * (quad c)^[j] z from
      funext fun z ↦ (hasDerivAt_iter_quad c m z).deriv]
    exact continuous_iter_quad_deriv c m
  have hg'_ne_P : ∀ w ∈ P_out, deriv g w ≠ 0 := by
    intro w hw
    refine deriv_iter_quad_ne_zero_of_orbit_ne_zero fun j hj hzero ↦ ?_
    have hmap : (quad c)^[j] w ∈ yoccozPiece c angles R (n - j) ((quad c)^[j] x) :=
      mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R) (by omega) hx hw
    exact hcrit j hj (hzero ▸ hmap)
  have hg'_ne : ∀ w ∈ A_dom, deriv g w ≠ 0 := fun w hw ↦ hg'_ne_P w hw.1
  let h_inv : ℂ → ℂ := Function.invFunOn g P_out
  have hh_deriv : ∀ y ∈ Q_out, HasDerivAt h_inv (deriv g (h_inv y))⁻¹ y := fun y hy ↦
    hasDerivAt_invFunOn_of_open_holomorphic_inj hP_open hg_deriv hg_inj_P hg'_ne_P (himg_out.symm ▸ hy)
  have hh_diff : DifferentiableOn ℂ h_inv Q_out := fun y hy ↦
    (hh_deriv y hy).differentiableAt.differentiableWithinAt
  have hh_inj : InjOn h_inv Q_out := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hy₁' : y₁ ∈ g '' P_out := himg_out.symm ▸ hy₁
    have hy₂' : y₂ ∈ g '' P_out := himg_out.symm ▸ hy₂
    have h1 : g (h_inv y₁) = y₁ := Function.invFunOn_eq hy₁'
    have h2 : g (h_inv y₂) = y₂ := Function.invFunOn_eq hy₂'
    rw [← h1, ← h2, heq]
  have hx_P : x ∈ P_out := mem_connectedComponentIn hx
  have hx_Pin : x ∈ P_in := mem_connectedComponentIn hx_in
  have hgx_Qin : g x ∈ Q_in := himg_in ▸ ⟨x, hx_Pin, rfl⟩
  have hgx_Qout : g x ∈ Q_out := himg_out ▸ ⟨x, hx_P, rfl⟩
  have hh_gx : h_inv (g x) = x :=
    hg_inj_P (Function.invFunOn_mem ⟨x, hx_P, rfl⟩) hx_P (Function.invFunOn_eq ⟨x, hx_P, rfl⟩)
  have hh'_gx : deriv h_inv (g x) ≠ 0 := by
    rw [(hh_deriv (g x) hgx_Qout).deriv, hh_gx]
    exact inv_ne_zero (hg'_ne_P x hx_P)
  refine (curveModulus_mono hcov Subset.rfl).trans ?_
  refine curveModulus_le_of_holomorphic_inj_lift hA_open.measurableSet
    (fun w hw ↦ hg_deriv w hw.1) hdg_cont.measurable hg_inj hg'_ne ?_
  intro γ'' hγ''
  let α : ℝ → ℂ := Function.invFunOn g A_dom ∘ γ''
  have hcl : γ'' 0 = γ'' 1 := by simpa using (hγ''.periodic 0).symm
  have hmem_t : ∀ t : ℝ, γ'' t ∈ g '' A_dom := fun t ↦ hcov (hγ''.maps_to t)
  have hα_maps : ∀ t : ℝ, α t ∈ A_dom := fun t ↦ Function.invFunOn_mem (hmem_t t)
  have hα_per : ∀ t : ℝ, α (t + 1) = α t := fun t ↦ by
    simp [α, Function.comp_def, hγ''.periodic t]
  have hα_deriv : ∀ t : ℝ, HasDerivAt α ((deriv g (α t))⁻¹ * deriv γ'' t) t := fun t ↦ by
    have hinv := hasDerivAt_invFunOn_of_open_holomorphic_inj hA_open
      (fun w hw ↦ hg_deriv w hw.1) hg_inj hg'_ne (hmem_t t)
    have hc := hinv.scomp t (hγ''.hasDeriv t)
    rw [smul_eq_mul, mul_comm] at hc
    exact hc
  have hα_cont : Continuous α :=
    continuous_iff_continuousAt.mpr fun t ↦ (hα_deriv t).continuousAt
  have hα_cont_d : Continuous (deriv α) := by
    have heq : deriv α = fun t ↦ (deriv g (α t))⁻¹ * deriv γ'' t :=
      funext fun t ↦ (hα_deriv t).deriv
    rw [heq]
    exact ((hdg_cont.comp hα_cont).inv₀ (fun t ↦ hg'_ne (α t) (hα_maps t))).mul hγ''.contDeriv
  have hinv_eq : ∀ t ∈ Icc (0 : ℝ) 1, α t = h_inv (γ'' t) := fun t _ ↦ by
    have h1_eq : g (α t) = γ'' t := Function.invFunOn_eq (hmem_t t)
    have hmem_Q : γ'' t ∈ g '' P_out := himg_out.symm ▸ (hγ''.maps_to t).1
    exact hg_inj_P (hα_maps t).1 (Function.invFunOn_mem hmem_Q)
      (h1_eq.trans (Function.invFunOn_eq hmem_Q).symm)
  have hγ''_cont : ContinuousOn γ'' (Icc (0 : ℝ) 1) :=
    fun t _ ↦ (hγ''.hasDeriv t).continuousAt.continuousWithinAt
  have hα_odd : Odd (loopWind α x) := by
    have hlw_congr : loopWind α x = loopWind (h_inv ∘ γ'') x := by
      have hhγ_cont : ContinuousOn (h_inv ∘ γ'') (Icc (0 : ℝ) 1) :=
        hh_diff.continuousOn.comp hγ''_cont (fun t _ ↦ (hγ''.maps_to t).1)
      have hhγ_ne : ∀ t ∈ Icc (0 : ℝ) 1, (h_inv ∘ γ'') t ≠ x := by
        intro t _ heq
        have : γ'' t = g x := hh_inj (hγ''.maps_to t).1 hgx_Qout (heq.trans hh_gx.symm)
        exact (hγ''.maps_to t).2 (this ▸ subset_closure hgx_Qin)
      obtain ⟨L, hL_c, hL_e⟩ := exists_continuousOn_exp_lift (hhγ_cont.sub continuousOn_const)
        (fun t ht ↦ sub_ne_zero.mpr (hhγ_ne t ht))
      have hspec := loopWind_spec hhγ_cont (by simp [hcl]) hhγ_ne hL_c hL_e
      refine loopWind_eq_of_lift (hhγ_cont.congr (fun t ht ↦ hinv_eq t ht))
        (by simp [α, Function.comp_def, hcl])
        (fun t ht ↦ by rw [hinv_eq t ht]; exact hhγ_ne t ht)
        hL_c (fun t ht ↦ by simpa [hinv_eq t ht] using hL_e t ht) hspec
    rw [hlw_congr, ← hh_gx]
    have hcomp_lw := loopWind_comp_of_holomorphic_injOn
      (isOpen_yoccozPiece h hang R (n - m) (g x))
      ((isBounded_equipotentialDomain c R).subset
        (yoccozPiece_subset_equipotentialDomain c angles R (n - m) (g x)))
      (isConnected_compl_yoccozPiece h hang hR (n - m) (g x))
      hh_diff hh_inj hgx_Qout hh'_gx
      (fun _ ⟨t, _, ht⟩ ↦ ht ▸ (hγ''.maps_to t).1)
      hcl
      (fun t _ heq ↦ (hγ''.maps_to t).2 (heq ▸ subset_closure hgx_Qin))
      (fun t _ ↦ hγ''.hasDeriv t) hγ''.contDeriv.continuousOn
    rw [hcomp_lw]
    exact hγ''.oddWind
  refine ⟨α, ⟨hα_per, hα_maps, fun t ↦ by simpa [(hα_deriv t).deriv] using hα_deriv t,
    hα_cont_d, hα_odd⟩, fun t _ ↦ hα_maps t, fun t _ ↦ Function.invFunOn_eq (hmem_t t), fun t _ ↦ ?_⟩
  have hmul_eq : deriv g (α t) * deriv α t = deriv γ'' t := by
    rw [(hα_deriv t).deriv]
    have hne : deriv g (α t) ≠ 0 := hg'_ne (α t) (hα_maps t)
    field_simp [hne]
  rw [hmul_eq]
  exact hγ''.hasDeriv t

/-- Depth along a central cascade [a, b]: for a <= k <= b + 1,
d_k = d_a + (k - a) * r_a. -/
public lemma cascade_depth_eq
    {c : ℂ} {angles : Finset ℂ} {R : ℝ} {d₀ a b : ℕ}
    (hrec : ∀ k, (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k))
    (hcasc : IsCentralCascade (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 a b) :
    ∀ k, a ≤ k → k ≤ b + 1 →
      yoccozPrincipalDepth c angles R d₀ k =
        yoccozPrincipalDepth c angles R d₀ a + (k - a) * yoccozPrincipalReturnTime c angles R d₀ a := by
  have hconst := (principalReturnTime_const_on_cascade hrec hcasc).1
  intro k hak hkb
  induction k with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ m ih =>
    by_cases hma : a ≤ m
    · have hih := ih hma (by omega)
      have hrm : yoccozPrincipalReturnTime c angles R d₀ m =
          yoccozPrincipalReturnTime c angles R d₀ a := hconst m hma (by omega)
      change yoccozPrincipalDepth c angles R d₀ m + yoccozPrincipalReturnTime c angles R d₀ m = _
      rw [hih, hrm, show m + 1 - a = (m - a) + 1 by omega]
      ring
    · have : a = m + 1 := by omega
      subst this; simp

private lemma cascade_cv_orbit_zero_not_mem
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ a b : ℕ}
    (hab : a < b)
    (hcut_b : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ b + yoccozPrincipalReturnTime c angles R d₀ (b + 1)))
    (hrec : ∀ k, (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k))
    (hcasc : IsCentralCascade (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 a b) :
    ∀ j < (b - a) * yoccozPrincipalReturnTime c angles R d₀ a,
      (0 : ℂ) ∉ yoccozPiece c angles R
        (yoccozPrincipalDepth c angles R d₀ (b + 1) - j)
        ((quad c)^[j] ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ a] 0)) := by
  set L := b - a
  set ra := yoccozPrincipalReturnTime c angles R d₀ a
  set da := yoccozPrincipalDepth c angles R d₀ a
  set db := yoccozPrincipalDepth c angles R d₀ b
  set db1 := yoccozPrincipalDepth c angles R d₀ (b + 1)
  set rb1 := yoccozPrincipalReturnTime c angles R d₀ (b + 1)
  have hL_eq : L = b - a := rfl
  have hconst := (principalReturnTime_const_on_cascade hrec hcasc).1
  have hrb : yoccozPrincipalReturnTime c angles R d₀ b = ra := hconst b hcasc.1 le_rfl
  have hra_pos : 1 ≤ ra := returnTime_pos (hrec a)
  have hdepth := cascade_depth_eq hrec hcasc
  have hcut_all : ∀ k, a ≤ k → k ≤ b →
      (0 : ℂ) ∈ yoccozCut c angles R (yoccozPrincipalDepth c angles R d₀ (k + 1)) := by
    intro k hak hkb
    have hd_mono : yoccozPrincipalDepth c angles R d₀ (k + 1) ≤ db1 :=
      principalDepth_mono (quad c) (equipotentialDomain c R)
        (yoccozBarrier c angles R) d₀ 0 (show k + 1 ≤ b + 1 by omega)
    have hr_le : yoccozPrincipalReturnTime c angles R d₀ b ≤ rb1 :=
      principalReturnTime_mono (Nat.le_succ b) (hrec (b + 1))
    have hd_b1 : db1 = db + yoccozPrincipalReturnTime c angles R d₀ b := rfl
    exact puzzleCut_antitone _ _ _ (by omega) hcut_b
  have hrb1_gt : (L + 1) * ra < rb1 :=
    cascade_returnTime_gt h hang hsq hR hcut_all hrec hcasc
  have h2ra_le : 2 * ra ≤ rb1 := by
    have : 2 * ra ≤ (L + 1) * ra := Nat.mul_le_mul_right ra (by omega)
    omega
  have hdb_eq : db = da + L * ra := hdepth b hcasc.1 (by omega)
  have hdb1_eq : db1 = da + (L + 1) * ra := by
    have := hdepth (b + 1) (by omega) le_rfl
    simpa [show b + 1 - a = L + 1 by omega] using this
  intro j hj h0_mem
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = j / ra := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = j % ra := ⟨_, rfl⟩
  have hj_eq : j = q * ra + s := by
    have hdm := Nat.div_add_mod j ra
    rw [← hq_def, ← hs_def] at hdm
    linarith [mul_comm ra q]
  have hs_lt : s < ra := by rw [hs_def]; exact Nat.mod_lt j (by omega)
  have hq_lt : q < L := by
    by_contra hge; push Not at hge
    have : L * ra ≤ q * ra := Nat.mul_le_mul_right ra hge
    omega
  have horb := cascade_orbit_mem_annulus h hang hsq hR hcut_all hrec hcasc (q + 1) (by omega)
    (show q + 1 ≤ b - a + 1 by omega)
  have hiter_x : (quad c)^[j] ((quad c)^[ra] 0) = (quad c)^[s] ((quad c)^[(q + 1) * ra] 0) := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    congr 1; nlinarith
  rw [hiter_x] at h0_mem
  by_cases hs0 : s = 0
  · have hdepth_q : db1 - j = yoccozPrincipalDepth c angles R d₀ (b + 1 - q) := by
      have hdq : yoccozPrincipalDepth c angles R d₀ (b + 1 - q) = da + (L + 1 - q) * ra := by
        have := hdepth (b + 1 - q) (by omega) (by omega)
        rwa [show b + 1 - q - a = L + 1 - q by omega] at this
      have hjq : j = q * ra := by rw [hj_eq, hs0]; simp
      rw [hdb1_eq, hdq, hjq]
      have : (L + 1 - q) * ra + q * ra = (L + 1) * ra := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    rw [hs0, hdepth_q, Function.iterate_zero_apply] at h0_mem
    have h0_cut_q : (0 : ℂ) ∈ yoccozCut c angles R (yoccozPrincipalDepth c angles R d₀ (b + 1 - q)) := by
      rw [show b + 1 - q = b - q + 1 by omega]
      exact hcut_all (b - q) (by omega) (by omega)
    have h0_self : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (b + 1 - q) :=
      mem_connectedComponentIn h0_cut_q
    have hq_cut : (quad c)^[(q + 1) * ra] 0 ∈
        yoccozCut c angles R (yoccozPrincipalDepth c angles R d₀ (b + 1 - q)) := by
      have hmap := mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R)
        (k := (q + 1) * ra) (n := db + rb1) (by nlinarith) hcut_b (mem_connectedComponentIn hcut_b)
      have hle_d : yoccozPrincipalDepth c angles R d₀ (b + 1 - q) ≤ db + rb1 - (q + 1) * ra := by
        have hdq : yoccozPrincipalDepth c angles R d₀ (b + 1 - q) = da + (L + 1 - q) * ra := by
          have := hdepth (b + 1 - q) (by omega) (by omega)
          rwa [show b + 1 - q - a = L + 1 - q by omega] at this
        rw [hdq, hdb_eq]
        have hsum : (L + 1 - q) * ra + (q + 1) * ra = (L + 2) * ra := by
          rw [← Nat.add_mul]; congr 1; omega
        have hle1 : (L + 1 - q) * ra + (q + 1) * ra ≤ L * ra + rb1 := by nlinarith
        omega
      exact puzzleCut_antitone _ _ _ hle_d (puzzlePiece_subset_cut _ _ _ _ _ hmap)
    have hy_self : (quad c)^[(q + 1) * ra] 0 ∈
        yoccozPiece c angles R (yoccozPrincipalDepth c angles R d₀ (b + 1 - q)) ((quad c)^[(q + 1) * ra] 0) :=
      mem_connectedComponentIn hq_cut
    have heq : yoccozPiece c angles R (yoccozPrincipalDepth c angles R d₀ (b + 1 - q))
          ((quad c)^[(q + 1) * ra] 0) =
        yoccozPrincipalPiece c angles R d₀ (b + 1 - q) := by
      rcases yoccozPiece_laminar c angles R _ ((quad c)^[(q + 1) * ra] 0) 0 with h1 | hdisj
      · exact h1
      · exact False.elim ((Set.disjoint_left.mp hdisj) h0_mem h0_self)
    have hmem_bad : (quad c)^[(q + 1) * ra] 0 ∈ yoccozPrincipalPiece c angles R d₀ (b + 1 - q) :=
      heq ▸ hy_self
    rw [show b + 2 - (q + 1) = b + 1 - q by omega] at horb
    exact horb.2 hmem_bad
  · have hs1 : 1 ≤ s := by omega
    have hda_le : da ≤ db1 - j := by
      rw [hdb1_eq]
      have : j < (L + 1) * ra := by nlinarith
      omega
    have h0_da : (0 : ℂ) ∈ yoccozPiece c angles R da ((quad c)^[s] ((quad c)^[(q + 1) * ra] 0)) :=
      yoccozPiece_nested c angles R hda_le _ h0_mem
    have h0_cut_a : (0 : ℂ) ∈ yoccozCut c angles R da :=
      puzzleCut_antitone _ _ _ (principalDepth_mono _ _ _ _ _ (Nat.le_succ a)) (hcut_all a le_rfl hcasc.1)
    have h0_self_a : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ a := mem_connectedComponentIn h0_cut_a
    have hsy_cut : (quad c)^[s] ((quad c)^[(q + 1) * ra] 0) ∈ yoccozCut c angles R da := by
      have hmap := mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R)
        (k := s + (q + 1) * ra) (n := db + rb1) (by nlinarith) hcut_b (mem_connectedComponentIn hcut_b)
      rw [Function.iterate_add_apply] at hmap
      have hle_d : da ≤ db + rb1 - (s + (q + 1) * ra) := by
        rw [hdb_eq]
        have : s + (q + 1) * ra ≤ (L + 1) * ra := by nlinarith
        omega
      exact puzzleCut_antitone _ _ _ hle_d (puzzlePiece_subset_cut _ _ _ _ _ hmap)
    have hsy_self : (quad c)^[s] ((quad c)^[(q + 1) * ra] 0) ∈
        yoccozPiece c angles R da ((quad c)^[s] ((quad c)^[(q + 1) * ra] 0)) :=
      mem_connectedComponentIn hsy_cut
    have heq_a : yoccozPiece c angles R da ((quad c)^[s] ((quad c)^[(q + 1) * ra] 0)) =
        yoccozPrincipalPiece c angles R d₀ a := by
      rcases yoccozPiece_laminar c angles R da _ 0 with h1 | hdisj
      · exact h1
      · exact False.elim ((Set.disjoint_left.mp hdisj) h0_da h0_self_a)
    have hsy_in_a : (quad c)^[s] ((quad c)^[(q + 1) * ra] 0) ∈ yoccozPrincipalPiece c angles R d₀ a :=
      heq_a ▸ hsy_self
    have hy_a1 : (quad c)^[(q + 1) * ra] 0 ∈ yoccozPrincipalPiece c angles R d₀ (a + 1) :=
      principalPiece_antitone (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0
        (show a + 1 ≤ b + 1 - (q + 1) by omega) horb.1
    exact iter_yoccozPrincipalPiece_not_mem_of_lt_returnTime
      (hcut_all a le_rfl hcasc.1) hs1 hs_lt hy_a1 hsy_in_a

/-- **Univalent cascade transport (no 2^{-L} loss)**:
along a maximal central cascade [a, b] with L = b - a >= 1 and top exit point
x_L = (quad c)^[(L + 1) * r_a] 0 in Y_a \ Y_{a+1}, (quad c)^[L * r_a] transports the
critical-value annulus Y_b \ closure W_b univalently (factor 1) to the top-of-cascade
annulus P_{d_{a+1}}(x_L) \ closure P_{d_a + r_{b+1} - r_a}(x_L). -/
public theorem cascade_univalent_cv_modulus_le
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ a b : ℕ}
    (hab : a < b)
    (hcut_b : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ b + yoccozPrincipalReturnTime c angles R d₀ (b + 1)))
    (hrec : ∀ k, (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k))
    (hcasc : IsCentralCascade (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 a b) :
    let L := b - a
    let ra := yoccozPrincipalReturnTime c angles R d₀ a
    let xL := (quad c)^[(L + 1) * ra] 0
    let da := yoccozPrincipalDepth c angles R d₀ a
    let rb1 := yoccozPrincipalReturnTime c angles R d₀ (b + 1)
    curveModulus
        (yoccozPiece c angles R (da + ra) xL \
          closure (yoccozPiece c angles R (da + rb1 - ra) xL))
        (oddWindingCurves
          (yoccozPiece c angles R (da + ra) xL \
            closure (yoccozPiece c angles R (da + rb1 - ra) xL)) xL) ≤
    curveModulus
        (yoccozPrincipalPiece c angles R d₀ b \ closure (yoccozCvSubpiece c angles R d₀ b))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ b \ closure (yoccozCvSubpiece c angles R d₀ b))
          ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ b] 0)) := by
  intro L ra xL da rb1
  have hL_eq : L = b - a := rfl
  have hconst := (principalReturnTime_const_on_cascade hrec hcasc).1
  have hrb : yoccozPrincipalReturnTime c angles R d₀ b = ra := hconst b hcasc.1 le_rfl
  have hra_pos : 1 ≤ ra := returnTime_pos (hrec a)
  have hdepth := cascade_depth_eq hrec hcasc
  have hcut_all : ∀ k, a ≤ k → k ≤ b →
      (0 : ℂ) ∈ yoccozCut c angles R (yoccozPrincipalDepth c angles R d₀ (k + 1)) := by
    intro k hak hkb
    have hd_mono : yoccozPrincipalDepth c angles R d₀ (k + 1) ≤
        yoccozPrincipalDepth c angles R d₀ (b + 1) :=
      principalDepth_mono (quad c) (equipotentialDomain c R)
        (yoccozBarrier c angles R) d₀ 0 (show k + 1 ≤ b + 1 by omega)
    have hr_le : yoccozPrincipalReturnTime c angles R d₀ b ≤ rb1 :=
      principalReturnTime_mono (Nat.le_succ b) (hrec (b + 1))
    have hd_b1 : yoccozPrincipalDepth c angles R d₀ (b + 1) =
        yoccozPrincipalDepth c angles R d₀ b + yoccozPrincipalReturnTime c angles R d₀ b := rfl
    exact puzzleCut_antitone _ _ _ (by omega) hcut_b
  have hrb1_gt : (L + 1) * ra < rb1 :=
    cascade_returnTime_gt h hang hsq hR hcut_all hrec hcasc
  have h2ra_le : 2 * ra ≤ rb1 := by
    have : 2 * ra ≤ (L + 1) * ra := Nat.mul_le_mul_right ra (by omega)
    omega
  set db := yoccozPrincipalDepth c angles R d₀ b
  set db1 := yoccozPrincipalDepth c angles R d₀ (b + 1)
  have hdb_eq : db = da + L * ra := hdepth b hcasc.1 (by omega)
  have hdb1_eq : db1 = da + (L + 1) * ra := by
    have := hdepth (b + 1) (by omega) le_rfl
    simpa [show b + 1 - a = L + 1 by omega] using this
  set x : ℂ := (quad c)^[ra] 0
  set n_in : ℕ := db + rb1 - ra
  have hx_in : x ∈ yoccozCut c angles R n_in := by
    have hmap := mapsTo_quad_iter_yoccozPiece (c := c) (angles := angles) (R := R) (k := ra)
      (n := db + rb1) (by omega) hcut_b (mem_connectedComponentIn hcut_b)
    exact puzzlePiece_subset_cut _ _ _ n_in x hmap
  have hmn : L * ra ≤ db1 := by rw [hdb1_eq]; nlinarith
  have hnn : db1 ≤ n_in := by
    rw [hdb1_eq]; change da + (L + 1) * ra ≤ db + rb1 - ra; rw [hdb_eq]
    have h1 : (L + 1) * ra = L * ra + ra := by rw [Nat.add_mul, one_mul]
    omega
  have hcrit := cascade_cv_orbit_zero_not_mem h hang hsq hR hab hcut_b hrec hcasc
  have hpull := curveModulus_oddWindingCurves_le_of_iter_quad_piece_inj h hang hsq hR
    hmn hnn hx_in hcrit
  have hsub_n : db1 - L * ra = da + ra := by
    rw [hdb1_eq]
    have : (L + 1) * ra = L * ra + ra := by rw [Nat.add_mul, one_mul]
    omega
  have hsub_in : n_in - L * ra = da + rb1 - ra := by
    change db + rb1 - ra - L * ra = da + rb1 - ra; rw [hdb_eq]; omega
  have hgx_eq : (quad c)^[L * ra] x = xL := by
    have hmul : L * ra + ra = (L + 1) * ra := by rw [Nat.add_mul, one_mul]
    change (quad c)^[L * ra] ((quad c)^[ra] 0) = (quad c)^[(L + 1) * ra] 0
    rw [← Function.iterate_add_apply, hmul]
  have hQ1 : yoccozPiece c angles R (db1 - L * ra) ((quad c)^[L * ra] x) =
      yoccozPiece c angles R (da + ra) xL := by rw [hsub_n, hgx_eq]
  have hQ2 : yoccozPiece c angles R (n_in - L * ra) ((quad c)^[L * ra] x) =
      yoccozPiece c angles R (da + rb1 - ra) xL := by rw [hsub_in, hgx_eq]
  rw [hQ1, hQ2, hgx_eq] at hpull
  have hP_sub_Yb : yoccozPiece c angles R db1 x ⊆ yoccozPrincipalPiece c angles R d₀ b := by
    have hx_Yb : x ∈ yoccozPrincipalPiece c angles R d₀ b := by
      change (quad c)^[ra] 0 ∈ yoccozPrincipalPiece c angles R d₀ b
      rw [← hrb]; exact firstReturn_mem (hrec b)
    have heq : yoccozPiece c angles R db x = yoccozPrincipalPiece c angles R d₀ b :=
      (connectedComponentIn_eq hx_Yb).symm
    rw [← heq]
    exact yoccozPiece_nested c angles R (by rw [hdb_eq, hdb1_eq]; nlinarith) x
  have hW_eq : yoccozPiece c angles R n_in x = yoccozCvSubpiece c angles R d₀ b := by
    change yoccozPiece c angles R (db + rb1 - ra) ((quad c)^[ra] 0) =
      yoccozPiece c angles R
        (db + rb1 - yoccozPrincipalReturnTime c angles R d₀ b)
        ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ b] 0)
    rw [hrb]
  have hdom_sub : yoccozPiece c angles R db1 x \ closure (yoccozPiece c angles R n_in x) ⊆
      yoccozPrincipalPiece c angles R d₀ b \ closure (yoccozCvSubpiece c angles R d₀ b) := by
    rw [hW_eq]
    exact sdiff_subset_sdiff hP_sub_Yb Subset.rfl
  have hmono : curveModulus
        (yoccozPiece c angles R db1 x \ closure (yoccozPiece c angles R n_in x))
        (oddWindingCurves (yoccozPiece c angles R db1 x \ closure (yoccozPiece c angles R n_in x)) x) ≤
      curveModulus
        (yoccozPrincipalPiece c angles R d₀ b \ closure (yoccozCvSubpiece c angles R d₀ b))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ b \ closure (yoccozCvSubpiece c angles R d₀ b))
          ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ b] 0)) := by
    rw [hrb]
    exact curveModulus_mono_domain_family hdom_sub (oddWindingCurves_mono hdom_sub)
  exact hpull.trans hmono
/-- **Top-of-cascade modulus recurrence (eliminating 2^{-L} cascade decay)**:
M_odd(P_{d_{a+1}}(x_L) \ closure P_{d_a + r_{b+1} - r_a}(x_L), x_L) + M(b) <= 2 * M(b + 1). -/
public theorem cascade_top_modulus_add_prev_le_two_mul_succ
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ a b : ℕ}
    (hab : a < b)
    (hcut_b : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ b + yoccozPrincipalReturnTime c angles R d₀ (b + 1)))
    (h0_succ : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (b + 1))
    (h0_succ2 : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (b + 2))
    (hrec : ∀ k, (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k))
    (hcasc : IsCentralCascade (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 a b) :
    let L := b - a
    let ra := yoccozPrincipalReturnTime c angles R d₀ a
    let xL := (quad c)^[(L + 1) * ra] 0
    let da := yoccozPrincipalDepth c angles R d₀ a
    let rb1 := yoccozPrincipalReturnTime c angles R d₀ (b + 1)
    curveModulus
        (yoccozPiece c angles R (da + ra) xL \
          closure (yoccozPiece c angles R (da + rb1 - ra) xL))
        (oddWindingCurves
          (yoccozPiece c angles R (da + ra) xL \
            closure (yoccozPiece c angles R (da + rb1 - ra) xL)) xL) +
      curveModulus
        (yoccozPrincipalPiece c angles R d₀ b \
          closure (yoccozPrincipalPiece c angles R d₀ (b + 1)))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ b \
            closure (yoccozPrincipalPiece c angles R d₀ (b + 1))) 0) ≤
    2 * curveModulus
        (yoccozPrincipalPiece c angles R d₀ (b + 1) \
          closure (yoccozPrincipalPiece c angles R d₀ (b + 2)))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ (b + 1) \
            closure (yoccozPrincipalPiece c angles R d₀ (b + 2))) 0) := by
  intro L ra xL da rb1
  have htrans := cascade_univalent_cv_modulus_le h hang hsq hR hab hcut_b hrec hcasc
  have hcv := cv_modulus_add_prev_le_two_mul_succ_oddWinding h hang hsq hR hcut_b
    h0_succ h0_succ2 (hrec b) (hrec (b + 1))
  exact (add_le_add htrans le_rfl).trans hcv

/-! ### 4. Scale-invariant aspect-ratio reduction of hjump for zero area -/

/-- **Scale-invariant aspect-ratio lower bound on Y_{k+1} \ closure Y_{k+2}**:
if W_k lies in closedBall (f^[r_k] 0) r and ball (f^[r_k] 0) (lam * r) <= Y_k for ANY r > 0
and uniform ratio lam > 1, then M_odd(Y_{k+1} \ closure Y_{k+2}, 0) >= (1 / (4 * pi)) * log lam.
Notice that r may depend on k and shrink to 0; only the aspect ratio lam > 1 must be uniform. -/
public theorem half_stdModulus_le_succ_of_cv_aspect_ratio
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (h0_succ : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 1))
    (h0_succ2 : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 2))
    (hrec : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    {r lam : ℝ} (hr : 0 < r) (hlam : 1 < lam)
    (hW : yoccozCvSubpiece c angles R d₀ k ⊆ closedBall ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ k] 0) r)
    (hY : ball ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ k] 0) (lam * r) ⊆ yoccozPrincipalPiece c angles R d₀ k) :
    ENNReal.ofReal (stdModulus 1 lam / 2) ≤
      curveModulus
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \
            closure (yoccozPrincipalPiece c angles R d₀ (k + 2))) 0) := by
  have hrlam : r < lam * r := lt_mul_of_one_lt_left hr hlam
  have hW_cl : closure (yoccozCvSubpiece c angles R d₀ k) ⊆
      closedBall ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ k] 0) r :=
    closure_minimal hW isClosed_closedBall
  have hstd : ENNReal.ofReal (stdModulus r (lam * r)) ≤
      curveModulus
        (yoccozPrincipalPiece c angles R d₀ k \ closure (yoccozCvSubpiece c angles R d₀ k))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ k \ closure (yoccozCvSubpiece c angles R d₀ k))
          ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ k] 0)) :=
    stdModulus_le_curveModulus_oddWindingCurves hr hrlam hW_cl hY
  have hscale : stdModulus r (lam * r) = stdModulus 1 lam := by
    unfold stdModulus
    have h1 : roundModulus r (lam * r) = roundModulus (r * 1) (r * lam) := by ring_nf
    rw [h1, roundModulus_scale hr]
  rw [hscale] at hstd
  have hcv := cv_modulus_add_prev_le_two_mul_succ_oddWinding h hang hsq hR hcut
    h0_succ h0_succ2 hrec hrec_succ
  have h2le : ENNReal.ofReal (stdModulus 1 lam) ≤
      2 * curveModulus
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \
            closure (yoccozPrincipalPiece c angles R d₀ (k + 2))) 0) :=
    hstd.trans (le_self_add.trans hcv)
  have h2_eq : ENNReal.ofReal (stdModulus 1 lam) = 2 * ENNReal.ofReal (stdModulus 1 lam / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [h2_eq] at h2le
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2le

/-- **Zero-area conclusion from a uniform scale-invariant aspect ratio on critical-value annuli**:
reduces the uniform modulus hypothesis hjump of
volume_iInter_yoccozPrincipalPiece_eq_zero_of_post_noncentral_oddWinding_modulus
to a single uniform aspect ratio lam > 1 (with level-dependent radii r_k > 0) on the
critical-value annuli Y_k \ closure W_k at non-central returns. -/
public theorem volume_iInter_yoccozPrincipalPiece_eq_zero_of_cv_aspect_ratio
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ : ℕ}
    (hcut : ∀ k, (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (h0 : ∀ k, (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ k)
    (hrec : ∀ k, (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ k))
    (hnc : ∀ N, ∃ k ≥ N,
      ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k)
    {lam : ℝ} (hlam : 1 < lam)
    (haspect : ∀ k,
      ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k →
      ∃ r > 0,
        yoccozCvSubpiece c angles R d₀ k ⊆
          closedBall ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ k] 0) r ∧
        ball ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ k] 0) (lam * r) ⊆
          yoccozPrincipalPiece c angles R d₀ k) :
    volume (⋂ k : ℕ, yoccozPrincipalPiece c angles R d₀ k) = 0 := by
  have hm₀ : 0 < stdModulus 1 lam / 2 := by
    have hstd_pos : 0 < stdModulus 1 lam := div_pos (roundModulus_pos zero_lt_one hlam) (by positivity)
    linarith
  refine volume_iInter_yoccozPrincipalPiece_eq_zero_of_post_noncentral_oddWinding_modulus
    h hang h0 hnc hm₀ ?_
  intro k hk
  obtain ⟨r, hr, hW, hY⟩ := haspect k hk
  exact half_stdModulus_le_succ_of_cv_aspect_ratio h hang hsq hR (hcut k)
    (h0 (k + 1)) (h0 (k + 2)) (hrec k) (hrec (k + 1)) hr hlam hW hY

end
end MandelbrotArea.Periods.Parapuzzle
