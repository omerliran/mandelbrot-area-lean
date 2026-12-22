module

public import MandelbrotArea.InfiniteReturnsNullCriteria
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Postcritical-Product and Value-Only Transversality Nullity for InfiniteReturns

Eliminates both the dynamical contraction hypothesis and the parameter
first-derivative distortion hypothesis from `infiniteReturns_transversality_null`:

1. `deriv_quad_iterate_succ_le_of_postcritical_bound`: by the chain rule on
   `(quad w)^[q + 1] z = (quad w)^[q] (z^2 + w)`, a postcritical derivative bound
   `‖deriv ((quad w)^[q]) u‖ ≤ M_d` on `closedBall w (1 / (16 * M_d^2))`
   automatically gives dynamical contraction `≤ 1/2` on `closedBall 0 (1 / (4 * M_d))`.
2. `deriv_distortion_of_ball_bound` and `deriv_distortion_of_value_bound`:
   by Cauchy's derivative estimate, either a doubling bound on `deriv (critical q)`
   or a scale-natural linear value bound on `critical q` itself implies relative
   first-derivative distortion `≤ 1/2` on `closedBall c R`.
3. `infiniteReturns_postcritical_product_null` and `infiniteReturns_postcritical_value_null`:
   unconditional zero-area criteria on `MandelbrotArea.Periods.Renorm.InfiniteReturns`
   requiring only the return-product bound `‖critical q c‖ * M_d ≤ K / 32`,
   the postcritical dynamical bound `M_d`, and a single parameter-ball upper bound.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

open Renorm

private lemma quad_iterate_differentiable' (w : ℂ) (q : ℕ) :
    Differentiable ℂ ((quad w)^[q]) := by
  induction q with
  | zero => exact differentiable_id
  | succ q ih =>
    have hstep : (quad w)^[q + 1] = fun z ↦ ((quad w)^[q] z) ^ 2 + w := by
      funext z
      rw [Function.iterate_succ_apply']
      rfl
    rw [hstep]
    exact (ih.pow 2).add (differentiable_const w)

/-- A uniform postcritical first-derivative bound `M_d` on `closedBall w (1 / (16 * M_d^2))`
automatically produces dynamical contraction `≤ 1/2` of `(quad w)^[q + 1]` on
`closedBall 0 (1 / (4 * M_d))`. -/
public theorem deriv_quad_iterate_succ_le_of_postcritical_bound {w : ℂ} {q : ℕ} {M_d : ℝ}
    (hM : 0 < M_d)
    (hpost : ∀ u ∈ closedBall w (1 / (16 * M_d ^ 2)), ‖deriv ((quad w)^[q]) u‖ ≤ M_d) :
    ∀ z ∈ closedBall (0 : ℂ) (1 / (4 * M_d)), ‖deriv ((quad w)^[q + 1]) z‖ ≤ 1 / 2 := by
  intro z hz
  have hz_norm : ‖z‖ ≤ 1 / (4 * M_d) := by simpa [mem_closedBall_zero_iff] using hz
  have hcomp : (quad w)^[q + 1] = fun x ↦ (quad w)^[q] (quad w x) := by
    funext x
    exact Function.iterate_succ_apply (quad w) q x
  have hd_inner : HasDerivAt (quad w) (2 * z) z := by
    have h1 : HasDerivAt (fun x : ℂ ↦ x ^ 2) (2 * z ^ (2 - 1)) z := hasDerivAt_pow 2 z
    have h2 : HasDerivAt (fun x : ℂ ↦ x ^ 2 + w) (2 * z) z := by
      simpa using h1.add_const w
    exact h2
  have hd_outer : HasDerivAt ((quad w)^[q]) (deriv ((quad w)^[q]) (quad w z)) (quad w z) :=
    (quad_iterate_differentiable' w q (quad w z)).hasDerivAt
  have hd : deriv ((quad w)^[q + 1]) z = deriv ((quad w)^[q]) (quad w z) * (2 * z) := by
    rw [hcomp]
    exact (hd_outer.comp z hd_inner).deriv
  have hqz_mem : quad w z ∈ closedBall w (1 / (16 * M_d ^ 2)) := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : quad w z - w = z ^ 2 := by simp [quad]
    rw [hsub, norm_pow]
    have hsq : ‖z‖ ^ 2 ≤ (1 / (4 * M_d)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
    have heq : (1 / (4 * M_d)) ^ 2 = 1 / (16 * M_d ^ 2) := by ring
    linarith
  have houter_le : ‖deriv ((quad w)^[q]) (quad w z)‖ ≤ M_d := hpost (quad w z) hqz_mem
  rw [hd, norm_mul, norm_mul, Complex.norm_ofNat]
  have hmul : ‖deriv ((quad w)^[q]) (quad w z)‖ * (2 * ‖z‖) ≤ M_d * (2 * (1 / (4 * M_d))) := by
    exact mul_le_mul houter_le (by linarith) (by positivity) hM.le
  have hcalc : M_d * (2 * (1 / (4 * M_d))) = 1 / 2 := by
    field_simp [hM.ne']
    ring
  linarith

/-- Cauchy distortion bound for any entire function `g`: a uniform upper bound
`‖g w‖ ≤ C₁ * ‖g c‖` on `closedBall c ((2 * C₁ + 1) * R)` implies relative
distortion `‖g w - g c‖ ≤ (1 / 2) * ‖g c‖` on `closedBall c R`. -/
public theorem deriv_distortion_of_ball_bound {g : ℂ → ℂ} {c : ℂ} {R C₁ : ℝ}
    (hg : Differentiable ℂ g) (hR : 0 < R) (hC₁ : 1 ≤ C₁)
    (hbound : ∀ w ∈ closedBall c ((2 * C₁ + 1) * R), ‖g w‖ ≤ C₁ * ‖g c‖) :
    ∀ w ∈ closedBall c R, ‖g w - g c‖ ≤ (1 / 2) * ‖g c‖ := by
  have hderiv_bound : ∀ u ∈ closedBall c R, ‖deriv g u‖ ≤ ‖g c‖ / (2 * R) := by
    intro u hu
    have hr : 0 < 2 * C₁ * R := by positivity
    have hball_sub : sphere u (2 * C₁ * R) ⊆ closedBall c ((2 * C₁ + 1) * R) := by
      intro z hz
      have hzu : dist z u = 2 * C₁ * R := mem_sphere.mp hz
      have huc : dist u c ≤ R := mem_closedBall.mp hu
      have htri : dist z c ≤ dist z u + dist u c := dist_triangle z u c
      rw [mem_closedBall]
      linarith
    have hcauchy : ‖deriv g u‖ ≤ (C₁ * ‖g c‖) / (2 * C₁ * R) :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
        (hg.diffContOnCl) (fun z hz ↦ hbound z (hball_sub hz))
    have hsimp : (C₁ * ‖g c‖) / (2 * C₁ * R) = ‖g c‖ / (2 * R) := by
      have hCne : C₁ ≠ 0 := by linarith
      field_simp [hCne, hR.ne']
    linarith
  intro w hw
  have hmvt : ‖g w - g c‖ ≤ (‖g c‖ / (2 * R)) * ‖w - c‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ hg u) hderiv_bound
      (convex_closedBall c R) (mem_closedBall_self hR.le) hw
  have hwc : ‖w - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hw
  have hnonneg : 0 ≤ ‖g c‖ / (2 * R) := by positivity
  have hmul : (‖g c‖ / (2 * R)) * ‖w - c‖ ≤ (‖g c‖ / (2 * R)) * R :=
    mul_le_mul_of_nonneg_left hwc hnonneg
  have hsimp : (‖g c‖ / (2 * R)) * R = (1 / 2) * ‖g c‖ := by
    field_simp [hR.ne']
  linarith

/-- Value-only Cauchy distortion bound for any entire function `f`: a scale-natural
linear value bound `‖f w‖ ≤ C₀ * ‖deriv f c‖ * ((8 * C₀ + 2) * R)` on
`closedBall c ((8 * C₀ + 2) * R)` implies relative first-derivative distortion
`‖deriv f w - deriv f c‖ ≤ (1 / 2) * ‖deriv f c‖` on `closedBall c R`. -/
public theorem deriv_distortion_of_value_bound {f : ℂ → ℂ} {c : ℂ} {R C₀ : ℝ}
    (hf : Differentiable ℂ f) (hR : 0 < R) (hC₀ : 1 ≤ C₀)
    (hbound : ∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
      ‖f w‖ ≤ C₀ * ‖deriv f c‖ * ((8 * C₀ + 2) * R)) :
    ∀ w ∈ closedBall c R, ‖deriv f w - deriv f c‖ ≤ (1 / 2) * ‖deriv f c‖ := by
  have hdf : Differentiable ℂ (deriv f) :=
    differentiableOn_univ.mp ((hf.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn)
  have hderiv_ball : ∀ w ∈ closedBall c ((2 * (2 * C₀) + 1) * R),
      ‖deriv f w‖ ≤ (2 * C₀) * ‖deriv f c‖ := by
    intro w hw
    have hr : 0 < (4 * C₀ + 1) * R := by positivity
    have hball_sub : sphere w ((4 * C₀ + 1) * R) ⊆ closedBall c ((8 * C₀ + 2) * R) := by
      intro z hz
      have hzw : dist z w = (4 * C₀ + 1) * R := mem_sphere.mp hz
      have hwc : dist w c ≤ (2 * (2 * C₀) + 1) * R := mem_closedBall.mp hw
      have htri : dist z c ≤ dist z w + dist w c := dist_triangle z w c
      rw [mem_closedBall]
      linarith
    have hcauchy : ‖deriv f w‖ ≤
        (C₀ * ‖deriv f c‖ * ((8 * C₀ + 2) * R)) / ((4 * C₀ + 1) * R) :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
        (hf.diffContOnCl) (fun z hz ↦ hbound z (hball_sub hz))
    have hsimp : (C₀ * ‖deriv f c‖ * ((8 * C₀ + 2) * R)) / ((4 * C₀ + 1) * R) =
        (2 * C₀) * ‖deriv f c‖ := by
      have hden : 4 * C₀ + 1 ≠ 0 := by linarith
      field_simp [hden, hR.ne']
      ring
    linarith
  exact deriv_distortion_of_ball_bound hdf hR (by linarith) hderiv_ball

/-- Postcritical-product zero-area criterion for `InfiniteReturns`:
requires only a postcritical dynamical derivative bound `M_d`, the return-product
bound `‖critical q c‖ * M_d ≤ K / 32`, and a parameter-derivative doubling bound
`‖deriv (critical q) w‖ ≤ C₁ * ‖deriv (critical q) c‖` on `closedBall c ((2*C₁+1)*R)`. -/
public theorem infiniteReturns_postcritical_product_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ C₁ K : ℝ, 1 ≤ C₁ ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (q : ℕ) (M_d : ℝ),
          0 < M_d ∧ deriv (critical q) c ≠ 0 ∧
          let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
          R ≤ δ ∧
          (∀ w ∈ closedBall c R, ∀ u ∈ closedBall w (1 / (16 * M_d ^ 2)),
            ‖deriv ((quad w)^[q]) u‖ ≤ M_d) ∧
          ‖critical q c‖ * M_d ≤ K / 32 ∧
          (∀ w ∈ closedBall c ((2 * C₁ + 1) * R),
            ‖deriv (critical q) w‖ ≤ C₁ * ‖deriv (critical q) c‖)} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) infiniteReturns_transversality_null
  obtain ⟨hinf, C₁, K, hC₁, hK, hex⟩ := h
  refine And.intro hinf ⟨K, hK, fun δ hδ ↦ ?_⟩
  obtain ⟨q, M_d, hM, hL, hRδ, hpost, hprod, hdoub⟩ := hex δ hδ
  have hLpos : 0 < ‖deriv (critical q) c‖ := norm_pos_iff.mpr hL
  let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
  let ρ : ℝ := 1 / (4 * M_d)
  have hRpos : 0 < R := by positivity
  have hρpos : 0 < ρ := by positivity
  have hcrit_diff : Differentiable ℂ (deriv (critical q)) :=
    differentiableOn_univ.mp (((critical_entire q).differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn)
  have hdist : ∀ w ∈ closedBall c R,
      ‖deriv (critical q) w - deriv (critical q) c‖ ≤ (1 / 2) * ‖deriv (critical q) c‖ :=
    deriv_distortion_of_ball_bound hcrit_diff hRpos hC₁ hdoub
  have hval : ‖critical q c‖ ≤ (1 / 4) * ‖deriv (critical q) c‖ * R := by
    have hrhs : (1 / 4) * ‖deriv (critical q) c‖ * R = K / (32 * M_d) := by
      dsimp only [R]
      field_simp [hM.ne', hLpos.ne']
      ring
    rw [hrhs, le_div_iff₀ (by positivity)]
    linarith
  have hdyn : ∀ w ∈ closedBall c R, ∀ z ∈ closedBall (0 : ℂ) ρ,
      ‖deriv ((quad w)^[q + 1]) z‖ ≤ 1 / 2 :=
    fun w hw ↦ deriv_quad_iterate_succ_le_of_postcritical_bound hM (hpost w hw)
  have htrans : ‖deriv (critical q) c‖ * R ≤ K * (1 - (1 / 2 : ℝ)) * ρ := by
    have heq : ‖deriv (critical q) c‖ * R = K * (1 - (1 / 2 : ℝ)) * ρ := by
      dsimp only [R, ρ]
      field_simp [hM.ne', hLpos.ne']
      ring
    exact heq.le
  exact ⟨q, R, ρ, 1 / 2, hRpos, hRδ, hρpos, by norm_num, by norm_num, hL, hdist, hval, hdyn, htrans⟩

/-- Value-only postcritical-product zero-area criterion for `InfiniteReturns`:
replaces the parameter-derivative doubling bound with a scale-natural linear value bound
on `critical q` itself (no parameter-derivative bound at `w ≠ c` required). -/
public theorem infiniteReturns_postcritical_value_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ C₀ K : ℝ, 1 ≤ C₀ ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (q : ℕ) (M_d : ℝ),
          0 < M_d ∧ deriv (critical q) c ≠ 0 ∧
          let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
          R ≤ δ ∧
          (∀ w ∈ closedBall c R, ∀ u ∈ closedBall w (1 / (16 * M_d ^ 2)),
            ‖deriv ((quad w)^[q]) u‖ ≤ M_d) ∧
          ‖critical q c‖ * M_d ≤ K / 32 ∧
          (∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
            ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R))} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) infiniteReturns_transversality_null
  obtain ⟨hinf, C₀, K, hC₀, hK, hex⟩ := h
  refine And.intro hinf ⟨K, hK, fun δ hδ ↦ ?_⟩
  obtain ⟨q, M_d, hM, hL, hRδ, hpost, hprod, hval_ball⟩ := hex δ hδ
  have hLpos : 0 < ‖deriv (critical q) c‖ := norm_pos_iff.mpr hL
  let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
  let ρ : ℝ := 1 / (4 * M_d)
  have hRpos : 0 < R := by positivity
  have hρpos : 0 < ρ := by positivity
  have hdist : ∀ w ∈ closedBall c R,
      ‖deriv (critical q) w - deriv (critical q) c‖ ≤ (1 / 2) * ‖deriv (critical q) c‖ :=
    deriv_distortion_of_value_bound (critical_entire q) hRpos hC₀ hval_ball
  have hval : ‖critical q c‖ ≤ (1 / 4) * ‖deriv (critical q) c‖ * R := by
    have hrhs : (1 / 4) * ‖deriv (critical q) c‖ * R = K / (32 * M_d) := by
      dsimp only [R]
      field_simp [hM.ne', hLpos.ne']
      ring
    rw [hrhs, le_div_iff₀ (by positivity)]
    linarith
  have hdyn : ∀ w ∈ closedBall c R, ∀ z ∈ closedBall (0 : ℂ) ρ,
      ‖deriv ((quad w)^[q + 1]) z‖ ≤ 1 / 2 :=
    fun w hw ↦ deriv_quad_iterate_succ_le_of_postcritical_bound hM (hpost w hw)
  have htrans : ‖deriv (critical q) c‖ * R ≤ K * (1 - (1 / 2 : ℝ)) * ρ := by
    have heq : ‖deriv (critical q) c‖ * R = K * (1 - (1 / 2 : ℝ)) * ρ := by
      dsimp only [R, ρ]
      field_simp [hM.ne', hLpos.ne']
      ring
    exact heq.le
  exact ⟨q, R, ρ, 1 / 2, hRpos, hRδ, hρpos, by norm_num, by norm_num, hL, hdist, hval, hdyn, htrans⟩

end
end MandelbrotArea.Periods
