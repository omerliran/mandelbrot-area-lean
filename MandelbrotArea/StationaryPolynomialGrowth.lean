module

public import MandelbrotArea.StationaryZoomProfile
import MandelbrotArea.StationaryTail
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic growth away from the marked poles

Subtract the affine Taylor polynomial of each noncentral principal part.
At positive distance from the poles, the remainder is bounded by a
cubic in the evaluation radius times the inverse cube of the pole radius.
This gives a summable bound over the whole configuration. The quarter
circle controls the remaining affine function.
-/

open Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {M δ : ℝ} {a b w : ℂ}

private def factor (δ : ℝ) := 1/δ^2 + 3/δ + 132*(1/δ+1)

private lemma factor_pos (dp : 0 < δ) : 0 < factor δ := by
  unfold factor
  positivity

private lemma center_bound (dp : 0 < δ) (m : 1 ≤ M) (coef : ‖b‖ ≤ 132*M)
    (gap : δ ≤ ‖w‖) : ‖pole 0 b w‖ ≤ factor δ * (1+‖w‖)^3 * M := by
  have p := factor_pos dp
  have mp := zero_lt_one.trans_le m
  have d := one_div_le_one_div_of_le (pow_pos dp 2) (pow_le_pow_left₀ dp.le gap 2)
  have c := (div_le_div_of_nonneg_left (norm_nonneg b) dp gap).trans
    (div_le_div_of_nonneg_right coef dp.le)
  have l : 1/δ^2 + 132/δ ≤ factor δ := by
    unfold factor
    simp only [div_eq_mul_inv]
    linarith only [inv_pos.mpr dp]
  rw [pole, sub_zero]
  apply (norm_add_le _ _).trans
  rw [norm_div, norm_pow, norm_one, norm_div]
  have h := add_le_add (d.trans (le_mul_of_one_le_right (by positivity) m)) c
  refine h.trans (le_trans (b := (1/δ^2 + 132/δ)*M) (le_of_eq (by ring)) ?_)
  exact mul_le_mul_of_nonneg_right
    (l.trans (le_mul_of_one_le_right p.le (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))))
    mp.le

private def constantTerm (a b : ℂ) := 1/a^2 - b/a
private def linearTerm (a b : ℂ) := 2/a^3 - b/a^2

private lemma expand (na : a ≠ 0) (nw : w-a ≠ 0) (b : ℂ) :
    pole a b w - (constantTerm a b + linearTerm a b*w) =
      w^2/a^3 * (w/(w-a)^2 - 3/(w-a) + b*(w/(w-a)-1)) := by
  unfold pole constantTerm linearTerm
  field_simp
  ring

private lemma single_bound (dp : 0 < δ) (m : 1 ≤ M) (coef : ‖b‖ ≤ 132*M)
    (na : a ≠ 0) (gap : δ ≤ dist w a) :
    ‖pole a b w - (constantTerm a b + linearTerm a b*w)‖ ≤
      factor δ * (1+‖w‖)^3 * M * (1/‖a‖^3) := by
  rw [dist_eq_norm] at gap
  have mp := zero_lt_one.trans_le m
  have p := factor_pos dp
  have d := div_le_div_of_nonneg_left (norm_nonneg w) (pow_pos dp 2)
    (pow_le_pow_left₀ dp.le gap 2)
  have l : ‖w/(w-a)^2 - 3/(w-a)‖ ≤ (1/δ^2 + 3/δ)*(1+‖w‖)*M := by
    apply (norm_sub_le _ _).trans
    rw [norm_div, norm_pow, norm_div, Complex.norm_ofNat]
    apply (add_le_add d (div_le_div_of_nonneg_left (by norm_num) dp gap)).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) m)
    simp only [div_eq_mul_inv]
    linarith only [show 0 ≤ (δ^2)⁻¹ by positivity, show 0 ≤ δ⁻¹*‖w‖ by positivity]
  have r : ‖b*(w/(w-a)-1)‖ ≤ 132*M*((1/δ+1)*(1+‖w‖)) := by
    rw [norm_mul]
    refine mul_le_mul coef ?_ (norm_nonneg _) (by positivity)
    apply (norm_sub_le _ _).trans
    rw [norm_div, norm_one]
    apply (add_le_add_left (div_le_div_of_nonneg_left (norm_nonneg w) dp gap) 1).trans
    simp only [div_eq_mul_inv]
    linarith only [inv_pos.mpr dp, norm_nonneg w]
  have total : ‖w/(w-a)^2 - 3/(w-a) + b*(w/(w-a)-1)‖ ≤ factor δ * (1+‖w‖) * M :=
    (norm_add_le_of_le l r).trans_eq (by unfold factor; ring)
  rw [expand na (norm_pos_iff.mp (dp.trans_le gap)), norm_mul, norm_div, norm_pow, norm_pow]
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg w) (le_add_of_nonneg_left zero_le_one) 2)
      (by positivity)) total (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

private lemma affine_error (dp : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {I : Finset ℕ} {e b : ℕ → ℂ} {h : ℕ} {M : ℝ} {Q : ℂ → ℂ},
      h ∈ I → e h = 0 →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ dist (e i) (e j)) → 1 ≤ M →
      (∀ i ∈ I, ‖b i‖ ≤ 132*M) → (∀ w, Q w = ∑ i ∈ I, pole (e i) (b i) w) →
      ∃ A B : ℂ, ∀ w : ℂ, (∀ i ∈ I, δ ≤ dist w (e i)) →
        ‖Q w - (A+B*w)‖ ≤ D * (1+‖w‖)^3 * M := by
  obtain ⟨C, cp, total⟩ := tail
  have fp := factor_pos dp
  refine ⟨factor δ * (1+C), by positivity, ?_⟩
  intro I e b h M Q mem zero sep m coef form
  let J := I.erase h
  have sub : J ⊆ I := Finset.erase_subset _ _
  have lower (i) (hi : i ∈ J) : 1 ≤ ‖e i‖ := by
    have l := sep i (sub hi) h mem (Finset.mem_erase.mp hi).1
    rwa [zero, dist_zero_right] at l
  have weight := total J e (fun i hi j hj ↦ sep i (sub hi) j (sub hj)) 1 le_rfl lower
  rw [div_one] at weight
  refine ⟨∑ i ∈ J, constantTerm (e i) (b i), ∑ i ∈ J, linearTerm (e i) (b i), ?_⟩
  intro w gap
  let D := factor δ * (1+‖w‖)^3 * M
  have mp := zero_lt_one.trans_le m
  have dn : 0 ≤ D := by unfold D; positivity
  have base := center_bound dp m (coef h mem)
    (show δ ≤ ‖w‖ by simpa only [zero, dist_zero_right] using gap h mem)
  have rest : ‖∑ i ∈ J, (pole (e i) (b i) w -
      (constantTerm (e i) (b i) + linearTerm (e i) (b i)*w))‖ ≤ D*C := by
    apply (norm_sum_le _ _).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_left weight dn)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ single_bound dp m (coef i (sub hi))
      (norm_pos_iff.mp (zero_lt_one.trans_le (lower i hi))) (gap i (sub hi))
  rw [form, ← Finset.add_sum_erase _ _ mem, zero, Finset.sum_mul,
    ← Finset.sum_add_distrib, add_sub_assoc, ← Finset.sum_sub_distrib]
  exact (norm_add_le_of_le base rest).trans_eq (by unfold D; ring)

private lemma affine_growth {A B : ℂ} {D : ℝ} (dp : 0 < D)
    (edge : ∀ z : ℂ, ‖z‖ = 1/4 → ‖A+B*z‖ ≤ D) (w : ℂ) :
    ‖A+B*w‖ ≤ 4 * D * (1+‖w‖)^3 := by
  have p := edge (1/4) (by norm_num)
  have n := edge (-(1/4)) (by norm_num)
  have a := norm_add_le_of_le p n
  have b := norm_sub_le_of_le p n
  rw [show A+B*(1/4)+(A+B*(-(1/4))) = 2*A by ring, norm_mul, Complex.norm_two] at a
  rw [show A+B*(1/4)-(A+B*(-(1/4))) = B/2 by ring, norm_div, Complex.norm_two] at b
  have h : 1 + ‖w‖ ≤ (1+‖w‖)^3 := le_self_pow₀ (le_add_of_nonneg_right (norm_nonneg _)) (by decide)
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  linarith only [a, dp, mul_le_mul_of_nonneg_right b (norm_nonneg w)]

/-- A cubic estimate for any separated principal parts in the frame chart.
All dependence on the number and location of poles is eliminated. -/
public theorem separated_growth (dp : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {I : Finset ℕ} {e b : ℕ → ℂ} {h : ℕ} {M : ℝ} {Q : ℂ → ℂ},
      h ∈ I → e h = 0 →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ dist (e i) (e j)) → 1 ≤ M →
      (∀ i ∈ I, ‖b i‖ ≤ 132*M) → (∀ w, Q w = ∑ i ∈ I, pole (e i) (b i) w) →
      (∀ w ∈ sphere (0:ℂ) (1/4), ‖Q w‖ ≤ 16*M) →
      ∀ w : ℂ, (∀ i ∈ I, δ ≤ dist w (e i)) → ‖Q w‖ ≤ C * (1+‖w‖)^3 * M := by
  obtain ⟨D, pos, approx⟩ := affine_error (lt_min dp (by norm_num : (0:ℝ) < 1/4))
  refine ⟨D + 4*(16+8*D), by linarith only [pos], ?_⟩
  intro I e b h M Q mem zero sep m coef form edge w gap
  obtain ⟨A, B, err⟩ := approx mem zero sep m coef form
  have mp := zero_lt_one.trans_le m
  have ab (z : ℂ) (hz : ‖z‖ = 1/4) : ‖A+B*z‖ ≤ (16+8*D)*M := by
    have far (i : ℕ) (hi : i ∈ I) : min δ (1/4) ≤ dist z (e i) := by
      apply (min_le_right _ _).trans
      by_cases eq : i = h
      · rw [eq, zero, dist_zero_right, hz]
      have lo := sep i hi h mem eq
      rw [zero, dist_zero_right] at lo
      rw [dist_comm, dist_eq_norm]
      linarith only [lo, hz, norm_sub_norm_le (e i) z]
    have bound := err z far
    rw [norm_sub_rev, hz] at bound
    apply (norm_le_norm_sub_add _ (Q z)).trans
    linarith only [bound, edge z (mem_sphere_zero_iff_norm.mpr hz), mul_pos pos mp]
  apply (norm_le_norm_sub_add _ (A+B*w)).trans
  exact (add_le_add (err w (fun i hi ↦ (min_le_left _ _).trans (gap i hi)))
    (affine_growth (by positivity) ab w)).trans_eq (by ring)

namespace Sample

/-- Unit separation in the smallest frame chart, with the actual cycle labels. -/
public lemma frame_separation (S : Sample) :
    ∀ i ∈ Finset.range S.p, ∀ j ∈ Finset.range S.p, i ≠ j →
      1 ≤ dist (coord (S.X S.h) (S.r S.h) (S.X i)) (coord (S.X S.h) (S.r S.h) (S.X j)) := by
  intro i mi j mj ne
  have rp := S.rp S.hh
  have hi := Finset.mem_range.mp mi
  rw [coord_dist _ _ _ rp, le_div_iff₀ rp, one_mul]
  exact (S.small i hi).trans ((S.fr i hi).2.1 j (Finset.mem_range.mp mj) ne)

/-- The quarter-circle estimate fixes the scale for every actual residue. -/
public lemma frame_coefficients (S : Sample) :
    ∀ i ∈ Finset.range S.p, ‖(S.r S.h : ℂ) * S.b i‖ ≤ 132*S.M := by
  have form := pull_chart S.p S.X S.b (S.X S.h) (S.rp S.hh)
  obtain ⟨M, H, _, base, _, val, _, z, hz, hit⟩ :=
    peak (Finset.mem_range.mpr S.hh) (coord_self _ _) S.frame_separation form
  have nz := mem_sphere_zero_iff_norm.mp hz
  have ne : z ≠ 0 := norm_pos_iff.mp (by rw [nz]; norm_num)
  have small : z ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by rw [nz]; norm_num)
  rw [val z small ne, norm_mul, norm_pow, nz] at hit
  obtain ⟨_, _, _, _, _, _, _, _, _, edge, _⟩ := S.prof.data
  have top : ‖pull S.Q S.f z‖ ≤ 16*S.M := edge z hz
  have b : max 1 ‖(S.r S.h : ℂ)*S.b S.h‖ ≤ 4*S.M := by
    refine max_le (by linarith only [S.prof.one]) ?_
    change M ≤ (1/4:ℝ)^2 * ‖pull S.Q S.f z‖ at hit
    linarith only [base, hit, top]
  intro i mi
  have hi := Finset.mem_range.mp mi
  apply (residue_scaled S.e S.lo.le S.hi S.s S.fr S.close S.step S.hh hi (S.small i hi)).trans
  linarith only [b]

end Sample

namespace Focus

/-- The absolute pullback in frame coordinates, including the normalization. -/
public lemma q_frame_norm (S : Focus) (x : ℂ) :
    ‖S.q x‖ = (‖S.ℓ‖ / S.r S.h)^2 *
      ‖pull S.Q S.f (coord (S.X S.h) (S.r S.h) (S.Ψ x))‖ / S.M := by
  have rp := S.rp S.hh
  have d : deriv S.Ψ x = S.ℓ := by
    have h := ((hasDerivAt_id' x).const_mul S.ℓ).const_add (S.X S.h)
    rw [mul_one] at h
    exact h.deriv
  rw [q, pull, pull, d, Sample.f, (chart_deriv _ _ _).deriv, chart_coord _ _ rp,
    norm_div, norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg rp.le, Real.norm_of_nonneg S.mp.le, div_pow, ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero 2 rp.ne')]

/-- Uniform cubic growth of the normalized differential away from its moving poles. -/
public theorem q_growth {δ : ℝ} (dp : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Focus) (x : ℂ), (∀ y ∈ S.Z, δ ≤ dist x y) →
      ‖S.q x‖ ≤ C * (1+‖x‖)^3 := by
  obtain ⟨C, c, bound⟩ := separated_growth dp
  refine ⟨16^5*C, one_le_mul_of_one_le_of_one_le (by norm_num) c, fun S x gap ↦ ?_⟩
  have rp := S.rp S.hh
  let w := coord (S.X S.h) (S.r S.h) (S.Ψ x)
  have upper : ‖S.ℓ‖ / S.r S.h ≤ 16 := (div_le_iff₀ rp).mpr S.scale_upper
  have lower : 1 ≤ ‖S.ℓ‖ / S.r S.h := (one_le_div rp).mpr S.scale_lower
  have small : 1+‖w‖ ≤ 16*(1+‖x‖) := by
    unfold w
    rw [coord_norm _ _ rp, ← S.psi_zero, S.psi_dist, dist_zero_right, mul_div_right_comm]
    linarith only [mul_le_mul_of_nonneg_right upper (norm_nonneg x)]
  have sep (i) (hi : i ∈ Finset.range S.p) :
      δ ≤ dist w (coord (S.X S.h) (S.r S.h) (S.X i)) := by
    unfold w
    rw [coord_dist _ _ _ rp, ← S.psi_back (S.X i), S.psi_dist, mul_div_right_comm]
    exact (gap (S.B i) ⟨i, Finset.mem_range.mp hi, rfl⟩).trans
      (le_mul_of_one_le_left dist_nonneg lower)
  obtain ⟨_, _, _, _, _, _, _, _, _, edge, _⟩ := S.prof.data
  have estimate : ‖pull S.Q S.f w‖ ≤ C * (1+‖w‖)^3 * S.M :=
    bound (Finset.mem_range.mpr S.hh) (coord_self _ _) S.frame_separation S.prof.one
      S.frame_coefficients (congrFun (pull_chart S.p S.X S.b (S.X S.h) rp)) edge w sep
  have cp := zero_lt_one.trans_le c
  have scaled := estimate.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) small 3) cp.le) S.mp.le)
  rw [S.q_frame_norm, div_le_iff₀ S.mp]
  refine (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans lower) upper 2) scaled
    (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end Focus

end
end MandelbrotArea.Periods.Stationary
