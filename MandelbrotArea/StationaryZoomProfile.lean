module

public import MandelbrotArea.StationaryFocus
import MandelbrotArea.StationaryFar
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal bounds in nearest-neighbor coordinates

Use the actual cycle marks in the smallest frame chart. Its quarter
circle controls the residues, and the far sum is bounded there after
removing the finitely many near terms. Passing to the complex scale
changes distances by a factor between one and sixteen.
-/

open Set Metric
open scoped Classical

namespace MandelbrotArea.Periods.Stationary.Focus
noncomputable section

/-- Normalized differential in the chart sending the two chosen marks to zero and one. -/
@[expose] public def q (S : Focus) (x : ℂ) := pull S.Q S.Ψ x / (S.M:ℂ)

/-- The rescaled differential is analytic away from the rescaled cycle. -/
public theorem q_local (S : Focus) {x : ℂ} (off : x ∉ S.Z) : AnalyticAt ℂ S.q x := by
  have a : AnalyticAt ℂ S.Ψ x := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have b : AnalyticAt ℂ S.Q (S.Ψ x) := by
    refine Finset.analyticAt_fun_sum (f := fun i ↦ pole (S.X i) (S.b i)) (Finset.range S.p)
      fun i hi ↦ ?_
    have n : S.Ψ x - S.X i ≠ 0 := by
      refine sub_ne_zero.mpr fun e ↦ off ⟨i, Finset.mem_range.mp hi, ?_⟩
      exact (congrArg S.back e.symm).trans (S.back_psi x)
    unfold pole
    exact (analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow _) (pow_ne_zero _ n)).add
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) n)
  exact ((a.deriv.pow 2).mul (b.comp a)).div_const

private def zoom (S : Focus) := S.ℓ / (S.r S.h : ℂ)

private lemma zoom_bounds (S : Focus) : 1 ≤ ‖S.zoom‖ ∧ ‖S.zoom‖ ≤ 16 := by
  have rp := S.rp S.hh
  rw [zoom, norm_div, Complex.norm_real, Real.norm_of_nonneg rp.le, le_div_iff₀ rp,
    one_mul, div_le_iff₀ rp]
  exact ⟨S.scale_lower, S.scale_upper⟩

private lemma zoom_mark (S : Focus) (i : ℕ) :
    S.zoom * S.B i = coord (S.X S.h) (S.r S.h) (S.X i) := by
  rw [zoom, B, back, coord, div_mul_eq_mul_div, mul_div_cancel₀ _ S.scale_ne]

private lemma q_norm (S : Focus) (x : ℂ) :
    ‖S.q x‖ = ‖S.zoom‖^2 * ‖pull S.Q S.f (S.zoom*x)‖ / S.M := by
  have rn := Complex.ofReal_ne_zero.mpr (S.rp S.hh).ne'
  have d : deriv S.Ψ x = S.ℓ := by
    have h := ((hasDerivAt_id' x).const_mul S.ℓ).const_add (S.X S.h)
    rw [mul_one] at h
    exact h.deriv
  have eq : S.f (S.zoom*x) = S.Ψ x := by
    rw [Sample.f, chart, zoom, ← mul_assoc, mul_div_cancel₀ _ rn, Ψ]
  have val : pull S.Q S.Ψ x = S.zoom^2 * pull S.Q S.f (S.zoom*x) := by
    rw [pull, pull, d, eq, Sample.f, (chart_deriv _ _ _).deriv,
      ← mul_assoc, ← mul_pow, zoom, div_mul_cancel₀ _ rn]
  rw [q, val, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg S.mp.le]

/-- The peak in the frame chart stays on a fixed annulus in nearest-neighbor coordinates. -/
public theorem q_peak (S : Focus) :
    ∃ x : ℂ, 1/64 ≤ ‖x‖ ∧ ‖x‖ ≤ 1/4 ∧ 1 ≤ ‖S.q x‖ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, w, edge, hit⟩ := S.prof.data
  obtain ⟨lo, hi⟩ := S.zoom_bounds
  have pos := zero_lt_one.trans_le lo
  have nw := mem_sphere_zero_iff_norm.mp edge
  refine ⟨w/S.zoom, ?_, ?_, ?_⟩
  · rw [norm_div, nw, le_div_iff₀ pos]
    linarith only [hi]
  · rw [norm_div, nw, div_le_iff₀ pos]
    linarith only [lo]
  · rw [S.q_norm, mul_div_cancel₀ _ (norm_pos_iff.mp pos), one_le_div S.mp]
    exact hit.trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ lo))

private def mark (S : Focus) (i : ℕ) := coord (S.X S.h) (S.r S.h) (S.X i)

private def coeff (S : Focus) (i : ℕ) := (S.r S.h : ℂ) * S.b i

private lemma spacing (S : Focus) :
    ∀ i ∈ Finset.range S.p, ∀ j ∈ Finset.range S.p, i ≠ j → 1 ≤ dist (S.mark i) (S.mark j) := by
  intro i mi j mj diff
  have hi := Finset.mem_range.mp mi
  have rp := S.rp S.hh
  rw [mark, mark, coord_dist _ _ _ rp, le_div_iff₀ rp, one_mul]
  exact (S.small i hi).trans ((S.fr i hi).2.1 j (Finset.mem_range.mp mj) diff)

private lemma frame_sum (S : Focus) :
    pull S.Q S.f = fun w ↦ ∑ i ∈ Finset.range S.p, pole (S.mark i) (S.coeff i) w :=
  pull_chart S.p S.X S.b (S.X S.h) (S.rp S.hh)

private lemma edge_bound (S : Focus) :
    ∀ w ∈ sphere (0:ℂ) (1/4), ‖pull S.Q S.f w‖ ≤ 16*S.M := by
  obtain ⟨_, _, _, _, _, _, _, _, _, edge, _⟩ := S.prof.data
  exact edge

/-- Recover the residue bound for the actual cycle from its quarter-circle bound. -/
private lemma frame_coeff (S : Focus) :
    ∀ i ∈ Finset.range S.p, ‖S.coeff i‖ ≤ 132*S.M := by
  obtain ⟨M, H, _, base, _, val, _, w, edge, hit⟩ :=
    peak (Finset.mem_range.mpr S.hh) (coord_self _ _) S.spacing S.frame_sum
  have nw := mem_sphere_zero_iff_norm.mp edge
  have nz : w ≠ 0 := norm_pos_iff.mp (by rw [nw]; norm_num)
  have hw : w ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by rw [nw]; norm_num)
  rw [val w hw nz, norm_mul, norm_pow, nw] at hit
  have b : max 1 ‖S.coeff S.h‖ ≤ 4*S.M := by
    refine max_le (by linarith only [S.prof.one]) ?_
    linarith only [base, hit, S.edge_bound w edge]
  intro i mi
  have hi := Finset.mem_range.mp mi
  refine (residue_scaled S.e S.lo.le S.hi S.s S.fr S.close S.step S.hh hi (S.small i hi)).trans ?_
  change 33 * max 1 ‖S.coeff S.h‖ ≤ 132*S.M
  linarith only [b]

private lemma near_bound {δ M : ℝ} {w a b : ℂ} (dp : 0 < δ) (m : 1 ≤ M)
    (coef : ‖b‖ ≤ 132*M) (gap : δ ≤ dist w a) :
    ‖pole a b w‖ ≤ (1/δ^2 + 132/δ)*M := by
  rw [dist_eq_norm] at gap
  have d := one_div_le_one_div_of_le (pow_pos dp 2) (pow_le_pow_left₀ dp.le gap 2)
  have c := (div_le_div_of_nonneg_left (norm_nonneg b) dp gap).trans
    (div_le_div_of_nonneg_right coef dp.le)
  unfold pole
  apply (norm_add_le _ _).trans
  rw [norm_div, norm_pow, norm_one, norm_div, add_mul, div_mul_eq_mul_div 132]
  exact add_le_add (d.trans (le_mul_of_one_le_right (by positivity) m)) c

private lemma frame_bound (R : ℝ) (r : 1 ≤ R) {δ : ℝ} (dp : 0 < δ) :
    ∃ C : ℝ, ∀ (S : Focus) (w : ℂ), w ∈ ball (0:ℂ) R →
      (∀ i < S.p, δ ≤ dist w (S.mark i)) → ‖pull S.Q S.f w‖ ≤ C*S.M := by
  obtain ⟨L, _, far_part⟩ := far R r
  obtain ⟨N, count⟩ := disk_count (2*R) (by linarith only [r])
  let D := 1/δ^2 + 132/δ
  have dn : 0 ≤ D := by unfold D; positivity
  refine ⟨N*D + L, fun S w hw gap ↦ ?_⟩
  let I := Finset.range S.p
  let P := fun i ↦ ‖S.mark i‖ ≤ 2*R
  let J := I.filter P
  have sub : J ⊆ I := Finset.filter_subset _ _
  have n := count J S.mark (fun i hi j hj ↦ S.spacing i (sub hi) j (sub hj))
    (fun _ h ↦ (Finset.mem_filter.mp h).2)
  have b := (far_part (Finset.mem_range.mpr S.hh) (coord_self _ _) S.spacing S.prof.one
    S.frame_coeff (congrFun S.frame_sum) S.edge_bound).2 w hw
  have near : ‖∑ i ∈ J, pole (S.mark i) (S.coeff i) w‖ ≤ N*(D*S.M) := by
    apply (norm_sum_le _ _).trans
    refine (Finset.sum_le_card_nsmul _ _ (D*S.M) (fun i hi ↦
      near_bound dp S.prof.one (S.frame_coeff i (sub hi))
        (gap i (Finset.mem_range.mp (sub hi))))).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n) (mul_nonneg dn S.mp.le)
  simp only [S.frame_sum]
  rw [← Finset.sum_filter_add_sum_filter_not I P]
  exact (norm_add_le_of_le near b).trans_eq (by ring)

/-- Uniform boundedness on every fixed disk at positive distance from the cycle. -/
public theorem q_bound (R : ℝ) {δ : ℝ} (dp : 0 < δ) :
    ∃ C : ℝ, ∀ (S : Focus) (x : ℂ), ‖x‖ ≤ R → (∀ y ∈ S.Z, δ ≤ dist x y) → ‖S.q x‖ ≤ C := by
  obtain ⟨C, bound⟩ := frame_bound (16*|R|+1) (by linarith only [abs_nonneg R]) dp
  refine ⟨16^2*C, fun S x hx gap ↦ ?_⟩
  obtain ⟨lo, hi⟩ := S.zoom_bounds
  have hw : S.zoom*x ∈ ball (0:ℂ) (16*|R|+1) := by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_mul hi (hx.trans (le_abs_self R)) (norm_nonneg x) (by norm_num)).trans_lt
      (lt_add_one _)
  have d (i : ℕ) (hi : i < S.p) : δ ≤ dist (S.zoom*x) (S.mark i) := by
    rw [mark, ← S.zoom_mark, dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
    exact (gap _ ⟨i, hi, rfl⟩).trans (le_mul_of_one_le_left dist_nonneg lo)
  rw [S.q_norm, div_le_iff₀ S.mp, mul_assoc (16^2)]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hi 2) (bound S _ hw d)
    (norm_nonneg _) (by positivity)

end
end MandelbrotArea.Periods.Stationary.Focus
