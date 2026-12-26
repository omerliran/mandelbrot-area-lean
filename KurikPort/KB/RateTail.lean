module

public import KB.RateEndpoints

/-!
# Inverting the regular tail of a return at both endpoints

Scale the target by the central diameter and the input by its square.
The scaled polynomial has regular inverse branches on every disk
avoiding the earlier critical marks.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory MLC
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

def tailPoly (n : ℕ) (z : ℂ) :=
  (f c)^[P.p n - 1] (c + (P.rad n : ℂ)^2 * z) / (P.rad n : ℂ)

theorem tail_at_zero (n : ℕ) : P.tailPoly n 0 = P.endpoint n := by
  have hx : (f c)^[P.p n-1] c = x c (P.p n) := by
    conv_rhs => rw [← Nat.sub_add_cancel (P.positive_period n), x, iterate_succ_apply]
    simp [f]
  simp only [tailPoly, mul_zero, add_zero, hx, endpoint]

theorem tail_lifts (n : ℕ) : DiskLifts (P.tailPoly n) (P.earlier n) := by
  have hr := P.rad_pos n
  have hr' := P.rad_ne n
  let r := (P.rad n : ℂ)
  have hnorm : ‖r‖ = P.rad n := (Complex.norm_real _).trans (Real.norm_of_nonneg hr.le)
  have hne : r ≠ 0 := hr'
  let t := P.p n - 1
  have hdiff := (Quad.differentiable_f c).iterate t
  constructor
  · exact (hdiff.comp ((differentiable_id.const_mul (r^2)).const_add c)).div_const r
  intro v R hR hs
  let b := c + r^2 * v
  let a := (f c)^[t] b
  have ht : P.tailPoly n v = a / r := rfl
  have hscale (z : ℂ) : dist (z / r) (P.tailPoly n v) = dist z a / P.rad n := by
    rw [ht, dist_eq_norm, ← sub_div, norm_div, hnorm, dist_eq_norm]
  have havoid (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ t) :
      (f c)^[j] 0 ∉ ball a (R * P.rad n) := by
    intro hz
    have hlt : j < P.p n := by have := P.positive_period n; unfold t at hj; omega
    have he : x c j / r ∈ P.earlier n :=
      ⟨x c j, ⟨⟨j,hlt⟩,rfl⟩,rfl⟩
    exact hs (mem_ball.mpr ((hscale (x c j)).trans_lt
      ((div_lt_iff₀ hr).mpr (mem_ball.mp hz)))) he
  obtain ⟨G, hd, hi, hg⟩ := Quad.NT.exists_inverse_branch c (mul_pos hR hr)
    t b havoid (mem_ball_self (mul_pos hR hr))
  have hm : MapsTo (fun z : ℂ => r*z) (ball (P.tailPoly n v) R) (ball a (R*P.rad n)) := by
    intro z hz
    exact mem_ball.mpr ((div_lt_iff₀ hr).mp ((hscale (r*z)).symm.trans_lt
      (by rw [mul_div_cancel_left₀ _ hne]; exact mem_ball.mp hz)))
  refine ⟨fun z => (G (r*z)-c) / r^2,
    ((hd.comp (by fun_prop) hm).sub_const _).div_const _, ?_, ?_⟩
  · intro z hz
    change (f c)^[t] (c + r^2 * ((G (r*z)-c) / r^2)) / r = z
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hne), add_sub_cancel,
      hi _ (hm hz), mul_div_cancel_left₀ _ hne]
  · change (G (r * (a / r)) - c) / r^2 = v
    rw [mul_div_cancel₀ _ hne, show G a = b from hg]
    unfold b
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero _ hne)]

theorem tail_slope (n : ℕ) :
    ‖deriv (P.tailPoly n) 0‖ = ‖deriv (f c)^[P.p n - 1] c‖ * P.rad n := by
  let r := (P.rad n : ℂ)
  let t := P.p n - 1
  have hr := P.rad_pos n
  have ha : HasDerivAt (fun z => c + r^2*z) (r^2) (0 : ℂ) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (r^2)).const_add c
  have hd := ((Quad.differentiable_f c).iterate t c).hasDerivAt
  have h := (HasDerivAt.comp_of_eq (x := (0 : ℂ)) hd ha
    (by simp)).div_const r
  rw [show deriv (P.tailPoly n) 0 = _ from h.deriv, norm_div, norm_mul, norm_pow,
    show ‖r‖ = P.rad n by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]]
  unfold t
  field_simp

def baseCost := P.inverseCost / (P.δ / P.A)^2 + 2*P.inverseCost

theorem baseCost_pos : 0 < P.baseCost := by
  have h := P.inverseCost_pos
  unfold baseCost
  positivity

theorem cost_zero (n : ℕ) : liftCost (P.tailPoly n) 0 ≤ P.baseCost := by
  let t := P.p n - 1
  have h1 : 1 + t = P.p n := by have := P.positive_period n; unfold t; omega
  have ht : t < P.p n := by omega
  obtain ⟨G, H, _, hlo, hhi⟩ := P.phase_inverse_marks ht
    (show P.p n ∣ 1 + t by rw [h1])
  have hmul := H.deriv_mul
  have hshift : (f c)^[t] (x c 1) = x c (1+t) := by
    rw [add_comm]
    exact (iterate_add_apply (f c) t 1 0).symm
  rw [hshift, x_one] at hmul
  let y := ‖deriv G (x c (1+t))‖
  have he : ‖deriv (P.tailPoly n) 0‖ * (y / P.rad n) = 1 := by
    rw [P.tail_slope, mul_assoc, mul_div_cancel₀ _ (P.rad_pos n).ne']
    exact hmul
  have hr := P.rad_pos n
  have hC := P.inverseCost_pos
  have hb := div_pos P.pos (zero_lt_one.trans_le P.one)
  have hlo' : (P.δ / P.A)^2 / P.inverseCost ≤ y / P.rad n := by
    rw [le_div_iff₀ hr]
    apply le_of_mul_le_mul_right _ hr
    rw [mul_assoc, ← sq, div_mul_eq_mul_div, ← mul_pow]
    exact (div_le_div_of_nonneg_right (P.phase_one_bounds n).1 hC.le).trans hlo
  have hhi' : y / P.rad n ≤ 2 * P.inverseCost := by
    rw [div_le_iff₀ hr]
    apply le_of_mul_le_mul_right _ hr
    refine hhi.trans ((mul_le_mul_of_nonneg_left (P.phase_one_bounds n).2 hC.le).trans_eq ?_)
    unfold rad
    ring
  have hInv : ‖deriv (P.tailPoly n) 0‖ ≤ P.inverseCost / (P.δ / P.A)^2 := by
    rw [eq_inv_of_mul_eq_one_left he]
    exact (inv_anti₀ (by positivity) hlo').trans_eq (by rw [inv_div])
  rw [liftCost, norm_zero, zero_add, ← eq_inv_of_mul_eq_one_right he]
  exact add_le_add hInv hhi'

theorem exists_ordinary :
    ∃ B : ℝ, 0 < B ∧ P.baseCost ≤ B ∧
      ∀ n, ∃ v : ℂ, P.tailPoly n v = -P.endpoint n ∧ liftCost (P.tailPoly n) v ≤ B := by
  obtain ⟨N, hN⟩ := P.endpoint_chains
  have h := P.baseCost_pos
  refine ⟨128^(N+2) * P.baseCost, by positivity,
    le_mul_of_one_le_left h.le (one_le_pow₀ (by norm_num)), fun n => ?_⟩
  obtain ⟨C, hc, hn, _⟩ := hN n
  rw [← P.tail_at_zero n] at hc
  obtain ⟨v, hv, hcost⟩ := (P.tail_lifts n).chain C hc
  rw [P.tail_at_zero] at hv
  refine ⟨v, hv, hcost.trans (mul_le_mul ?_ (P.cost_zero n) (liftCost_nonneg _ _)
    (by positivity))⟩
  exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hn 2)

theorem clearance_le : P.clearance ≤ P.δ / P.A :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem endpoint_disk (n : ℕ) {a : ℂ} (ha : P.clearance ≤ infDist a (P.earlier n)) :
    ball a P.clearance ⊆ (P.earlier n)ᶜ := by
  intro z hz hm
  exact (mem_ball.mp hz).not_ge ((ha.trans (infDist_le_dist_of_mem hm)).trans_eq (dist_comm _ _))

end MandelbrotArea.Kurik.Rate.Phases
