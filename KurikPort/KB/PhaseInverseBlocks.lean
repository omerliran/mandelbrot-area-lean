module

public import KB.PhaseInverseLocal

/-!
# Extending the estimate to every point in a phase

Move up the fixed number of levels used in the descendant estimate.
The remaining time is a regular tail at the coarser level followed by a
bounded number of whole returns. Each whole return consists of a single
squaring step and another regular tail. This avoids any assumption that
the marks are dense in the individual continua.
-/

@[expose] public section
noncomputable section

open Set Function Metric MLC

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c z : ℂ} (P : Phases c) {m n i t : ℕ}

private lemma inverse_deriv_chain (c z : ℂ) (u v : ℕ) :
    ‖deriv (f c)^[u + v] z‖ =
      ‖deriv (f c)^[v] ((f c)^[u] z)‖ * ‖deriv (f c)^[u] z‖ := by
  have h := (((Quad.differentiable_f c).iterate v ((f c)^[u] z)).hasDerivAt.comp z
    ((Quad.differentiable_f c).iterate u z).hasDerivAt).deriv
  rw [Nat.add_comm, iterate_add, h, norm_mul]

/-- Scale loss for one regular tail through the designated descendant. -/
def inverseTailCost : ℝ := 64 * P.A ^ P.inverseDepth

theorem inverseTailCost_one : 1 ≤ P.inverseTailCost := by
  unfold inverseTailCost
  have h : 1 ≤ P.A ^ P.inverseDepth := one_le_pow₀ P.one
  linarith

/-- One coarser return starting at a central residue. -/
theorem central_block_derivative (hdepth : m = 0 ∨ m + P.inverseDepth ≤ n)
    (hi : P.p m ∣ i) (hz : z ∈ P.X n i) :
    ‖deriv (f c)^[P.p m] z‖ ≤ 4 * P.inverseTailCost := by
  have hp := P.inv_period_pos m
  have hmn : m ≤ n := by omega
  have hx : z ∈ P.X m 0 := P.inv_phase_central hi ▸ P.inv_phase_sub hmn i hz
  have hsq := P.central_derivative_bound hx
  have h1 : P.X m (i+1) = P.X m 1 := by
    rw [← P.image, P.inv_phase_central hi, P.image]
  have hadd : 1 + (P.p m - 1) = P.p m := by omega
  have he : P.p m ∣ i + 1 + (P.p m - 1) := by
    rw [Nat.add_assoc, hadd]
    exact dvd_add hi (dvd_refl _)
  have ht : P.p m - 1 < P.p m := by omega
  have hreg := P.regular_phase_derivative hdepth ht he (P.inv_phase_map hz 1)
  rw [h1, iterate_one] at hreg
  apply le_of_mul_le_mul_right _ (P.size m 0)
  rw [← hadd, inverse_deriv_chain, iterate_one, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)).trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left hreg (by norm_num)

theorem central_blocks_derivative (hdepth : m = 0 ∨ m + P.inverseDepth ≤ n)
    (hi : P.p m ∣ i) (hz : z ∈ P.X n i) (k : ℕ) :
    ‖deriv (f c)^[P.p m * k] z‖ ≤ (4 * P.inverseTailCost) ^ k := by
  have hpos := one_pos.trans_le P.inverseTailCost_one
  induction k generalizing i z with
  | zero => rw [Nat.mul_zero, iterate_zero, deriv_id, norm_one, pow_zero]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, inverse_deriv_chain, pow_succ]
    exact mul_le_mul (ih (dvd_add hi (dvd_refl _)) (P.inv_phase_map hz (P.p m)))
      (P.central_block_derivative hdepth hi hz) (norm_nonneg _) (by positivity)

/-- An explicit uniform bound depending only on the phase data. -/
def forwardPhaseCost : ℝ :=
  (4 * P.inverseTailCost) ^ (P.b ^ P.inverseDepth) * P.inverseTailCost * P.A ^ P.inverseDepth

theorem forwardPhaseCost_one : 1 ≤ P.forwardPhaseCost := by
  have ht := P.inverseTailCost_one
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith : 1 ≤ 4 * P.inverseTailCost)) ht)
    (one_le_pow₀ P.one)

/-- For a time at most the period ending at the central residue the
forward derivative is bounded in units of the phases at the two ends.
The starting point is arbitrary in its continuum. -/
theorem forward_phase_derivative (ht : t ≤ P.p n) (hi : P.p n ∣ i + t)
    (hz : z ∈ P.X n i) :
    ‖deriv (f c)^[t] z‖ * diam (P.X n i) ≤ P.forwardPhaseCost * diam (P.X n 0) := by
  let m := n - P.inverseDepth
  have hmn : m ≤ n := Nat.sub_le _ _
  have hnm : n ≤ m + P.inverseDepth := by unfold m; omega
  have hdepth : m = 0 ∨ m + P.inverseDepth ≤ n := by unfold m; omega
  let u := t % P.p m
  let k := t / P.p m
  have hsplit : u + P.p m * k = t := Nat.mod_add_div _ _
  have hu : u < P.p m := Nat.mod_lt _ (P.inv_period_pos _)
  have hk : k ≤ P.b ^ P.inverseDepth := Nat.div_le_of_le_mul
    (ht.trans (((strictMono_nat_of_lt_succ P.lt).monotone hnm).trans (P.inv_period_bound _ _)))
  have hmod : P.p m ∣ i + u := by
    apply (Nat.dvd_add_left (dvd_mul_right (P.p m) k)).mp
    rw [Nat.add_assoc, hsplit]
    exact dvd_trans (P.inv_period_dvd hmn) hi
  have hreg : ‖deriv (f c)^[u] z‖ * diam (P.X m i) ≤
      P.inverseTailCost * diam (P.X m 0) := P.regular_phase_derivative hdepth hu hmod hz
  have hpos := one_pos.trans_le P.inverseTailCost_one
  have hblock := (P.central_blocks_derivative hdepth hmod (P.inv_phase_map hz u) k).trans
    (pow_le_pow_right₀ (by linarith [P.inverseTailCost_one]) hk)
  have hr : diam (P.X m 0) ≤ P.A ^ P.inverseDepth * diam (P.X n 0) :=
    (P.inv_phase_step m P.inverseDepth 0).trans
      (mul_le_mul_of_nonneg_left
        (diam_mono (P.inv_phase_sub hnm 0) (P.compact _ _).isBounded)
        (pow_nonneg (zero_le_one.trans P.one) _))
  calc
    _ ≤ ‖deriv (f c)^[t] z‖ * diam (P.X m i) :=
      mul_le_mul_of_nonneg_left (diam_mono (P.inv_phase_sub hmn i)
        (P.compact _ _).isBounded) (norm_nonneg _)
    _ = ‖deriv (f c)^[P.p m * k] ((f c)^[u] z)‖ *
        (‖deriv (f c)^[u] z‖ * diam (P.X m i)) := by
      exact (congrArg (fun a : ℝ => a * diam (P.X m i))
        ((congrArg (fun s : ℕ => ‖deriv (f c)^[s] z‖) hsplit.symm).trans
          (inverse_deriv_chain c z u (P.p m * k)))).trans (mul_assoc _ _ _)
    _ ≤ (4 * P.inverseTailCost) ^ (P.b ^ P.inverseDepth) *
        (P.inverseTailCost * (P.A ^ P.inverseDepth * diam (P.X n 0))) :=
      mul_le_mul hblock (hreg.trans (mul_le_mul_of_nonneg_left hr hpos.le))
        (mul_nonneg (norm_nonneg _) diam_nonneg) (by positivity)
    _ = _ := by unfold forwardPhaseCost; ring

end MandelbrotArea.Kurik.Rate.Phases
