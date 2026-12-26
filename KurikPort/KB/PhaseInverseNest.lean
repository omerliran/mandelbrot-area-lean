module

public import KB.PhaseAddress

/-!
# Scale and orbit facts for the inverse branches

The same depth of refinement sends each descendant into the inner half
of a critical-value-free disk, after the corresponding regular tail.
-/

@[expose] public section
noncomputable section

open Set Function Metric MLC

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

lemma inv_period_pos (n : ℕ) : 0 < P.p n := by
  induction n with
  | zero => rw [P.start]; exact one_pos
  | succ n ih => exact ih.trans (P.lt n)

lemma inv_period_dvd {m n : ℕ} (h : m ≤ n) : P.p m ∣ P.p n := by
  induction n, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ n _ ih => exact dvd_trans ih (P.dvd n)

lemma inv_period_bound (m l : ℕ) : P.p (m + l) ≤ P.p m * P.b ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    refine (P.bdd (m + l)).trans ((Nat.mul_le_mul_left _ ih).trans_eq ?_)
    rw [pow_succ]
    ring

lemma inv_phase_sub {m n : ℕ} (h : m ≤ n) (i : ℕ) : P.X n i ⊆ P.X m i := by
  induction n, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact (P.sub n i).trans ih

lemma inv_phase_step (m l i : ℕ) :
    diam (P.X m i) ≤ P.A ^ l * diam (P.X (m + l) i) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (P.step _ i)
      (pow_nonneg (zero_le_one.trans P.one) _))

lemma inv_phase_image (n i t : ℕ) :
    (f c)^[t] '' P.X n i = P.X n (i + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ', image_comp, ih, P.image, Nat.add_assoc]

lemma inv_phase_map {n i : ℕ} {z : ℂ} (hz : z ∈ P.X n i) (t : ℕ) :
    (f c)^[t] z ∈ P.X n (i + t) := by
  rw [← P.inv_phase_image n i t]
  exact mem_image_of_mem _ hz

lemma inv_phase_central {n i : ℕ} (hi : P.p n ∣ i) : P.X n i = P.X n 0 :=
  P.congr n i 0 hi.modEq_zero_nat

/-- A relative radius valid at every level and every center of the central phase. -/
def inverseRadius : ℝ := min P.δ (1 / 4)

theorem inverseRadius_pos : 0 < P.inverseRadius := lt_min P.pos (by norm_num)

theorem inverseRadius_le : P.inverseRadius ≤ 1 / 4 := min_le_right _ _

theorem inverse_avoids_critical {n t : ℕ} (ht : t < P.p n)
    {a : ℂ} (ha : a ∈ P.X n 0) (i : ℕ) (hi : 1 ≤ i) (hit : i ≤ t) :
    (f c)^[i] 0 ∉ ball a (P.inverseRadius * diam (P.X n 0)) := by
  have hne : i % P.p n ≠ 0 % P.p n := by
    rw [Nat.mod_eq_of_lt (hit.trans_lt ht), Nat.zero_mod]
    omega
  rw [mem_ball_iff_norm]
  refine not_lt.mpr (le_trans ?_ (P.sep n i 0 hne _ (P.mem n i) a ha))
  exact mul_le_mul (min_le_left _ _) (le_max_right _ _) diam_nonneg P.pos.le

/-- One fixed number of levels suffices, irrespective of the period. -/
def inverseDepth : ℕ :=
  (exists_pow_lt_of_lt_one (half_pos P.inverseRadius_pos)
    (show (1 / 2 : ℝ) < 1 by norm_num)).choose * P.h

theorem inverseDepth_small (m i : ℕ) :
    diam (P.X (m + P.inverseDepth) i) < P.inverseRadius * diam (P.X m i) / 2 := by
  have h := exists_pow_lt_of_lt_one (half_pos P.inverseRadius_pos)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine (P.phase_decay_pow m h.choose i).trans_lt ?_
  rw [← div_mul_eq_mul_div]
  exact mul_lt_mul_of_pos_right h.choose_spec (P.size m i)

/-- A single critical step has bounded derivative in the units of its two
phases. Maximizing the norm is sufficient even for nonsymmetric continua. -/
theorem central_derivative_bound {m : ℕ} {z : ℂ} (hz : z ∈ P.X m 0) :
    ‖deriv (f c) z‖ * diam (P.X m 0) ≤ 4 * diam (P.X m 1) := by
  obtain ⟨w, hw, hmax⟩ := (P.compact m 0).exists_isMaxOn (P.conn m 0).nonempty
    (continuous_norm.continuousOn : ContinuousOn (fun w : ℂ => ‖w‖) (P.X m 0))
  have hd : diam (P.X m 0) ≤ 2 * ‖w‖ := by
    apply diam_le_of_subset_closedBall (x := (0 : ℂ)) (norm_nonneg w)
    intro v hv
    rw [mem_closedBall_zero_iff]
    exact hmax hv
  have hs : ‖w‖ ^ 2 ≤ diam (P.X m 1) := by
    have h0 : (0 : ℂ) ∈ P.X m 0 := P.mem m 0
    have hk : MapsTo (f c) (P.X m 0) (P.X m 1) := by
      rw [← P.image m 0]
      exact mapsTo_image _ _
    have h := dist_le_diam_of_mem (P.compact m 1).isBounded (hk hw) (hk h0)
    simpa only [dist_eq_norm, Quad.f_eq, zero_pow (by decide : 2 ≠ 0),
      zero_add, add_sub_cancel_right, norm_pow] using h
  rw [(Quad.hasDerivAt_f c z).deriv, norm_mul, Complex.norm_ofNat]
  calc
    _ ≤ 2 * ‖w‖ * (2 * ‖w‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hmax hz) (by norm_num)) hd diam_nonneg (by positivity)
    _ = 4 * ‖w‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

end MandelbrotArea.Kurik.Rate.Phases
