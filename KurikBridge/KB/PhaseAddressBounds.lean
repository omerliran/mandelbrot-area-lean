module

public import KB.PhaseAddress

/-!
# Sizes of period returns and of the critical value phase

The forward and backward returns over one period are in different
children from the origin. Squaring carries that separation to phase one.
-/

public section

open Set Function Metric

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

private theorem period_ne_zero_mod (n : ℕ) : ¬ P.p n ≡ 0 [MOD P.p (n+1)] := by
  have hp := (strictMono_nat_of_lt_succ P.lt).monotone (Nat.zero_le n)
  rw [P.start] at hp
  exact fun h => (P.lt n).not_ge (Nat.le_of_dvd hp (Nat.modEq_zero_iff_dvd.mp h))

/-- Different children are separated in units of the parent of the first point. -/
theorem child_sep {n i j : ℕ} {z w : ℂ} (hi : z ∈ P.X (n+1) i)
    (hj : w ∈ P.X (n+1) j) (hij : ¬ i ≡ j [MOD P.p (n+1)]) :
    P.δ / P.A * diam (P.X n i) ≤ ‖z - w‖ := by
  have hA : 0 < P.A := lt_of_lt_of_le zero_lt_one P.one
  calc
    _ ≤ P.δ / P.A * (P.A * diam (P.X (n+1) i)) :=
      mul_le_mul_of_nonneg_left (P.step n i) (div_nonneg P.pos.le hA.le)
    _ = P.δ * diam (P.X (n+1) i) := by rw [← mul_assoc, div_mul_cancel₀ _ hA.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_left (le_max_left _ _) P.pos.le).trans
      (P.sep _ _ _ hij z hi w hj)

/-- Adding one period to the backward time changes the child at the next level. -/
theorem back_step_bounds {n s i : ℕ} (hi : P.p n ∣ i + s) :
    P.δ / P.A * diam (P.X n i) ≤ ‖P.back (s + P.p n) - P.back s‖ ∧
    ‖P.back (s + P.p n) - P.back s‖ ≤ diam (P.X n i) := by
  have hi' : P.p n ∣ i + (s + P.p n) := by rw [← add_assoc]; exact dvd_add hi dvd_rfl
  refine ⟨?_, by
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem (P.compact _ _).isBounded (P.back_mem hi') (P.back_mem hi)⟩
  obtain ⟨j, hj⟩ := P.exists_back_index (n+1) (s + P.p n)
  obtain ⟨k, hk⟩ := P.exists_back_index (n+1) s
  have hji := Nat.ModEq.add_right_cancel' (s + P.p n)
    (((P.dvd n).trans hj).modEq_zero_nat.trans hi'.zero_modEq_nat)
  rw [← P.congr n j i hji]
  refine P.child_sep (P.back_mem hj) (P.back_mem hk) ?_
  intro he
  have hjs := (he.add_right s).trans hk.modEq_zero_nat
  rw [← add_assoc] at hj
  exact P.period_ne_zero_mod n
    (Nat.ModEq.add_left_cancel' (j+s) (by
      rw [add_zero]
      exact hj.modEq_zero_nat.trans hjs.symm))

theorem back_period_bounds (n : ℕ) :
    P.δ / P.A * diam (P.X n 0) ≤ ‖P.back (P.p n)‖ ∧
    ‖P.back (P.p n)‖ ≤ diam (P.X n 0) := by
  simpa using P.back_step_bounds (n := n) (s := 0) (i := 0) (dvd_zero _)

theorem x_period_bounds (n : ℕ) :
    P.δ / P.A * diam (P.X n 0) ≤ ‖x c (P.p n)‖ ∧
    ‖x c (P.p n)‖ ≤ diam (P.X n 0) := by
  have hz : (0 : ℂ) ∈ P.X (n+1) 0 := P.mem _ 0
  have hp : x c (P.p n) ∈ P.X n 0 := by
    rw [← P.congr n (P.p n) 0 (dvd_refl _).modEq_zero_nat]
    exact P.mem _ _
  constructor
  · have h := P.child_sep hz (P.mem (n+1) (P.p n))
      (fun h => P.period_ne_zero_mod n h.symm)
    simpa only [zero_sub, norm_neg] using h
  · simpa only [dist_zero_right] using
      dist_le_diam_of_mem (P.compact n 0).isBounded hp (P.sub n 0 hz)

/-- The diameter of phase one is comparable to the square of the central diameter. -/
theorem phase_one_bounds (n : ℕ) :
    (P.δ / P.A * diam (P.X n 0)) ^ 2 ≤ diam (P.X n 1) ∧
    diam (P.X n 1) ≤ 2 * diam (P.X n 0) ^ 2 := by
  have hz : (0 : ℂ) ∈ P.X n 0 := P.mem n 0
  have hA : 0 < P.A := lt_of_lt_of_le zero_lt_one P.one
  have hpoint (w : ℂ) (hw : w ∈ P.X n 0) : ‖w‖ ≤ diam (P.X n 0) := by
    simpa only [dist_zero_right] using dist_le_diam_of_mem (P.compact n 0).isBounded hw hz
  have hsq (w : ℂ) : dist (MLC.f c w) (MLC.f c 0) = ‖w‖ ^ 2 := by
    simp [dist_eq_norm, MLC.f, norm_pow]
  rw [← P.image n 0]
  constructor
  · have hp : x c (P.p n) ∈ P.X n 0 := by
      rw [← P.congr n (P.p n) 0 (dvd_refl _).modEq_zero_nat]
      exact P.mem _ _
    have hb := (P.compact n 1).isBounded
    rw [← P.image n 0] at hb
    have h := dist_le_diam_of_mem hb (mem_image_of_mem (MLC.f c) hp) (mem_image_of_mem _ hz)
    rw [hsq] at h
    exact (pow_le_pow_left₀ (mul_nonneg (div_nonneg P.pos.le hA.le) diam_nonneg)
      (P.x_period_bounds n).1 2).trans h
  · refine diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨w, hw, rfl⟩ _ ⟨z, hzw, rfl⟩
    refine (dist_triangle_right _ _ (MLC.f c 0)).trans ?_
    rw [hsq, hsq, two_mul]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hpoint w hw) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hpoint z hzw) 2)

end MandelbrotArea.Kurik.Rate.Phases
