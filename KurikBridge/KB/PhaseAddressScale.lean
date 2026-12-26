module

public import KB.PhaseAddressReturns

/-!
# An accumulating family in rescaled central coordinates

The index zero denotes the accumulation point. Positive indices give
two-period preimages, with second offset increasing by one each time.
-/

@[expose] public section
noncomputable section

open Set Function Metric MLC

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

/-- The order n+j is fixed throughout a family. -/
def returnTime (n j : ℕ) : ℕ → ℕ
  | 0 => P.p (n+j)
  | k+1 => P.p (n+j) + P.p (n+(j+(k+1)))

def returnMark (n j k : ℕ) : ℂ := -P.back (P.returnTime n j k)

def scaledReturn (n j k : ℕ) : ℂ := P.returnMark n j k / (diam (P.X n 0) : ℂ)

def scaledPost (n : ℕ) : Set ℂ :=
  (fun z : ℂ => z / (diam (P.X n 0) : ℂ)) '' closure (range (x c))

theorem returnTime_pos (n j k : ℕ) : 0 < P.returnTime n j k := by
  cases k with
  | zero => exact P.inv_period_pos _
  | succ k => exact Nat.add_pos_left (P.inv_period_pos _) _

theorem returnTime_bound (n j k : ℕ) :
    P.returnTime n j k ≤ P.p n * (2 * P.b ^ (j+k)) := by
  have hu := P.inv_period_bound n (j+k)
  rw [mul_left_comm]
  cases k with
  | zero => exact hu.trans (Nat.le_mul_of_pos_left _ (by decide))
  | succ k =>
    have h := (strictMono_nat_of_lt_succ P.lt).monotone
      (show n+j ≤ n+(j+(k+1)) by omega)
    rw [returnTime]
    omega

theorem returnMark_zero (n j k : ℕ) : (f c)^[P.returnTime n j k] (P.returnMark n j k) = 0 := by
  rw [returnMark, P.iterate_neg_back_sub (P.returnTime_pos n j k) le_rfl,
    Nat.sub_self, P.back_zero]

theorem returnMark_regular (n j k : ℕ) : deriv (f c)^[P.returnTime n j k] (P.returnMark n j k) ≠ 0 :=
  P.neg_back_regular _

theorem returnMark_bounds (n j k : ℕ) :
    P.δ / P.A * diam (P.X (n+j) 0) ≤ ‖P.returnMark n j k‖ ∧
    ‖P.returnMark n j k‖ ≤ diam (P.X (n+j) 0) := by
  cases k with
  | zero => simpa only [returnMark, returnTime, norm_neg] using P.back_period_bounds (n+j)
  | succ k => exact P.reflectedReturn_bounds (show n+j < n+(j+(k+1)) by omega)

theorem scaledPost_zero (n : ℕ) : 0 ∈ P.scaledPost n := by
  exact ⟨0, subset_closure ⟨0, rfl⟩, zero_div _⟩

theorem scaledPost_compact (n : ℕ) : IsCompact (P.scaledPost n) := by
  have hs : range (x c) ⊆ P.X 0 0 := by
    rintro _ ⟨i, rfl⟩
    rw [← P.congr 0 i 0 (by simp [P.start, Nat.mod_one])]
    exact P.mem _ _
  exact ((P.compact 0 0).of_isClosed_subset isClosed_closure
    (closure_minimal hs (P.compact 0 0).isClosed)).image (continuous_id.div_const _)

theorem scaled_dist (n : ℕ) (a b : ℂ) :
    dist (a / (diam (P.X n 0) : ℂ)) (b / (diam (P.X n 0) : ℂ)) =
      dist a b / diam (P.X n 0) := by
  rw [dist_eq_norm, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg diam_nonneg,
    dist_eq_norm]

theorem scaledReturn_norm {q j : ℕ} (hj : q * P.h ≤ j) (n k : ℕ) :
    ‖P.scaledReturn n j k‖ ≤ (1/2 : ℝ) ^ q := by
  rw [scaledReturn, norm_div, Complex.norm_real, Real.norm_of_nonneg diam_nonneg,
    div_le_iff₀ (P.size _ _)]
  exact (P.returnMark_bounds n j k).2.trans
    ((diam_mono (P.inv_phase_sub (Nat.add_le_add_left hj n) 0)
      (P.compact _ _).isBounded).trans (P.phase_decay_pow n q 0))

theorem scaledReturn_close {q k : ℕ} (hk : q * P.h ≤ k) (n j : ℕ) :
    dist (P.scaledReturn n j k) (P.scaledReturn n j 0) ≤ (1/2 : ℝ) ^ q := by
  rw [scaledReturn, scaledReturn, P.scaled_dist, div_le_iff₀ (P.size n 0)]
  cases k with
  | zero => rw [dist_self]; exact mul_nonneg (by positivity) diam_nonneg
  | succ k =>
    exact P.reflectedReturn_close (Nat.le_add_right _ _)
      (show n + q * P.h ≤ n + (j + (k+1)) by omega)

/-- Each fixed pair has positive separation independent of n. -/
theorem scaledReturn_pair_sep (j : ℕ) {k l : ℕ} (hkl : k < l) :
    ∃ η : ℝ, 0 < η ∧ ∀ n, η ≤ dist (P.scaledReturn n j k) (P.scaledReturn n j l) := by
  have hA := zero_lt_one.trans_le P.one
  have hd := P.pos
  cases k with
  | zero =>
    refine ⟨P.δ / P.A / P.A ^ (j+l), by positivity, fun n => ?_⟩
    rw [dist_comm, scaledReturn, scaledReturn, P.scaled_dist, le_div_iff₀ (P.size _ _)]
    cases l with
    | zero => omega
    | succ l => exact P.reflectedReturn_limit_bound
  | succ k =>
    refine ⟨P.δ / P.A / P.A ^ (j+(k+1)), by positivity, fun n => ?_⟩
    rw [scaledReturn, scaledReturn, P.scaled_dist, le_div_iff₀ (P.size _ _)]
    cases l with
    | zero => omega
    | succ l => exact P.reflectedReturn_pair_bound (Nat.add_lt_add_left hkl j)

/-- One clearance constant for the entire family at offset j. -/
def returnClearance (j : ℕ) : ℝ := P.reflectionFactor * (P.δ / P.A) / P.A ^ j

theorem returnClearance_pos (j : ℕ) : 0 < P.returnClearance j :=
  div_pos (mul_pos P.reflectionFactor_pos (div_pos P.pos (zero_lt_one.trans_le P.one)))
    (pow_pos (zero_lt_one.trans_le P.one) _)

theorem scaledReturn_clearance (n j k : ℕ) {w : ℂ} (hw : w ∈ P.scaledPost n) :
    P.returnClearance j ≤ dist (P.scaledReturn n j k) w := by
  obtain ⟨z, hz, rfl⟩ := hw
  rw [scaledReturn, P.scaled_dist, le_div_iff₀ (P.size _ _), dist_eq_norm]
  have hf := P.reflected_clearance (P.back_mem_closure (P.returnTime n j k)) hz
  have hb := (P.returnMark_bounds n j k).1
  rw [returnMark, norm_neg] at hb
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb P.reflectionFactor_pos.le).trans hf)
  rw [returnClearance, div_mul_eq_mul_div, mul_div_assoc, ← mul_assoc P.reflectionFactor (P.δ / P.A) (diam _)]
  have hA := zero_lt_one.trans_le P.one
  exact mul_le_mul_of_nonneg_left
    ((div_le_iff₀' (pow_pos hA _)).mpr (P.inv_phase_step n j 0))
    (mul_nonneg P.reflectionFactor_pos.le (div_nonneg P.pos.le hA.le))

end MandelbrotArea.Kurik.Rate.Phases
