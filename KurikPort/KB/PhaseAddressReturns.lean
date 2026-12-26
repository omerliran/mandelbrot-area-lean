module

public import KB.PhaseAddressClearance

/-!
# Reflected regular preimages accumulating at a reflected return

For periods of orders m and k, reflect the mark of backward time
p(m) + p(k). At fixed m these approach the reflected one-period mark.
The lower bounds use the diameter at any earlier level, so they persist
under rescaling and passage to a limit with fixed level offsets.
-/

@[expose] public section
noncomputable section

open Set Function Metric MLC

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

theorem iterate_back_sub {i s : ℕ} (h : i ≤ s) :
    (f c)^[i] (P.back s) = P.back (s-i) := by
  simpa only [Nat.sub_add_cancel h] using P.iterate_back_add (s-i) i

theorem iterate_neg_back_sub {i s : ℕ} (hi : 0 < i) (h : i ≤ s) :
    (f c)^[i] (-P.back s) = P.back (s-i) := by
  rw [← P.iterate_back_sub h]
  cases i with
  | zero => exact False.elim (by omega)
  | succ t =>
    rw [iterate_succ_apply, iterate_succ_apply]
    simp only [f, neg_sq]

theorem neg_back_regular (s : ℕ) : deriv (f c)^[s] (-P.back s) ≠ 0 := by
  rw [(Quad.hasDerivAt_iterate c _ s).deriv]
  refine Finset.prod_ne_zero_iff.mpr (fun i hi => mul_ne_zero two_ne_zero ?_)
  have his := Finset.mem_range.mp hi
  by_cases hi0 : i = 0
  · subst i
    exact neg_ne_zero.mpr (P.back_ne_zero his)
  rw [P.iterate_neg_back_sub (Nat.pos_of_ne_zero hi0) his.le]
  exact P.back_ne_zero (by omega)

/-- An ordinary preimage of zero with an intermediate landing at the
second backward mark. -/
def reflectedReturn (m k : ℕ) : ℂ := -P.back (P.p m + P.p k)

theorem reflectedReturn_landing (m k : ℕ) :
    (f c)^[P.p m] (P.reflectedReturn m k) = P.back (P.p k) := by
  rw [reflectedReturn, P.iterate_neg_back_sub (P.inv_period_pos m) (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem reflectedReturn_zero (m k : ℕ) :
    (f c)^[P.p m + P.p k] (P.reflectedReturn m k) = 0 := by
  rw [add_comm, iterate_add_apply, P.reflectedReturn_landing, P.iterate_back]

theorem reflectedReturn_regular (m k : ℕ) :
    deriv (f c)^[P.p m + P.p k] (P.reflectedReturn m k) ≠ 0 :=
  P.neg_back_regular _

private theorem period_split {k l : ℕ} (h : k < l) :
    ¬ P.p k ≡ P.p l [MOD P.p (k+1)] := by
  intro he
  have hd := he.trans (P.inv_period_dvd h).modEq_zero_nat
  exact (P.lt k).not_ge (Nat.le_of_dvd (P.inv_period_pos k) (Nat.modEq_zero_iff_dvd.mp hd))

/-- Pair separation when the first mark starts in the central phase and
the two residues are different after d+1 refinements. -/
theorem back_split_bound {n d s t : ℕ} (hs : P.p n ∣ s)
    (hne : ¬ s ≡ t [MOD P.p (n+d+1)]) :
    P.δ / P.A / P.A ^ d * diam (P.X n 0) ≤ dist (P.back s) (P.back t) := by
  obtain ⟨i, hi⟩ := P.exists_back_index (n+d+1) s
  obtain ⟨j, hj⟩ := P.exists_back_index (n+d+1) t
  have hm : P.p n ∣ i + s := (P.inv_period_dvd (by omega : n ≤ n+d+1)).trans hi
  have hi0 : P.p n ∣ i := (Nat.dvd_add_iff_left hs).mpr hm
  have he : ¬ i ≡ j [MOD P.p (n+d+1)] := fun h => hne
    (h.add_left_cancel (hi.modEq_zero_nat.trans hj.zero_modEq_nat))
  have hA := zero_lt_one.trans_le P.one
  rw [dist_eq_norm, ← P.inv_phase_central hi0, div_mul_eq_mul_div, mul_div_assoc]
  refine le_trans ?_ (P.child_sep (P.back_mem hi) (P.back_mem hj) he)
  exact mul_le_mul_of_nonneg_left
    ((div_le_iff₀' (pow_pos hA _)).mpr (P.inv_phase_step n d i)) (div_nonneg P.pos.le hA.le)

theorem reflectedReturn_bounds {m k : ℕ} (hmk : m < k) :
    P.δ / P.A * diam (P.X m 0) ≤ ‖P.reflectedReturn m k‖ ∧
    ‖P.reflectedReturn m k‖ ≤ diam (P.X m 0) := by
  have hdiv : P.p m ∣ P.p m + P.p k := dvd_add dvd_rfl (P.inv_period_dvd hmk.le)
  have hne : ¬ P.p m + P.p k ≡ 0 [MOD P.p (m+1)] := by
    intro he
    apply P.period_split hmk
    exact ((P.inv_period_dvd hmk).modEq_zero_nat.add_right_cancel
      (b := 0) (by simpa only [zero_add] using he)).trans (P.inv_period_dvd hmk).zero_modEq_nat
  rw [reflectedReturn, norm_neg]
  constructor
  · simpa using P.back_split_bound (d := 0) hdiv hne
  · have hz : (0 : ℂ) ∈ P.X m 0 := P.mem _ 0
    have hb : P.back (P.p m + P.p k) ∈ P.X m 0 := P.back_mem (by rwa [zero_add])
    simpa only [dist_zero_right] using dist_le_diam_of_mem (P.compact _ _).isBounded hb hz

theorem reflectedReturn_clearance {m k : ℕ} (hmk : m < k)
    {z : ℂ} (hz : z ∈ closure (range (x c))) :
    P.reflectionFactor * (P.δ / P.A * diam (P.X m 0)) ≤ dist (P.reflectedReturn m k) z := by
  have hb := (P.reflectedReturn_bounds hmk).1
  rw [reflectedReturn, norm_neg] at hb
  rw [reflectedReturn, dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left hb P.reflectionFactor_pos.le).trans
    (P.reflected_clearance (P.back_mem_closure _) hz)

theorem reflectedReturn_pair_bound {n j k l : ℕ} (hkl : k < l) :
    P.δ / P.A / P.A ^ k * diam (P.X n 0) ≤
      dist (P.reflectedReturn (n+j) (n+k)) (P.reflectedReturn (n+j) (n+l)) := by
  rw [reflectedReturn, reflectedReturn, dist_neg_neg]
  refine P.back_split_bound (dvd_add (P.inv_period_dvd (Nat.le_add_right _ _))
    (P.inv_period_dvd (Nat.le_add_right _ _))) ?_
  exact fun h => P.period_split (Nat.add_lt_add_left hkl n) (Nat.ModEq.add_left_cancel' _ h)

theorem reflectedReturn_limit_bound {n j k : ℕ} :
    P.δ / P.A / P.A ^ k * diam (P.X n 0) ≤
      dist (P.reflectedReturn (n+j) (n+k)) (-P.back (P.p (n+j))) := by
  rw [reflectedReturn, dist_neg_neg]
  refine P.back_split_bound (dvd_add (P.inv_period_dvd (Nat.le_add_right _ _))
    (P.inv_period_dvd (Nat.le_add_right _ _))) ?_
  intro h
  have hd : P.p (n+k) ≡ 0 [MOD P.p (n+k+1)] :=
    Nat.ModEq.add_left_cancel' (P.p (n+j)) (by rwa [add_zero])
  exact (P.lt _).not_ge (Nat.le_of_dvd (P.inv_period_pos _) (Nat.modEq_zero_iff_dvd.mp hd))

/-- A uniform modulus of accumulation, measured in units of the earlier
central phase. The required depth is independent of the starting level. -/
theorem reflectedReturn_close {n m k q : ℕ} (hm : n ≤ m) (hk : n + q * P.h ≤ k) :
    dist (P.reflectedReturn m k) (-P.back (P.p m)) ≤
      (1/2 : ℝ) ^ q * diam (P.X n 0) := by
  rw [reflectedReturn, dist_neg_neg]
  obtain ⟨i, hi⟩ := P.exists_back_index (n + q * P.h) (P.p m)
  have hi' : P.p (n + q * P.h) ∣ i + (P.p m + P.p k) := by
    rw [← add_assoc]
    exact dvd_add hi (P.inv_period_dvd hk)
  have he : P.p n ∣ i := (Nat.dvd_add_iff_left (P.inv_period_dvd hm)).mpr
    ((P.inv_period_dvd (Nat.le_add_right _ _)).trans hi)
  rw [← P.inv_phase_central he]
  exact (dist_le_diam_of_mem (P.compact _ _).isBounded
    (P.back_mem hi') (P.back_mem hi)).trans (P.phase_decay_pow n q i)

end MandelbrotArea.Kurik.Rate.Phases
