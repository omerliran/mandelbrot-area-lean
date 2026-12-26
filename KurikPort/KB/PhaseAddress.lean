module

public import KB.Phases

/-!
# Backward addresses in the phase partitions

The point at time minus s is pinned by the congruence i + s = 0 modulo
each period. Compactness gives existence and uniform shrinking makes
these choices compatible with the dynamics.
-/

@[expose] public section
noncomputable section

open Set Function Metric

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

private theorem address_lt_period (n : ℕ) : n < P.p n := by
  induction n with
  | zero => rw [P.start]; exact Nat.zero_lt_one
  | succ n ih => exact Nat.succ_lt_succ ih |>.trans_le (P.lt n)

/-- The fixed depth can be iterated with the same constants at every phase. -/
theorem phase_decay_pow (n k i : ℕ) :
    diam (P.X (n + k * P.h) i) ≤ (1 / 2 : ℝ) ^ k * diam (P.X n i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ', mul_assoc]
    exact (P.decay P.h le_rfl _ i).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- A single refinement depth works for all addresses. -/
theorem exists_small_phase {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ i, diam (P.X n i) < ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε (P.size 0 0))
    (show (1/2 : ℝ) < 1 by norm_num)
  refine ⟨0 + k * P.h, fun i => (P.phase_decay_pow 0 k i).trans_lt ?_⟩
  rw [P.congr 0 i 0 (by simp [P.start, Nat.mod_one])]
  exact (lt_div_iff₀ (P.size 0 0)).mp hk

theorem eq_of_shared_phases {z w : ℂ}
    (h : ∀ n, ∃ i, z ∈ P.X n i ∧ w ∈ P.X n i) : z = w := by
  by_contra hn
  obtain ⟨n, hs⟩ := P.exists_small_phase (dist_pos.mpr hn)
  obtain ⟨i, hz, hw⟩ := h n
  exact (hs i).not_ge (dist_le_diam_of_mem (P.compact n i).isBounded hz hw)

theorem same_residue_of_mem {n i j : ℕ} {z : ℂ} (hi : z ∈ P.X n i)
    (hj : z ∈ P.X n j) : i ≡ j [MOD P.p n] := by
  by_contra hn
  have he := P.sep n i j hn z hi z hj
  rw [sub_self, norm_zero] at he
  exact (mul_pos P.pos ((P.size n i).trans_le (le_max_left _ _))).not_ge he

/-- Every negative residue has a representative in the natural numbers. -/
theorem exists_back_index (n s : ℕ) : ∃ i : ℕ, P.p n ∣ i + s := by
  have hp : 0 < P.p n := lt_of_le_of_lt (Nat.zero_le _) (P.address_lt_period n)
  exact ⟨P.p n * s - s, s, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp)⟩

theorem exists_back_address (s : ℕ) :
    ∃ z : ℂ, ∀ n i, P.p n ∣ i + s → z ∈ P.X n i := by
  choose j hj using fun n => P.exists_back_index n s
  have he (n i : ℕ) (hi : P.p n ∣ i + s) : P.X n i = P.X n (j n) :=
    P.congr n i (j n) (Nat.ModEq.add_right_cancel' s
      (hi.modEq_zero_nat.trans (hj n).zero_modEq_nat))
  have hstep (n : ℕ) : P.X (n+1) (j (n+1)) ⊆ P.X n (j n) := by
    rw [← he n (j (n+1)) ((P.dvd n).trans (hj (n+1)))]
    exact P.sub n _
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => P.X n (j n)) hstep (fun n => (P.conn n _).nonempty)
    (P.compact 0 _) (fun n => (P.compact n _).isClosed)
  exact ⟨z, fun n i hi => (he n i hi).symm ▸ mem_iInter.mp hz n⟩

/-- The postcritical mark of residue minus s at every order. -/
def back (s : ℕ) : ℂ := (P.exists_back_address s).choose

theorem back_mem {n s i : ℕ} (h : P.p n ∣ i + s) : P.back s ∈ P.X n i :=
  (P.exists_back_address s).choose_spec n i h

theorem back_mem_iff (n s i : ℕ) : P.back s ∈ P.X n i ↔ P.p n ∣ i + s := by
  refine ⟨fun hi => ?_, P.back_mem⟩
  obtain ⟨j, hj⟩ := P.exists_back_index n s
  exact Nat.modEq_zero_iff_dvd.mp
    (((P.same_residue_of_mem hi (P.back_mem hj)).add_right s).trans hj.modEq_zero_nat)

theorem back_mem_closure (s : ℕ) : P.back s ∈ closure (range (x c)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := P.exists_small_phase hε
  obtain ⟨i, hi⟩ := P.exists_back_index n s
  exact ⟨x c i, mem_range_self i, (dist_le_diam_of_mem (P.compact n i).isBounded
    (P.back_mem hi) (P.mem n i)).trans_lt (hn i)⟩

@[simp] theorem back_zero : P.back 0 = 0 := by
  exact P.eq_of_shared_phases (fun n => ⟨0, P.back_mem (dvd_zero _), P.mem n 0⟩)

@[simp] theorem f_back_succ (s : ℕ) : MLC.f c (P.back (s+1)) = P.back s := by
  apply P.eq_of_shared_phases
  intro n
  obtain ⟨i, hi⟩ := P.exists_back_index n (s+1)
  refine ⟨i+1, ?_, P.back_mem (by rwa [show i+1+s = i+(s+1) by omega])⟩
  rw [← P.image]
  exact mem_image_of_mem _ (P.back_mem hi)

theorem iterate_back_add (s t : ℕ) :
    (MLC.f c)^[t] (P.back (s + t)) = P.back s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (MLC.f c)^[t + 1] (P.back (s+t+1)) = P.back s
    rw [iterate_succ_apply, P.f_back_succ, ih]

@[simp] theorem iterate_back (s : ℕ) : (MLC.f c)^[s] (P.back s) = 0 := by
  simpa using P.iterate_back_add 0 s

theorem back_injective : Injective P.back := by
  intro s t he
  let n := max s t
  obtain ⟨i, hi⟩ := P.exists_back_index n s
  have hj := (P.back_mem_iff n t i).mp (he ▸ P.back_mem hi)
  have h := Nat.ModEq.add_left_cancel' i (hi.modEq_zero_nat.trans hj.zero_modEq_nat)
  exact h.eq_of_lt_of_lt ((le_max_left s t).trans_lt (P.address_lt_period n))
    ((le_max_right s t).trans_lt (P.address_lt_period n))

theorem back_ne_zero {s : ℕ} (hs : 0 < s) : P.back s ≠ 0 :=
  fun h => hs.ne' (P.back_injective (h.trans P.back_zero.symm))

theorem back_ne_x {s : ℕ} (hs : 0 < s) (j : ℕ) : P.back s ≠ x c j := by
  intro h
  have hd := (P.back_mem_iff (j+s) s j).mp (h.symm ▸ P.mem (j+s) j)
  exact (P.address_lt_period _).not_ge (Nat.le_of_dvd (by omega) hd)

end MandelbrotArea.Kurik.Rate.Phases
