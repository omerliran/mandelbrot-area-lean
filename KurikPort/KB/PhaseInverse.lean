module

public import KB.PhaseInverseBlocks

/-!
# Uniform regular inverse branches in the phase partitions

At every noncentral phase take the remaining iterate to phase zero.
At the image of any point there is a univalent inverse on a disk of
fixed relative radius. Its derivative is comparable to the ratio of
the input and output phase diameters.
-/

@[expose] public section
noncomputable section

open Set Metric Function MLC

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c) {n i j t : ℕ} {z : ℂ} {G : ℂ → ℂ}

/-- The constant applies to all levels and all phases. -/
def inverseCost : ℝ := max P.forwardPhaseCost (4 / P.inverseRadius)

theorem inverseCost_one : 1 ≤ P.inverseCost :=
  P.forwardPhaseCost_one.trans (le_max_left _ _)

theorem inverseCost_pos : 0 < P.inverseCost := one_pos.trans_le P.inverseCost_one

/-- Any branch on the prescribed disk through a specified point has
the two-sided derivative bound. The input can be any point of its phase. -/
theorem phase_inverse_estimate (ht : t ≤ P.p n) (hi : P.p n ∣ i + t)
    (hz : z ∈ P.X n i) (H : IsPhaseInverse c t z (P.inverseDisk n) G) :
    diam (P.X n i) / P.inverseCost ≤ ‖deriv G ((f c)^[t] z)‖ * diam (P.X n 0) ∧
    ‖deriv G ((f c)^[t] z)‖ * diam (P.X n 0) ≤ P.inverseCost * diam (P.X n i) := by
  constructor
  · rw [div_le_iff₀ P.inverseCost_pos]
    calc
      _ = (‖deriv (f c)^[t] z‖ * diam (P.X n i)) * ‖deriv G ((f c)^[t] z)‖ := by
        rw [mul_right_comm, H.deriv_mul, one_mul]
      _ ≤ (P.inverseCost * diam (P.X n 0)) * ‖deriv G ((f c)^[t] z)‖ :=
        mul_le_mul_of_nonneg_right ((P.forward_phase_derivative ht hi hz).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) diam_nonneg)) (norm_nonneg _)
      _ = _ := by ring
  · have h : 4 ≤ P.inverseCost * P.inverseRadius :=
      (div_le_iff₀ P.inverseRadius_pos).mp (le_max_right _ _)
    apply le_of_mul_le_mul_right _ P.inverseRadius_pos
    calc
      _ = P.inverseDisk n * ‖deriv G ((f c)^[t] z)‖ := by unfold inverseDisk; ring
      _ ≤ 4 * diam (P.X n i) := P.phase_inverse_upper hi hz H
      _ ≤ P.inverseCost * P.inverseRadius * diam (P.X n i) :=
        mul_le_mul_of_nonneg_right h diam_nonneg
      _ = _ := by ring

/-- The modulus of the derivative is between the diameter ratio divided
and multiplied by the same constant. Residues need not be reduced. -/
theorem phase_inverse_tail (ht : t < P.p n) (hi : P.p n ∣ i + t)
    (hz : z ∈ P.X n i) :
    ∃ G, IsPhaseInverse c t z (P.inverseDisk n) G ∧
      diam (P.X n i) / P.inverseCost / diam (P.X n 0) ≤ ‖deriv G ((f c)^[t] z)‖ ∧
      ‖deriv G ((f c)^[t] z)‖ ≤ P.inverseCost * diam (P.X n i) / diam (P.X n 0) := by
  obtain ⟨G, H⟩ := P.exists_phase_branch ht hi hz
  refine ⟨G, H, ?_⟩
  rw [div_le_iff₀ (P.size n 0), le_div_iff₀ (P.size n 0)]
  exact P.phase_inverse_estimate ht.le hi hz H

/-- The regular return from phase j. The position z is arbitrary in its
continuum. No assumption that z is an orbit mark is necessary. -/
theorem phase_inverse (hj : 1 ≤ j) (hjp : j < P.p n) (hz : z ∈ P.X n j) :
    ∃ G, IsPhaseInverse c (P.p n - j) z
        (P.inverseRadius * diam (P.X n 0)) G ∧
      diam (P.X n j) / P.inverseCost / diam (P.X n 0) ≤
        ‖deriv G ((f c)^[P.p n - j] z)‖ ∧
      ‖deriv G ((f c)^[P.p n - j] z)‖ ≤ P.inverseCost * diam (P.X n j) / diam (P.X n 0) :=
  P.phase_inverse_tail (Nat.sub_lt (P.inv_period_pos n) hj)
    (by rw [Nat.add_sub_of_le hjp.le]) hz

/-- For the address of time minus t the center of the inverse disk is
zero. This includes the empty tail at phase zero. -/
theorem phase_inverse_zero (ht : t < P.p n) (hi : P.p n ∣ i + t) :
    ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball 0 (P.inverseDisk n)) ∧
      InjOn G (ball 0 (P.inverseDisk n)) ∧
      LeftInvOn (f c)^[t] G (ball 0 (P.inverseDisk n)) ∧ G 0 = P.back t ∧
      diam (P.X n i) / P.inverseCost ≤ ‖deriv G 0‖ * diam (P.X n 0) ∧
      ‖deriv G 0‖ * diam (P.X n 0) ≤ P.inverseCost * diam (P.X n i) := by
  have hz := P.back_mem hi
  obtain ⟨G, H⟩ := P.exists_phase_branch ht hi hz
  have hd := H.diff
  have hinj := H.inj
  have hinv := H.inv
  have h0 := H.through
  have he := P.phase_inverse_estimate ht.le hi hz H
  rw [P.iterate_back] at hd hinj hinv h0 he
  exact ⟨G, hd, hinj, hinv, h0, he⟩

/-- The branch through a critical orbit mark also pins every other
prescribed mark with the same refined residue. -/
theorem phase_inverse_marks (ht : t < P.p n) (hi : P.p n ∣ i + t) :
    ∃ G, IsPhaseInverse c t (x c i) (P.inverseDisk n) G ∧
      (∀ k : ℕ, k ≡ i [MOD P.p (n + P.inverseDepth)] → G (x c (k+t)) = x c k) ∧
      diam (P.X n i) / P.inverseCost ≤ ‖deriv G (x c (i+t))‖ * diam (P.X n 0) ∧
      ‖deriv G (x c (i+t))‖ * diam (P.X n 0) ≤ P.inverseCost * diam (P.X n i) := by
  obtain ⟨G, H⟩ := P.exists_phase_branch ht hi (P.mem n i)
  have hpin := (P.phase_inverse_pins hi (P.mem _ i) H).1
  have hx (k : ℕ) : x c (k+t) = (f c)^[t] (x c k) := by
    rw [x, Nat.add_comm, iterate_add_apply]; rfl
  refine ⟨G, H, fun k hk => ?_, ?_⟩
  · rw [hx k]
    exact hpin (P.congr _ k i hk ▸ P.mem _ k)
  · rw [hx i]
    exact P.phase_inverse_estimate ht.le hi (P.mem n i) H

end MandelbrotArea.Kurik.Rate.Phases
