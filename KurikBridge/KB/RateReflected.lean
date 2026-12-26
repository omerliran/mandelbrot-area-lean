module

public import KB.RateLocated

/-!
# A regular inverse through the reflected preimage

A fixed deeper level makes the entire landing time shorter than one
period. The initial phase belongs to the central piece at the old
level. This gives derivative control for a single inverse branch,
without composing inverses over the two return periods.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

theorem double_period (n : ℕ) : 2 * P.p n ≤ P.p (n+1) := by
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt (P.lt n))
    (Nat.dvd_sub (P.dvd n) (dvd_refl (P.p n)))
  omega

def offset (j k : ℕ) := j+k+2

theorem returnTime_dvd (n j k : ℕ) : P.p n ∣ P.returnTime n j k := by
  cases k with
  | zero => exact P.inv_period_dvd (Nat.le_add_right _ _)
  | succ k =>
    rw [returnTime]
    exact dvd_add (P.inv_period_dvd (Nat.le_add_right n j))
      (P.inv_period_dvd (Nat.le_add_right n _))

theorem returnTime_short (n j k : ℕ) :
    P.returnTime n j k < P.p (n + offset j k) := by
  have h := (strictMono_nat_of_lt_succ P.lt).monotone
  have h1 : P.p (n+j) ≤ P.p (n+(j+k)) := h (by omega)
  have h2 : P.returnTime n j k ≤ 2 * P.p (n+(j+k)) := by
    cases k <;> rw [returnTime] <;> omega
  unfold offset
  exact (h2.trans (P.double_period _)).trans_lt (P.lt _)

theorem even_iterate {t : ℕ} (ht : 0 < t) (z : ℂ) :
    (MLC.f c)^[t] (-z) = (MLC.f c)^[t] z := by
  cases t with
  | zero => omega
  | succ t =>
    rw [iterate_succ_apply, iterate_succ_apply]
    simp only [MLC.f, neg_sq]

theorem reflected_chart (n j k : ℕ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 P.inverseRadius) ∧
      InjOn G (ball 0 P.inverseRadius) ∧ G 0 = P.scaledReturn n j k ∧
      (∀ z ∈ ball (0 : ℂ) P.inverseRadius,
        (MLC.f c)^[P.returnTime n j k] ((diam (P.X n 0) : ℂ) * G z) =
          (diam (P.X (n + offset j k) 0) : ℂ) * z) ∧
      1 / (P.A ^ offset j k * P.inverseCost) ≤ ‖deriv G 0‖ ∧
      ‖deriv G 0‖ ≤ P.inverseCost := by
  let m := n + offset j k
  let t := P.returnTime n j k
  let a := P.p m - t
  have ht : t < P.p m := P.returnTime_short n j k
  have ha : a + t = P.p m := Nat.sub_add_cancel ht.le
  have hdiv : P.p n ∣ a := by
    refine (Nat.dvd_add_left (P.returnTime_dvd n j k)).mp ?_
    rw [show a + P.returnTime n j k = P.p m from ha]
    exact P.inv_period_dvd (Nat.le_add_right _ _)
  have hma : P.p m ∣ a + t := by rw [ha]
  have he := P.inv_phase_central hdiv
  have hs := P.inv_phase_step n (offset j k) a
  rw [he] at hs
  have hs' := diam_mono (P.inv_phase_sub (show n ≤ m from Nat.le_add_right _ _) a)
    (P.compact n a).isBounded
  rw [he] at hs'
  obtain ⟨G, hd, hi, hf, h0, _, hlo, hhi⟩ :=
    P.phase_observer_inverse ht hma 0 (P.size n 0)
  have hp := P.size n 0
  have hA : 0 < P.A := zero_lt_one.trans_le P.one
  have hC := P.inverseCost_pos
  rw [zero_add] at h0
  refine ⟨-G, hd.neg, fun _ hx _ hy e => hi hx hy (neg_injective e),
    ?_, ?_, ?_, ?_⟩
  · change -G 0 = _
    rw [scaledReturn, returnMark, eq_div_iff (by exact_mod_cast hp.ne' :
      (diam (P.X n 0) : ℂ) ≠ 0), neg_mul, mul_comm, h0]
  · intro z hz
    simp only [Pi.neg_apply, mul_neg, even_iterate (P.returnTime_pos n j k)]
    simpa only [zero_add] using hf z hz
  · rw [((hd.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_self P.inverseRadius_pos))).hasDerivAt.neg).deriv, norm_neg]
    refine le_trans ?_ hlo
    rw [le_div_iff₀ hp, le_div_iff₀ hC]
    calc
      _ = diam (P.X n 0) / P.A ^ offset j k := by field_simp
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hs)
  · rw [((hd.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_self P.inverseRadius_pos))).hasDerivAt.neg).deriv, norm_neg]
    exact hhi.trans ((div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hs' hC.le))

end MandelbrotArea.Kurik.Rate.Phases
