module

public import KB.RateSample

/-!
# Match the distance to the nearest pole with a phase diameter

A first crossing of a prescribed size suffices. The two endpoint
estimates at level zero and at the final level come from the same
observer as the vanishing defect.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

def viewFactor := 1 + 64 / P.δ

theorem viewFactor_one : 1 ≤ P.viewFactor :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) P.pos.le)

theorem exists_comparable_phase {n a : ℕ} {d : ℝ} (hd : 0 < d)
    (h0 : d ≤ 32 * diam (P.X 0 0))
    (hn : diam (P.X n a) ≤ P.viewFactor * d) :
    ∃ l ≤ n, d ≤ (32 + P.A) * diam (P.X l a) ∧
      diam (P.X l a) ≤ P.viewFactor * d := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_, hn⟩
    rw [P.congr 0 a 0 (by simp [P.start, Nat.mod_one])]
    exact h0.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (zero_le_one.trans P.one)) (P.size _ _).le)
  | succ n ih =>
    by_cases h : diam (P.X n a) ≤ P.viewFactor * d
    · obtain ⟨l, hl, h1, h2⟩ := ih h
      exact ⟨l, hl.trans (Nat.le_succ n), h1, h2⟩
    refine ⟨n+1, le_rfl, ?_, hn⟩
    calc
      d ≤ P.viewFactor * d := le_mul_of_one_le_left hd.le P.viewFactor_one
      _ ≤ diam (P.X n a) := le_of_not_ge h
      _ ≤ P.A * diam (P.X (n+1) a) := P.step n a
      _ ≤ (32 + P.A) * diam (P.X (n+1) a) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (P.size _ _).le

theorem landing_time (l a : ℕ) : ∃ t < P.p l, P.p l ∣ a + t := by
  obtain ⟨s, hs⟩ := P.exists_back_index l a
  refine ⟨s % P.p l, Nat.mod_lt _ (P.positive_period _), ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_comm]
  exact Nat.dvd_iff_mod_eq_zero.mp hs

variable {P}

namespace Test

variable {i : ℕ} (T : P.Test i)

def E := marks c (P.p T.n)

def d := infDist T.z T.E

theorem positive : 0 < T.d := T.obs.away

theorem exists_scale :
    ∃ (a l : ℕ), l ≤ T.n ∧ ‖x c a - T.z‖ = T.d ∧
      T.d ≤ (32 + P.A) * diam (P.X l a) ∧ diam (P.X l a) ≤ P.viewFactor * T.d := by
  have hz : 0 ∈ T.E := ⟨⟨0, P.positive_period _⟩, x_zero c⟩
  have hc : IsClosed T.E := (finite_range _).isClosed
  obtain ⟨_, ⟨a, rfl⟩, hd⟩ := hc.exists_infDist_eq_dist ⟨0,hz⟩ T.z
  have h0 : T.d ≤ 32 * diam (P.X 0 0) :=
    (infDist_le_dist_of_mem hz).trans (by simpa using T.bounded)
  have he : T.d = ‖T.z - x c a.val‖ := by
    rw [d, hd, dist_eq_norm]
  have hn : diam (P.X T.n a.val) ≤ P.viewFactor * T.d := by
    have h := T.far a.val a.isLt
    rw [← he] at h
    have hp := P.pos
    have hh := (le_div_iff₀ (by positivity : 0 < P.δ / 64)).mpr
      ((mul_comm _ _).trans_le h)
    refine hh.trans ?_
    unfold viewFactor
    rw [add_mul, one_mul, show T.d / (P.δ / 64) = 64 / P.δ * T.d by ring]
    exact le_add_of_nonneg_left T.positive.le
  obtain ⟨l, hl, h1, h2⟩ := P.exists_comparable_phase T.positive h0 hn
  exact ⟨a.val, l, hl, (norm_sub_rev _ _).trans he.symm, h1, h2⟩


/-- A regular branch from the central phase into observer coordinates
with uniform two-sided derivative control at zero. -/
theorem inverse_chart :
    ∃ (l t : ℕ) (U : ℂ → ℂ), l ≤ T.n ∧ t < P.p l ∧
      DifferentiableOn ℂ U (ball 0 P.inverseRadius) ∧
      InjOn U (ball 0 P.inverseRadius) ∧
      (∀ w ∈ ball (0 : ℂ) P.inverseRadius,
        (MLC.f c)^[t] (observerMap T.E T.z (U w)) = (diam (P.X l 0) : ℂ) * w) ∧
      ‖U 0‖ ≤ P.viewFactor + 1 ∧
      1 / ((32 + P.A) * P.inverseCost) ≤ ‖deriv U 0‖ ∧
      ‖deriv U 0‖ ≤ P.inverseCost * P.viewFactor := by
  obtain ⟨a, l, hl, he, h1, h2⟩ := T.exists_scale
  obtain ⟨t, ht, hd⟩ := P.landing_time l a
  obtain ⟨U, hu, hi, hf, _, hb, hlo, hhi⟩ := P.phase_observer_inverse ht hd T.z T.positive
  refine ⟨l, t, U, hl, ht, hu, hi, ?_, hb.trans ?_, le_trans ?_ hlo, hhi.trans ?_⟩
  · intro w hw
    simpa only [observerMap, d, Complex.real_smul] using hf w hw
  · rw [he, div_le_iff₀ T.positive, add_mul, one_mul]
    exact add_le_add_left h2 _
  · have A : 0 < 32 + P.A := by linarith [P.one]
    have H := P.inverseCost_pos
    rw [le_div_iff₀ T.positive, le_div_iff₀ H]
    calc
      _ = T.d / (32 + P.A) := by field_simp
      _ ≤ _ := (div_le_iff₀ A).mpr (by rw [mul_comm]; exact h1)
  · rw [div_le_iff₀ T.positive, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 P.inverseCost_pos.le

end Test
end MandelbrotArea.Kurik.Rate.Phases
