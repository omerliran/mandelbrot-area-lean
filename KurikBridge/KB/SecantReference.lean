module

public import KB.MovingShadow

/-!
# A reference pair at the last common residue

For any two indices through the tested level choose the last common
phase, truncated at the earlier horizon m. We use the same phase for
the forward marks and the backwards orbit at the base parameter.
-/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c) {m n a t i j k l : ℕ}

theorem last_common (m i j : ℕ) :
    ∃ a ≤ m, i ≡ j [MOD P.p a] ∧ (a = m ∨ ¬ i ≡ j [MOD P.p (a+1)]) := by
  induction m with
  | zero => exact ⟨0, le_rfl, by simp [P.start, Nat.ModEq, Nat.mod_one], Or.inl rfl⟩
  | succ m ih =>
    by_cases h : i ≡ j [MOD P.p (m+1)]
    · exact ⟨m+1, le_rfl, h, Or.inl rfl⟩
    obtain ⟨a, ha, hi, he⟩ := ih
    exact ⟨a, ha.trans (Nat.le_succ _), hi, Or.inr (by rcases he with rfl | he <;> assumption)⟩

def separation (t : ℕ) := P.δ / P.A^(t+2)

theorem separation_pos (t : ℕ) : 0 < P.separation t :=
  div_pos P.pos (pow_pos (zero_lt_one.trans_le P.one) _)

theorem separation_le (t : ℕ) : P.separation t ≤ P.δ/P.A := by
  have ha := zero_lt_one.trans_le P.one
  exact div_le_div_of_nonneg_left P.pos.le ha
    (by simpa only [pow_one] using pow_le_pow_right₀ P.one (by omega : 1 ≤ t+2))

theorem split_lower {z w : ℂ} (hz : z ∈ P.X (n+1) i) (hw : w ∈ P.X (n+1) j)
    (ham : a ≤ m) (hn : m+1+t = n) (hij : i < j) (hj : j ≤ P.p n)
    (hs : a = m ∨ ¬ i ≡ j [MOD P.p (a+1)]) :
    P.separation t * diam (P.X a i) ≤ dist z w := by
  rw [dist_eq_norm]
  rcases hs with rfl | hs
  · have hlt := hj.trans_lt (P.lt n)
    have hne : i % P.p (n+1) ≠ j % P.p (n+1) := by
      rw [Nat.mod_eq_of_lt (hij.trans hlt), Nat.mod_eq_of_lt hlt]
      exact hij.ne
    have hstep := P.inv_phase_step a (t+2) i
    rw [show a+(t+2) = n+1 by omega] at hstep
    have ha := zero_lt_one.trans_le P.one
    refine (mul_le_mul_of_nonneg_left hstep (P.separation_pos t).le).trans ?_
    rw [separation, ← mul_assoc, div_mul_cancel₀ _ (pow_pos ha _).ne']
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) P.pos.le).trans
      (P.sep _ _ _ hne _ hz _ hw)
  · have hle : a+1 ≤ n+1 := by omega
    exact (mul_le_mul_of_nonneg_right (P.separation_le t) diam_nonneg).trans
      (P.child_sep (P.inv_phase_sub hle _ hz) (P.inv_phase_sub hle _ hw) hs)

def InPhase (n : ℕ) (F : ℕ → ℂ) : Prop :=
  ∀ v ≤ P.p n, F v ∈ P.X (n+1) v

theorem forward_in_phase (n : ℕ) : P.InPhase n (x c) := fun v _ => P.mem _ v

theorem reverse_in_phase {N : ℕ} (hn : P.p n ≤ N) (hd : P.p (n+1) ∣ N) :
    P.InPhase n (fun v => P.back (N-v)) := by
  intro v hv
  exact P.back_mem (by rwa [Nat.add_sub_of_le (hv.trans hn)])

theorem reference (hn : m+1+t = n) (hij : i < j) (hj : j ≤ P.p n) :
    ∃ (k l : ℕ) (D : ℝ), k < l ∧ l ≤ P.p (m+1) ∧ 0 < D ∧
      diam (P.X m i) ≤ D ∧ diam (P.X m j) ≤ D ∧
      diam (P.X m k) ≤ D ∧ diam (P.X m l) ≤ D ∧
      ∀ F, P.InPhase n F →
        P.separation t * D ≤ dist (F i) (F j) ∧
        (P.δ/P.A) * D ≤ dist (F k) (F l) ∧ dist (F k) (F l) ≤ D ∧
        dist (F i) (F k) ≤ D ∧ dist (F j) (F k) ≤ D := by
  obtain ⟨a, ha, he, hs⟩ := P.last_common m i j
  let k := i % P.p a
  let l := k + P.p a
  let D := diam (P.X a i)
  have hp := P.positive_period a
  have hkl : k < l := Nat.lt_add_of_pos_right hp
  have hl : l ≤ P.p (m+1) := (Nat.add_le_add_right (Nat.mod_lt i hp).le
    (P.p a) |>.trans (P.period_add_le a) |>.trans
    ((strictMono_nat_of_lt_succ P.lt).monotone (Nat.succ_le_succ ha)))
  have hik : k ≡ i [MOD P.p a] := Nat.mod_modEq i _
  have hil : l ≡ i [MOD P.p a] :=
    (show l ≡ k [MOD P.p a] by simp [l]).trans hik
  have hD {v : ℕ} (h : v ≡ i [MOD P.p a]) : diam (P.X m v) ≤ D := by
    have hu := P.inv_phase_sub ha v
    rw [P.congr a v i h] at hu
    exact diam_mono hu (P.compact _ _).isBounded
  refine ⟨k, l, D, hkl, hl, P.size a i, hD (Nat.ModEq.refl _),
    hD he.symm, hD hik, hD hil, fun F hF => ?_⟩
  have hle := hl.trans ((strictMono_nat_of_lt_succ P.lt).monotone (by omega : m+1 ≤ n))
  have hi := hF i (hij.le.trans hj)
  have hj' := hF j hj
  have hk := hF k (hkl.le.trans hle)
  have hl' := hF l hle
  have hsub {v : ℕ} (h : v ≡ i [MOD P.p a]) (hv : F v ∈ P.X (n+1) v) : F v ∈ P.X a i := by
    rw [← P.congr a v i h]
    exact P.inv_phase_sub (by omega) _ hv
  have hb {z w : ℂ} (hz : z ∈ P.X a i) (hw : w ∈ P.X a i) : dist z w ≤ D :=
    dist_le_diam_of_mem (P.compact a i).isBounded hz hw
  refine ⟨P.split_lower hi hj' ha hn hij hj hs, ?_, hb (hsub hik hk) (hsub hil hl'),
    hb (hsub (Nat.ModEq.refl _) hi) (hsub hik hk), hb (hsub he.symm hj') (hsub hik hk)⟩
  have hsp : ¬ k ≡ l [MOD P.p (a+1)] :=
    P.neighbor_split (k := l) (m := a) (j := k) (Or.inl rfl) 0
  have hle' : a+1 ≤ n+1 := by omega
  rw [dist_eq_norm, show D = diam (P.X a k) from congrArg diam (P.congr _ _ _ hik.symm)]
  exact P.child_sep (P.inv_phase_sub hle' _ hk) (P.inv_phase_sub hle' _ hl') hsp

end MandelbrotArea.Kurik.Rate.Phases
