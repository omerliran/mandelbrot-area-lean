module

public import KB.BackGrid

/-!
# A second mark on every complete grid block

The two marks belong to the same descendant and separate at its next
split. At both ends of the regular part of the block this controls
their separation in units of the original phase diameter.
-/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c) {a m d j k l : ℕ}

theorem grid_congr (hj : P.p a ∣ j) (i : ℕ) : P.X a (j+i) = P.X a i := by
  apply P.congr
  change j+i ≡ i [MOD P.p a]
  simpa only [zero_add] using hj.modEq_zero_nat.add_right i

theorem grid_neighbor (ham : a ≤ m) (hmd : m+1 ≤ d) (hj' : P.p a ∣ j) (hj : j + P.p a ≤ P.p d) :
    ∃ k, k + P.p a ≤ P.p d ∧ (k = j + P.p m ∨ j = k + P.p m) := by
  have hp := (strictMono_nat_of_lt_succ P.lt).monotone ham
  have hq := (P.period_add_le m).trans ((strictMono_nat_of_lt_succ P.lt).monotone hmd)
  by_cases h : j + P.p m + P.p a ≤ P.p d
  · exact ⟨j + P.p m, h, Or.inl rfl⟩
  have hdiv := P.inv_period_dvd ham
  have ht : P.p m ≤ j := by
    by_contra! hn
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hn) (Nat.dvd_sub hdiv hj')
    omega
  exact ⟨j - P.p m, by omega, Or.inr (by omega)⟩

theorem neighbor_mem (hn : k = j + P.p m ∨ j = k + P.p m) (i : ℕ) :
    x c (k+i) ∈ P.X m (j+i) := by
  have hh : k ≡ j [MOD P.p m] := by
    rcases hn with rfl | rfl <;> simp
  rw [← P.congr m (k+i) (j+i) (hh.add_right i)]
  exact P.mem _ _

theorem neighbor_split (hn : k = j + P.p m ∨ j = k + P.p m) (i : ℕ) :
    (j+i) % P.p (m+1) ≠ (k+i) % P.p (m+1) := by
  intro h
  have hh : j ≡ k [MOD P.p (m+1)] := Nat.ModEq.add_right_cancel' i h
  have hp : 0 ≡ P.p m [MOD P.p (m+1)] := by
    rcases hn with rfl | rfl
    · exact Nat.ModEq.add_left_cancel' j (by simpa using hh)
    · exact Nat.ModEq.add_left_cancel' k (by simpa using hh.symm)
  exact (P.lt m).not_ge (Nat.le_of_dvd (P.positive_period m) (Nat.modEq_zero_iff_dvd.mp hp.symm))

theorem neighbor_base (hdiv : P.p a ∣ j) (hn : k = j + P.p (a+l) ∨ j = k + P.p (a+l))
    (i : ℕ) : P.δ / P.A^(l+1) * diam (P.X a i) ≤ ‖x c (j+i) - x c (k+i)‖ := by
  have ha := zero_lt_one.trans_le P.one
  have hd := P.pos
  have hs := P.sep (a+l+1) _ _ (P.neighbor_split hn i) _ (P.mem _ _) _ (P.mem _ _)
  have hstep := P.inv_phase_step a (l+1) (j+i)
  rw [P.grid_congr hdiv, ← Nat.add_assoc] at hstep
  refine (mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ P.δ / P.A^(l+1))).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (pow_pos ha _).ne']
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le).trans hs

end MandelbrotArea.Kurik.Rate.Phases
