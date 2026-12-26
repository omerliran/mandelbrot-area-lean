module

public import MandelbrotArea.StationaryContact
import MandelbrotArea.StationaryTail
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting labels with a bounded return

The images of zero at distinct depths before the return are distinct
rescaled cycle marks. Multiplying by sixteen gives unit separation.
The contact estimate puts every relevant center inside a common disk.
-/

open Filter Metric
open scoped Topology Classical

namespace MandelbrotArea.Periods.Stationary.Focus

/-- Distinct depths before the first return give separated images of zero. -/
public lemma G_separated (S : Focus) {j k : ℕ} (hj : j < S.p) (hk : k < S.p) (ne : j ≠ k) :
    1/16 ≤ dist (S.G j 0) (S.G k 0) := by
  rw [S.G_zero,S.G_zero]
  apply S.separated (Nat.mod_lt _ S.pos) (Nat.mod_lt _ S.pos)
  intro h
  have t : j % S.p = k % S.p := Nat.ModEq.add_left_cancel' S.h h
  rw [Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk] at t
  exact ne t

/-- A fixed bound on the images of zero suffices for counting the labels. -/
public theorem label_count_of_bound {R : ℝ} (rp : 0 < R) :
    ∃ N : ℕ, ∀ (S : Focus) (J : Finset ℕ),
      (∀ k ∈ J, k < S.p ∧ ‖S.G k 0‖ ≤ R) → J.card ≤ N := by
  obtain ⟨N,h⟩ := disk_count (16*R) (by positivity)
  refine ⟨N,fun S J u ↦ h J (fun k ↦ 16*S.G k 0) ?_ ?_⟩
  · intro j hj k hk ne
    have l := S.G_separated (u _ hj).1 (u _ hk).1 ne
    rw [dist_eq_norm,← mul_sub,norm_mul,Complex.norm_ofNat,← dist_eq_norm]
    linarith only [l]
  intro k hk
  rw [norm_mul,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (u _ hk).2 (by positivity)

/-- Uniform bound on the number of iterates returning any point of a given
disk to that same disk, for multipliers approaching the unit circle. -/
public theorem bounded_labels {ι : Type} {A : ι → Focus} {l : Filter ι}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) l (𝓝 1)) (R : ℝ) :
    ∃ N : ℕ, ∀ᶠ i in l, ((Finset.range (A i).p).filter
      (fun k ↦ ∃ x : ℂ, ‖x‖ ≤ R ∧ ‖(A i).G k x‖ ≤ R)).card ≤ N := by
  obtain ⟨N,b⟩ := label_count_of_bound (R:=|R| + 16*(|R|+1)) (by positivity)
  refine ⟨N,?_⟩
  filter_upwards [contact mu |R|] with i h
  apply b (A i)
  intro k hk
  obtain ⟨v,x,hx,gx⟩ := Finset.mem_filter.mp hk
  have kp := Finset.mem_range.mp v
  exact ⟨kp,(h k kp.le x (hx.trans (le_abs_self _)) (gx.trans (le_abs_self _))).2⟩

end MandelbrotArea.Periods.Stationary.Focus
