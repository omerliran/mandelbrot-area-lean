module

public import KB.BackOrbit
public import KB.RateRadius

/-!
# Backward collisions are exact critical periods

Positive-index branches cannot meet one another on their common disk.
At a strict radius drop the new radicand vanishes on the circle. The
earlier branches describe the complete forward orbit of that center.
-/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases.BackOrbit

variable {c : ℂ} {P : Phases c} {R : ℝ} (T : P.BackOrbit R)

def τ (j : ℕ) := (T.B j).r
def y (j : ℕ) := (T.B j).y

@[simp] theorem τ_zero : T.τ 0 = R := T.start
@[simp] theorem y_zero (u : ℂ) : T.y 0 u = 0 := congrFun T.zero u
@[simp] theorem y_base (j : ℕ) : T.y j c = P.back j := (T.B j).base

theorem positive (j : ℕ) : 0 < T.τ j := (T.B j).pos

theorem decreasing : Antitone T.τ := antitone_nat_of_succ_le fun j => (T.next j).1

theorem hol (j : ℕ) : DifferentiableOn ℂ (T.y j) (ball c (T.τ j)) := (T.B j).hol

variable {i j k N : ℕ} {u : ℂ}

theorem nz (hj : 0 < j) (hu : u ∈ ball c (T.τ j)) : T.y j u ≠ 0 :=
  (T.B j).nz hj _ hu

theorem down (hij : i ≤ j) (hu : u ∈ ball c (T.τ j)) : u ∈ ball c (T.τ i) :=
  ball_subset_ball (T.decreasing hij) hu

theorem step (hu : u ∈ ball c (T.τ (j+1))) : MLC.f u (T.y (j+1) u) = T.y j u :=
  (T.next j).2.1 u hu

theorem iterate_add (hu : u ∈ ball c (T.τ (j+k))) :
    (MLC.f u)^[k] (T.y (j+k) u) = T.y j u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc] at hu ⊢
    rw [iterate_succ_apply, T.step hu]
    exact ih (T.down (Nat.le_succ _) hu)

theorem iterate (hu : u ∈ ball c (T.τ j)) : (MLC.f u)^[j] (T.y j u) = 0 := by
  simpa only [Nat.zero_add, y_zero] using T.iterate_add (j := 0) (k := j) (by simpa using hu)

theorem separate (hij : i < j) (hu : u ∈ ball c (T.τ j)) : T.y i u ≠ T.y j u := by
  intro h
  have hh := T.iterate (T.down hij.le hu)
  rw [h] at hh
  have ht := T.iterate_add (j := j-i) (k := i) (u := u) (by rwa [Nat.sub_add_cancel hij.le])
  rw [Nat.sub_add_cancel hij.le, hh] at ht
  exact T.nz (Nat.sub_pos_of_lt hij) (T.down (Nat.sub_le _ _) hu) ht.symm

theorem distinct (hi : i ≤ N) (hj : j ≤ N) (hne : i ≠ j)
    (hu : u ∈ ball c (T.τ N)) : T.y i u ≠ T.y j u := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact T.separate h (T.down hj hu)
  · exact (T.separate h (T.down hi hu)).symm

theorem orbit_at_drop (h : T.τ (j+1) < T.τ j) :
    ∃ u ∈ sphere c (T.τ (j+1)), u ∈ ball c (T.τ j) ∧
      (∀ s, 1 ≤ s → s ≤ j+1 → x u s = T.y (j+1-s) u) ∧
      x u (j+1) = 0 ∧ ∀ s, 1 ≤ s → s < j+1 → x u s ≠ 0 := by
  obtain ⟨v, hv, he⟩ := (T.next j).2.2 h
  have hv' : v ∈ sphere c (T.τ (j+1)) := hv
  have hb : v ∈ ball c (T.τ j) := mem_ball.mpr ((mem_sphere.mp hv').trans_lt h)
  have hf (s : ℕ) (hs : 1 ≤ s) (hl : s ≤ j+1) : x v s = T.y (j+1-s) v := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have eq : j+1-(k+1)+k = j := by omega
    have ht := T.iterate_add (j := j+1-(k+1)) (k := k) (u := v) (by rwa [eq])
    rw [eq, show T.y j v = v from he] at ht
    rw [x, iterate_succ_apply]
    simpa only [MLC.f, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add] using ht
  refine ⟨v, hv', hb, hf, ?_, fun s hs hl => ?_⟩
  · simpa only [Nat.sub_self, y_zero] using hf (j+1) (by omega) le_rfl
  · rw [hf s hs hl.le]
    exact T.nz (by omega) (T.down (by omega) hb)

end MandelbrotArea.Kurik.Rate.Phases.BackOrbit
