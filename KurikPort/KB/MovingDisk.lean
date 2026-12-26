module

public import KB.MovingNeighbor

/-! # Regular moving output disks and the two marked distances -/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c u : ℂ} (P : Phases c) {a d i j k l : ℕ}

def outputDisk (a i : ℕ) := P.δ / 2 * diam (P.X a i)

theorem outputDisk_pos (a i : ℕ) : 0 < P.outputDisk a i :=
  mul_pos (half_pos P.pos) (P.size _ _)

def GapDepth (l : ℕ) : Prop :=
  ∀ a i, diam (P.X (a+l) i) ≤ P.δ / 8 * diam (P.X a i)

theorem gap_depth : ∃ l, P.GapDepth l := by
  obtain ⟨l, _, h⟩ := P.refinement (div_pos P.pos (by norm_num : (0:ℝ)<8))
  exact ⟨l, fun a i => h a _ i le_rfl⟩

theorem output_avoids (hj : P.p a ∣ j) (hi : i ≤ P.p a)
    (hjd : j + P.p a ≤ P.p d) (hu : u ∈ closedBall c (P.ρ d))
    (v : ℕ) (hv : 1 ≤ v) (hvi : v < i) :
    x u v ∉ ball (x u (j+i)) (P.outputDisk a i) := by
  have hne : (j+i) % P.p a ≠ v % P.p a := by
    intro h
    have hmod : i ≡ v [MOD P.p a] :=
      (show j+i ≡ i [MOD P.p a] by simpa only [zero_add] using hj.modEq_zero_nat.add_right i).symm.trans h
    rcases hi.eq_or_lt with rfl | hlt
    · have hdiv := Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (dvd_refl _).modEq_zero_nat)
      exact hvi.not_ge (Nat.le_of_dvd hv hdiv)
    · exact hvi.ne' (hmod.eq_of_lt_of_lt hlt (hvi.trans hlt))
  have hs := P.sep a _ _ hne _ (P.mem a (j+i)) _ (P.mem a v)
  rw [P.grid_congr hj] at hs
  have hl := (mul_le_mul_of_nonneg_left (le_max_left _ _) P.pos.le).trans hs
  have h := ((P.ρ_scale d).bounds P.injective (show j+i ≤ P.p d by omega)
    (show v ≤ P.p d by omega) hu).1
  rw [mem_ball_iff_norm, norm_sub_rev, outputDisk]
  exact not_lt.mpr (by linarith only [h, hl, norm_nonneg (x c (j+i) - x c v)])

theorem neighbor_bounds (hg : P.GapDepth l) (hj : P.p a ∣ j)
    (hn : k = j + P.p (a+l) ∨ j = k + P.p (a+l)) (hi : i ≤ P.p a)
    (hjd : j + P.p a ≤ P.p d) (hkd : k + P.p a ≤ P.p d)
    (hu : u ∈ closedBall c (P.ρ d)) :
    3/4 * (P.δ / P.A^(l+1)) * diam (P.X a i) ≤ dist (x u (k+i)) (x u (j+i)) ∧
    dist (x u (k+i)) (x u (j+i)) < P.outputDisk a i / 2 := by
  have hh := (P.ρ_scale d).bounds P.injective (show j+i ≤ P.p d by omega)
    (show k+i ≤ P.p d by omega) hu
  rw [dist_comm, dist_eq_norm]
  have hdist := dist_le_diam_of_mem (P.compact (a+l) (j+i)).isBounded
    (P.mem _ _) (P.neighbor_mem hn i)
  rw [dist_eq_norm] at hdist
  have hsmall := hg a (j+i)
  rw [P.grid_congr hj] at hsmall
  constructor
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (P.neighbor_base hj hn i) (by norm_num)).trans hh.1
  · unfold outputDisk
    linarith only [hh.2, hdist, hsmall, mul_pos P.pos (P.size a i)]

end MandelbrotArea.Kurik.Rate.Phases
