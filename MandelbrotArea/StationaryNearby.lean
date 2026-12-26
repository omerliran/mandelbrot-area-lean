module

public import MandelbrotArea.StationarySample
public import MandelbrotArea.StationaryPropagate
public import MandelbrotArea.StationaryAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nearby fixed marks force the multiplier towards one

When the return is injective on enlarged disks, each inverse extends
to twice its frame radius. The failed doubling of the frame must then
come from two close marks. Their secant slope for the return is one.
-/

open Set Metric Function

namespace MandelbrotArea.Periods.Stationary.Sample

/-- Uniform injectivity excludes the inverse obstruction to doubling. -/
public theorem neighbor (S : Sample)
    (all : ∀ k < S.p, InjOn S.F (ball (S.X k) (8 * S.r k))) :
    ∃ i < S.p, ∃ j < S.p, i ≠ j ∧ dist (S.X i) (S.X j) < 2 * S.r i := by
  by_contra! far
  apply S.stop
  intro i hi
  exact ⟨mul_pos two_pos (S.rp hi), far i hi, inverses S.e S.lo.le hi (S.rp hi) (all i hi)⟩

/-- On a common injectivity scale R the normalized linearization error
at the neighboring fixed mark bounds the full complex multiplier gap. -/
public theorem near_one (S : Sample) {R : ℝ} (big : 64 ≤ R)
    (all : ∀ k < S.p, InjOn S.F (ball (S.X k) (R * S.r k))) :
    ‖S.μ - 1‖ ≤ 512 / R := by
  have rp : 0 < R := by linarith only [big]
  obtain ⟨i,hi,j,hj,ne,near⟩ := S.neighbor fun k hk ↦
    (all k hk).mono (ball_subset_ball
      (mul_le_mul_of_nonneg_right (by linarith only [big]) (S.rp hk).le))
  have p := S.rp hi
  have dp := p.trans_le ((S.fr i hi).2.1 j hj ne)
  rw [dist_comm] at dp near
  have small : 32 * dist (S.X j) (S.X i) ≤ R * S.r i := by
    linarith only [near, mul_le_mul_of_nonneg_right big p.le]
  have fixed (k : ℕ) : S.F (S.X k) = S.X k :=
    (show IsPeriodicPt (quad S.c) S.p S.z from S.e.1).apply_iterate k
  have slope : deriv S.F (S.X i) = S.μ :=
    (state S.c (S.X i) S.p).2.deriv.trans (turn S.e S.pos i)
  have err := affine_bound (f := S.F) (mul_pos rp p)
    ((Renorm.iterate_entire S.c S.p).mono (subset_univ _)) (all i hi) small
  rw [fixed, fixed, slope, ← one_sub_mul, norm_mul, norm_sub_rev (1 : ℂ) S.μ,
    ← dist_eq_norm (S.X j) (S.X i)] at err
  refine (le_of_mul_le_mul_right err dp).trans ?_
  calc
    _ ≤ 128 * (2 * S.r i) / (R * S.r i) * 2 :=
      mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left near.le (by norm_num)) (by positivity))
        S.hi (norm_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

end MandelbrotArea.Periods.Stationary.Sample
