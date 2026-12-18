module

public import MandelbrotArea.EscapeBranch
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform bounds for the point-separating multiplier

Write w for the position relative to the start, and d for the
endpoint displacement. The quadratic identity gives a uniform
bound near the start and decay away from it. Both estimates are
independent of the width of the escaping component.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

variable {f g : ℕ → ℂ}

variable {u v y : ℂ} {R : ℝ}

@[expose] public def peak (u w z : ℂ) := 1 + 2*w*(z-1)/u

public lemma peak_identity (hu : u ≠ 0) (hw : w ≠ 0) (t : z^2 = (w-u)/w) :
    peak u w z * (z+1) = z-1 ∧
    ‖u‖ * ‖peak u w z-1‖^2 = 4 * ‖w‖ * ‖peak u w z‖ := by
  have h := (eq_div_iff hw).mp t
  have q : u*(peak u w z-1)^2 = -4*w*peak u w z := by
    unfold peak
    field_simp
    linear_combination 4*w*h
  constructor
  · unfold peak
    field_simp
    linear_combination 2*h
  · simpa only [norm_mul,norm_pow,norm_neg,Complex.norm_ofNat] using congrArg norm q

public lemma peak_bound (hu : u ≠ 0) (hw : w ≠ 0) (t : z^2 = (w-u)/w)
    (s : 8*‖u‖ ≤ ‖w‖ → ‖z-1‖ ≤ 1/4) : ‖peak u w z‖ ≤ 34 := by
  obtain ⟨l,k⟩ := peak_identity hu hw t
  rcases le_total (8*‖u‖) ‖w‖ with a|a
  · have m := norm_sub_norm_le (2:ℂ) (-(z-1))
    rw [norm_neg,show (2:ℂ) - -(z-1) = z+1 by ring,Complex.norm_ofNat] at m
    have b : 1 ≤ ‖z+1‖ := by linarith [s a]
    refine (le_mul_of_one_le_right (norm_nonneg _) b).trans ?_
    rw [← norm_mul,l]
    linarith [s a]
  · have q : ‖peak u w z-1‖^2 ≤ 32*‖peak u w z‖ := by
      apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hu)
      rw [k]
      nlinarith [mul_le_mul_of_nonneg_right a (norm_nonneg (peak u w z))]
    have r := norm_sub_norm_le (peak u w z) 1
    rw [norm_one] at r
    by_contra! j
    nlinarith

public lemma peak_decay (hu : u ≠ 0) (hw : w ≠ 0) (t : z^2 = (w-u)/w)
    (b : ‖peak u w z‖ ≤ 34) : ‖w‖ * ‖peak u w z‖ ≤ 307*‖u‖ := by
  have q := norm_sub_le (peak u w z) 1
  rw [norm_one] at q
  have l : ‖peak u w z-1‖^2 ≤ 1228 := by nlinarith [norm_nonneg (peak u w z-1)]
  linarith [(peak_identity hu hw t).2,mul_le_mul_of_nonneg_left l (norm_nonneg u)]

public lemma peak_near (hu : u ≠ 0) (hw : w ≠ 0) (t : z^2 = (w-u)/w)
    (b : ‖peak u w z‖ ≤ 34) (l : 1024*‖w‖ ≤ ‖u‖) :
    1/2 ≤ ‖peak u w z‖ := by
  have q : ‖peak u w z-1‖^2 ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hu)
    rw [(peak_identity hu hw t).2]
    nlinarith [norm_nonneg w]
  have m := norm_sub_norm_le (1:ℂ) (peak u w z)
  rw [norm_one,norm_sub_rev] at m
  nlinarith

end
end MandelbrotArea.Periods.SummableOrbit
