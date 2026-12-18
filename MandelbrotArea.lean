module

public import MandelbrotArea.Coefficients
import Ray.Mandelbrot
import Ray.Multibrot.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact area of the Mandelbrot set as a convergent series

The left side uses the bounded critical orbit definition. The right side
uses only π and a series with executable rational terms. The analytic
area theorem and the exterior map are from Geoffrey Irving's Ray project.
-/

open Filter Finset MeasureTheory
open scoped Real Topology

namespace MandelbrotArea

/-- Parameters for which the orbit of zero under z ↦ z² + c stays bounded. -/
@[expose] public def M : Set ℂ :=
  {c | ∃ R : ℝ, ∀ n : ℕ, ‖(fun z ↦ z ^ 2 + c)^[n] 0‖ ≤ R}

/-- Ray starts its orbit at c, the first iterate of zero. Once an iterate
has norm greater than two the orbit escapes. -/
public theorem M_eq_multibrot : M = multibrot 2 := by
  ext c
  change (∃ R : ℝ, ∀ n : ℕ, ‖(f' 2 c)^[n] 0‖ ≤ R) ↔ _
  constructor
  · rintro ⟨R, h⟩
    rw [← mandelbrot_eq_multibrot]
    intro escapes
    change Tendsto (fun n ↦ ‖(f' 2 c)^[n] c‖) atTop atTop at escapes
    obtain ⟨n, hn⟩ := (escapes.eventually (eventually_gt_atTop R)).exists
    specialize h (n + 1)
    rw [Function.iterate_succ_apply, f_0'] at h
    exact hn.not_ge h
  · intro hc
    refine ⟨2, fun n ↦ ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply, f_0']
      exact le_of_not_gt fun h ↦ not_multibrot_of_two_lt h hc

/-- Convergence is part of the proof, independent of Lean's default value
for the sum of a divergent series. -/
public theorem area_hasSum :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (b n : ℝ) ^ 2) ((π - volume.real M) / π) := by
  rw [M_eq_multibrot]
  refine ((hasSum_one (d := 2)).div_const π).congr_fun fun n ↦ ?_
  rw [← b_correct, Complex.norm_ratCast, sq_abs]
  field_simp

/-- Exact planar area, with each b n calculated by finite rational arithmetic. -/
public theorem area_exact :
    volume.real M = π * (1 - ∑' n : ℕ, (n : ℝ) * (b n : ℝ) ^ 2) := by
  rw [M_eq_multibrot, multibrot_volume_eq]
  simp only [← b_correct, Complex.norm_ratCast, sq_abs]

/-- The same equality for Lebesgue measure itself, using compactness to
exclude infinite measure. -/
public theorem volume_exact :
    volume M = ENNReal.ofReal (π * (1 - ∑' n : ℕ, (n : ℝ) * (b n : ℝ) ^ 2)) := by
  rw [← area_exact, measureReal_def, ENNReal.ofReal_toReal]
  rw [M_eq_multibrot]
  exact isCompact_multibrot.measure_lt_top.ne

/-- The finite rational computations, multiplied by π, converge to the area.
No effective stopping rule is assumed or inferred here. -/
public theorem factor_limit :
    Tendsto (fun N ↦ π * (factor N : ℝ)) atTop (𝓝 (volume.real M)) := by
  have h := (area_hasSum.tendsto_sum_nat.const_sub 1).const_mul π
  rw [← area_hasSum.tsum_eq, ← area_exact] at h
  simpa only [factor_eq, Rat.cast_sub, Rat.cast_one, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_pow] using h

/-- Ray's cusp estimate forces a positive contribution beyond every cutoff. -/
private lemma later_term (N : ℕ) : ∃ n ≥ N, 0 < (n : ℝ) * (b n : ℝ) ^ 2 := by
  obtain ⟨k, hk, hN⟩ := (areaTail_pow_two_ge.and (eventually_ge_atTop N)).exists
  have ht : 0 < areaTail (2 ^ k) := lt_of_lt_of_le (by positivity) hk
  by_contra! h
  apply ht.ne'
  refine Eq.trans (b := ∑' _ : ℕ, (0 : ℝ)) ?_ tsum_zero
  unfold areaTail
  refine tsum_congr fun n ↦ ?_
  split
  · rename_i hn
    rw [← b_correct, Complex.norm_ratCast, sq_abs]
    exact le_antisymm (h n (hN.trans (Nat.lt_two_pow_self.trans hn).le)) (by positivity)
  · rfl

/-- No finite truncation of this particular series gives the exact area. -/
public theorem factor_strict (N : ℕ) : volume.real M < π * (factor N : ℝ) := by
  obtain ⟨n, hn, hp⟩ := later_term N
  have h := area_hasSum.summable.sum_le_tsum (insert n (range N)) (fun _ _ ↦ by positivity)
  rw [sum_insert (show n ∉ range N from fun h ↦ hn.not_gt (mem_range.mp h))] at h
  rw [area_exact, factor_eq]
  push_cast
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left ((lt_add_of_pos_left _ hp).trans_le h) _) Real.pi_pos

end MandelbrotArea
