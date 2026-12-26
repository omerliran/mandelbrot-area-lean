module

public import KB.SecantLog

/-! # One depth gap controls the logarithm of every secant -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology

namespace MandelbrotArea.Kurik.Rate

theorem choose_log_gap {γ A δ B : ℝ} (hg : 1 < γ) (ha : 0 < A) (hd : 0 < δ)
    (hb : 0 < B) (l : ℕ) :
    ∃ t : ℕ, l ≤ t ∧ 4/γ^t ≤ 1/4 ∧
      4*(4/γ^t) * Real.log (B/(δ/A^(t+2))) ≤ 1/32 := by
  have h0 : Tendsto (fun t : ℕ => 1 / γ^t) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_pow_const_div_const_pow_of_one_lt 0 hg
  have h1 : Tendsto (fun t : ℕ => (t:ℝ) / γ^t) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hg
  have h2 : Tendsto (fun t : ℕ => 4/γ^t) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using h0.const_mul 4
  have h3 : Tendsto (fun t : ℕ => 4*(4/γ^t) * Real.log (B/(δ/A^(t+2)))) atTop (𝓝 0) := by
    have h := (h0.mul_const (16 * (Real.log B - Real.log δ + 2 * Real.log A))).add
      (h1.mul_const (16 * Real.log A))
    rw [zero_mul, zero_mul, zero_add] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.log_div hb.ne' (div_pos hd (pow_pos ha _)).ne',
      Real.log_div hd.ne' (pow_pos ha _).ne', Real.log_pow]
    push_cast
    ring
  exact ((eventually_ge_atTop l).and
    ((h2.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))).and
    (h3.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/32))))).exists

end MandelbrotArea.Kurik.Rate
