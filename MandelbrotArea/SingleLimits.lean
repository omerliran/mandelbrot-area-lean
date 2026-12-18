module

public import MandelbrotArea.SinglePulse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Stability of integer detection at diverging arguments
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

variable {H F G T : ℕ → ℝ} {N K : ℕ → ℕ}

public lemma tiny (h : Tendsto G atTop (𝓝 0)) (b : ∀ n, |F n| ≤ G n) :
    Tendsto F atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n ↦ abs_nonneg (F n)) b

public lemma vanishes (h : Tendsto G atTop (𝓝 0)) (p : ∀ n, 0 ≤ F n)
    (b : ∀ n, F n ≤ G n) : Tendsto F atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h p b

public lemma ripple_bound (x : ℝ) (n : ℤ) : ripple x ^ 2 ≤ π^2*(x-n)^2 := by
  have h : |Real.sin ((x-n)*π)| = |ripple x| := by
    rw [sub_mul,Real.sin_sub_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul,
      ripple,mul_comm]
  have e := sq_le_sq.mpr h.ge
  apply le_trans e
  rw [mul_comm,← mul_pow]
  exact Real.sin_sq_le_sq

public lemma ripple_zero {Z : ℕ → ℤ} (h : Tendsto (fun n ↦ F n - (Z n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ripple (F n)^2) atTop (𝓝 0) := by
  apply vanishes _ (fun _ ↦ sq_nonneg _) (fun n ↦ ripple_bound _ (Z n))
  simpa using (h.pow 2).const_mul (π^2)

public lemma wave_zero {Z : ℕ → ℤ} (h : Tendsto (fun n ↦ F n - (Z n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ wave (F n)) atTop (𝓝 0) := by
  have v := Real.continuous_sin.continuousAt.tendsto.comp (h.mul_const (2*π))
  have w : Tendsto (fun n ↦ Real.sin ((F n - (Z n:ℝ)) * (2*π))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using v
  simp only [sub_mul,Real.sin_sub_int_mul_two_pi] at w
  simpa [wave] using w.div_const (2*π)

public lemma wave_error (x : ℝ) (m : ℕ) : |wave x-(x-m)| ≤ 16 * |x-m|^3 := by
  have p : 0 < 2*π := by positivity
  have h := Real.abs_sub_sin_le ((x-m)*(2*π))
  rw [abs_mul,abs_of_pos p,sub_mul,Real.sin_sub_nat_mul_two_pi,← sub_mul] at h
  rw [abs_sub_comm,wave,show x-(m:ℝ)-Real.sin (x*(2*π))/(2*π) =
      ((x-m)*(2*π)-Real.sin (x*(2*π)))/(2*π) by field_simp,abs_div,abs_of_pos p,div_le_iff₀ p]
  apply h.trans
  have a : (2*π)^2 ≤ 64 := by nlinarith [Real.pi_lt_four]
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ |x-m|^3 * (2*π)),
    show 0 ≤ |x-m|^3*(2*π) by positivity]

end Single

end
end MandelbrotArea.Sharp
