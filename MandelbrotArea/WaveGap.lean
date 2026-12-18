module

public import MandelbrotArea.LogCells
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Separation of the poles and control of the extension
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

namespace Cell
variable (h : Cell k n z)
include h

public lemma lower : z.re * ‖coord k z - (n:ℂ)‖ ≤ ‖wave k z‖ := by
  have u := local_sin h.spread
  rw [periodic_norm] at u
  rw [wave,norm_mul]
  exact mul_le_mul (Complex.re_le_norm _) u (norm_nonneg _) (norm_nonneg _)

public lemma gap : ‖z - (pole k n:ℂ)‖ ≤ 2*‖wave k z‖ := by
  have u := local_sin h.spread
  rw [periodic_norm] at u
  have a := Complex.norm_exp_sub_one_le
    (show ‖(n:ℂ)-coord k z‖ ≤ 1 by rw [norm_sub_rev]; linarith [h.spread])
  have e : Complex.exp ((n:ℂ)-coord k z) = (pole k n:ℂ)/z := by
    rw [coord,show (n:ℂ)-(Complex.log z-offset k) = ↑(offset k+(n:ℝ))-Complex.log z by
      push_cast; ring,Complex.exp_sub,Complex.exp_log h.ne,pole,Complex.ofReal_exp]
  rw [e,div_sub_one h.ne,norm_div,norm_sub_rev,norm_sub_rev (n:ℂ)] at a
  have t := (div_le_iff₀ (norm_pos_iff.mpr h.ne)).mp a
  rw [wave,norm_mul]
  linarith [mul_le_mul_of_nonneg_right u (norm_nonneg z)]

public lemma no_zero (p : z ≠ (pole k n:ℂ)) : wave k z ≠ 0 := by
  intro e
  have t := h.gap
  rw [e,norm_zero,mul_zero] at t
  exact p (sub_eq_zero.mp (norm_le_zero_iff.mp t))

public lemma reach :
    dist (coord k z) (↑(Real.log z.re-offset k))*((n:ℝ)+2)^k < 1 := by
  have b : (2:ℝ) ≤ (n:ℝ)+2 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have e := (mul_le_mul_of_nonneg_left (powers b (by omega : k ≤ 3*k+1))
    (by norm_num : (0:ℝ) ≤ 100)).trans h.large
  linarith [h.shift,mul_le_mul_of_nonneg_left e
    (dist_nonneg (x:=coord k z) (y:=↑(Real.log z.re-offset k)))]

public lemma diff (d : Bound f) (e : d.k = k) : DifferentiableAt ℂ f (coord k z) := by
  exact (d.test (le_add_of_nonneg_left (Nat.cast_nonneg _))
    h.anchor (by rw [e]; exact h.reach)).1

public lemma near (v : ‖wave k z‖ < ((n:ℝ)+2)^k) :
    dist (coord k z) (n:ℂ) * ((n:ℝ)+2)^(2*k+1) < 1 := by
  have p := h.large
  rw [show 3*k+1 = k+(2*k+1) by omega,pow_add] at p
  rw [dist_eq_norm]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((n:ℝ)+2)^k by positivity)
  have t := h.lower.trans_lt v
  linarith [mul_le_mul_of_nonneg_right p (norm_nonneg (coord k z-(n:ℂ))),
    show 0 < ((n:ℝ)+2)^k by positivity]

end Cell

variable {F : ℝ → ℝ}
namespace Extension

variable (d : Extension F)
public lemma increase (h : Cell d.scale.k n z) :
    (d.fn (coord d.scale.k z)).re ≤ F n + 1 + 2*‖wave d.scale.k z‖ := by
  let k := d.scale.k
  have b : (2:ℝ) ≤ (n:ℝ)+2 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have a : |(n:ℝ)| ≤ (n:ℝ)+2 := by rw [abs_of_nonneg (by positivity)]; linarith
  by_cases q : ‖wave k z‖ < ((n:ℝ)+2)^k
  · have u := h.near q
    rw [← Complex.ofReal_natCast] at u
    have e := d.scale.close b a (n:=0) u
    rw [pow_zero,mul_one,dist_eq_norm,d.real] at e
    have v := (Complex.re_le_norm _).trans_lt e
    rw [Complex.sub_re,Complex.ofReal_re] at v
    linarith [norm_nonneg (wave d.scale.k z)]
  have u := (Complex.re_le_norm _).trans (d.scale.test b h.anchor h.reach).2
  have v := (neg_le_abs _).trans (d.bound b a)
  linarith

end Extension

end
end MandelbrotArea.AnalyticSum
