module

public import MandelbrotArea.WaveGap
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
# An integrable bound for the meromorphic integrand

The Gaussian only uses the cell-independent variable wave. On the
boundary of each cell the integrand is bounded by a translate of a
fixed Cauchy density times the corresponding sample.
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

public lemma gauss_aux (m : a+x^2/8 ≤ b+725) :
    Real.exp a * (1+x^2) ≤ 8*Real.exp 725 * Real.exp b := by
  have v : 1+x^2 ≤ 8*Real.exp (x^2/8) :=
    by linarith [Real.add_one_le_exp (x^2/8)]
  calc
    _ ≤ Real.exp a * (8*Real.exp (x^2/8)) :=
      mul_le_mul_of_nonneg_left v (Real.exp_pos _).le
    _ = 8 * Real.exp (a+x^2/8) := by rw [Real.exp_add]; ring
    _ ≤ 8 * Real.exp (b+725) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

public lemma square_re (z : ℂ) : (z^2).re = ‖z‖^2 - 2*z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,pow_two,Complex.mul_re]
  ring

@[expose] public def major : ℝ := 192 * Real.exp 725
public lemma major_pos : 0 < major := by unfold major; positivity

variable {F G H : ℝ → ℝ}

namespace Extension
variable (d : Extension F)

@[expose] public def damp (z : ℂ) :=
  d.fn (coord d.scale.k z) - wave d.scale.k z ^ 2

@[expose] public def numerator (z : ℂ) :=
  π * Complex.cos (π * coord d.scale.k z) * Complex.exp (d.damp z)

@[expose] public def kernel (z : ℂ) :=
  d.numerator z / wave d.scale.k z

public lemma gaussian (h : Cell d.scale.k n z) :
    ‖Complex.exp (d.damp z)‖ * (1+(z.re-pole d.scale.k n)^2) ≤
      8*Real.exp 725 * Real.exp (F n) := by
  rw [Complex.norm_exp]
  apply gauss_aux
  have a := (Complex.abs_re_le_norm _).trans h.gap
  rw [Complex.sub_re,Complex.ofReal_re] at a
  have q := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at q
  have v := pow_le_pow_left₀ (abs_nonneg _) h.wave_im 2
  rw [sq_abs] at v
  rw [damp,Complex.sub_re,square_re]
  linarith [d.increase h,sq_nonneg (‖wave d.scale.k z‖-2)]

public lemma kernel_bound (h : Cell d.scale.k n z)
    (p : 1 ≤ ‖z - (pole d.scale.k n:ℂ)‖) :
    ‖d.kernel z‖ ≤ major * Real.exp (F n) / (1+(z.re-pole d.scale.k n)^2) := by
  have l := p.trans h.gap
  have u : 0 < ‖wave d.scale.k z‖ := by linarith
  rw [kernel,numerator,norm_div,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [div_le_div_iff₀ u (by positivity)]
  have c : π*‖Complex.cos (π*coord d.scale.k z)‖ ≤ 12 :=
    (mul_le_mul Real.pi_lt_four.le (cos_bound h.angle_height) (norm_nonneg _)
      (by norm_num)).trans (by norm_num)
  rw [mul_assoc]
  apply (mul_le_mul c (d.gaussian h) (by positivity) (by norm_num)).trans
  unfold major
  linarith [mul_le_mul_of_nonneg_left l
    (show 0 ≤ Real.exp 725 * Real.exp (F n) by positivity)]

public lemma coarse (h : Cell d.scale.k n z)
    (p : 1 ≤ ‖z - (pole d.scale.k n:ℂ)‖) :
    ‖d.kernel z‖ ≤ major * Real.exp (F n) :=
  (d.kernel_bound h p).trans (div_le_self (mul_nonneg major_pos.le (Real.exp_pos _).le)
    (le_add_of_nonneg_right (sq_nonneg _)))

end Extension

end
end MandelbrotArea.AnalyticSum
