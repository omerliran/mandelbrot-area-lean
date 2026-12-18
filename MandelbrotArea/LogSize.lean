module

public import MandelbrotArea.LogTransport
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
The size estimates require only two coarse measurements at the
dynamical scale. The exponent counts factors of eight.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a c x t : ℂ} {r d : ℝ} {n i m : ℕ} {g : ℂ → ℂ}
variable {f H Y : ℂ → ℂ} {j : ℕ}

open Complex (exp)

lemma exp_size (u : 0 < m) : (76032 * (8:ℝ)^m)^2 * (6*m) ≤ 2^(48*m) := by
  have z : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have t : (76032:ℝ)^2 * 6 ≤ (2^41)^m :=
    (by norm_num : (76032:ℝ)^2*6 ≤ 2^41).trans (le_self_pow₀ (by norm_num) u.ne')
  calc
    _ = (76032^2 * 6) * (64:ℝ)^m * m := by
      rw [mul_pow,← pow_mul,mul_comm m,pow_mul]
      norm_num
      ring
    _ ≤ (2^41)^m * 64^m * (2:ℝ)^m := by gcongr
    _ = _ := by rw [← mul_pow,← mul_pow,pow_mul]; norm_num

namespace Pivot
variable (p : Pivot a r n g Y H)
include p

public theorem H_bound (u : 0 < m) (v : (1/8:ℝ)^m ≤ ‖g a - Y a‖)
    (ht : t ∈ ball a (safe r)) : ‖H t‖ ≤ m := by
  obtain ⟨f,h,e,d⟩ := p.log_pair
  have w := e a (mem_ball_self p.pos)
  have l := p.dist_base
  rw [← w,Complex.norm_exp] at v l
  have q := Real.log_le_log (by positivity) v
  rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one,Real.log_exp] at q
  have z : 1 ≤ (m:ℝ) := by exact_mod_cast u
  have j : |(f a).re| ≤ 7*m := abs_le.mpr ⟨by
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ) < 8)) (Nat.cast_nonneg (α := ℝ) m)],
    by linarith [Real.add_one_le_exp (f a).re]⟩
  have A := bounded_step h p.pos (fun t ht ↦ by rw [e _ ht]; exact p.first_bound ht) ht
  have B := bounded_step (h.fun_add p.ana) p.pos (fun t ht ↦ by
    rw [d _ ht]; exact p.second_bound ht) ht
  rw [p.zero,add_zero] at B
  have b := norm_sub_le (f t + H t - f a) (f t - f a)
  rw [sub_sub_sub_cancel_right,add_sub_cancel_left] at b
  linarith

public lemma H_slope (u : 0 < m) (v : (1/8:ℝ)^m ≤ ‖g a - Y a‖)
    (ht : t ∈ ball a (safe r)) : ‖dslope H a t‖ * safe r ≤ m := by
  rw [← le_div_iff₀ (safe_pos p.pos)]
  exact Complex.norm_dslope_le_div_of_mapsTo_ball
    ((p.ana.mono (safe_sub p.pos)).differentiableOn)
    (fun z hz ↦ by rw [mem_closedBall,p.zero,dist_zero_right]; exact p.H_bound u v hz) ht

public lemma bound_log (u : 0 < m) (v : (1/8:ℝ)^m ≤ ‖g a - Y a‖)
    (ht : t ∈ ball a (safe r)) (l : ‖stretching g n t‖ ≤ 76032*8^m) :
    ‖logTransport a r n g Y H t‖ ≤ 2^(48*m) := by
  rw [logTransport,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (safe_pos p.pos),norm_pow]
  refine le_trans (b := ‖stretching g n t‖^2 * (‖g t-Y t‖ * (‖dslope H a t‖ * safe r)))
    (le_of_eq (by ring)) (le_trans ?_ (exp_size u))
  have := safe_pos p.pos
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) l 2) (mul_le_mul
    (p.first_bound (safe_sub p.pos ht)) (p.H_slope u v ht) (by positivity) (by norm_num))
    (by positivity) (by positivity)

end Pivot

end
end MandelbrotArea.Rigidity
