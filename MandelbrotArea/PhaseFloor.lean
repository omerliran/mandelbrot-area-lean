module

public import MandelbrotArea.TriangleGuard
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
# Decoding the triangular index

The decoder agrees with floor on the discrete set where the triangular
polynomial has half-integral values. It is real analytic on the line.
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g h : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

variable {F G H : ℝ → ℝ}

@[expose] public def strip (y : ℝ) := y-1/2 +
  phase (guard y) (Real.sin (π*y)*Real.cos (π*y))/π

public lemma phase_sincos (p : 0 < x) (v : x < π) :
    phase (Real.sin x ^ 2) (Real.sin x * Real.cos x) = π/2-x := by
  have a : π/2-x ∈ Ioc (-π) π := ⟨by linarith,by linarith⟩
  have h := Complex.arg_mul_cos_add_sin_mul_I
    (Real.sin_pos_of_pos_of_lt_pi p v) a
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub] at h
  convert h using 1
  unfold phase
  push_cast
  congr 1
  ring

public lemma strip_eq (a : (n:ℝ) < x) (b : x < (n:ℝ)+1)
    (e : Real.cos (π*tri x) = 0) : strip x = (n:ℝ) := by
  let t := π*(x-n)
  have p := Real.pi_pos
  have l : 0 < t := by unfold t; nlinarith
  have u : t < π := by unfold t; nlinarith
  have j : π*x = t + n*π := by unfold t; ring
  have m : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have c : guard x = Real.sin t ^ 2 := by
    unfold guard
    rw [e,zero_pow (by decide),add_zero,j,Real.sin_add_nat_mul_pi,mul_pow,m,one_mul]
  have d : Real.sin (π*x) * Real.cos (π*x) = Real.sin t * Real.cos t := by
    rw [j,Real.sin_add_nat_mul_pi,Real.cos_add_nat_mul_pi]
    linear_combination Real.sin t * Real.cos t * m
  unfold strip
  rw [c,d,phase_sincos l u]
  unfold t
  field_simp
  ring

namespace Extension

variable (d : Extension F)

@[expose] public def tri : Extension (fun t ↦ AnalyticSum.tri (F t)) :=
  (d.mul (d.add (constant 1 .one))).div 2 .two

@[expose] public def angle : Extension (fun t ↦ π*(F t)) :=
  (constant _ .pi).mul d

@[expose] public def guard : Extension (fun t ↦ AnalyticSum.guard (F t)) :=
  (d.angle.sin.pow 2).add (d.tri.angle.cos.pow 2)

public theorem guard_away (b : 2 ≤ r) (v : |x| ≤ r) :
    1 ≤ AnalyticSum.guard (F x) * r^(2*d.scale.k + 5) := by
  have p := two b d.scale.pos
  have u := guard_lower p (d.bound b v)
  rw [pow_add,mul_comm 2 d.scale.k,pow_mul]
  exact u.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((by norm_num : (32:ℝ) ≤ 2^5).trans (pow_le_pow_left₀ (by norm_num) b 5)) (sq_nonneg _))
    (by unfold AnalyticSum.guard; positivity))

@[expose] public def strip : Extension (fun t ↦ AnalyticSum.strip (F t)) :=
  (d.sub (constant _ .half)).add
    ((d.guard.phase (d.angle.sin.mul d.angle.cos) d.guard_away).div π .pi)

end Extension

end
end MandelbrotArea.AnalyticSum
