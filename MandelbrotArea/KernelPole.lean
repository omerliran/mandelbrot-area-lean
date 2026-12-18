module

public import MandelbrotArea.ContourWeight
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
# Differentiation and the value of each residue
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

public lemma dcoord (p : 0 < z.re) (k : ℕ) :
    HasDerivAt (coord k) z⁻¹ z := (Complex.hasDerivAt_log (.inl p)).sub_const _

public lemma dwave (p : 0 < z.re) (k : ℕ) :
    HasDerivAt (wave k) (Complex.sin (π*coord k z) +
      π*Complex.cos (π*coord k z)) z := by
  have a : z ≠ 0 := fun e ↦ p.ne (by rw [e,Complex.zero_re])
  convert (hasDerivAt_id' z).mul (((dcoord p k).const_mul (π:ℂ)).csin) using 1
  · rfl
  field_simp

@[expose] public def speed (n : ℕ) := (π:ℂ)*Complex.cos (π*n)

public theorem wave_deriv (k n : ℕ) : deriv (wave k) (pole k n) = speed n := by
  have h := dwave (pole_mem k n).pos k
  have a : Complex.sin (π*(n:ℂ)) = 0 := by
    rw [mul_comm,← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_sin,
      Real.sin_nat_mul_pi,Complex.ofReal_zero]
  rw [h.deriv,coord_pole,a,zero_add,speed]

public lemma speed_ne (n : ℕ) : speed n ≠ 0 := by
  rw [speed,mul_comm (π:ℂ) (n:ℂ),← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_cos,Real.cos_nat_mul_pi]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (by norm_num)))

variable {F G H : ℝ → ℝ}

namespace Extension
variable (d : Extension F)

public lemma pole_value (n : ℕ) :
    d.numerator (pole d.scale.k n) / deriv (wave d.scale.k) (pole d.scale.k n) =
      (Real.exp (F n):ℂ) := by
  rw [numerator,damp,wave_pole,coord_pole,zero_pow (by decide),sub_zero,
    ← Complex.ofReal_natCast,d.real,← Complex.ofReal_exp,wave_deriv,
    Complex.ofReal_natCast]
  exact mul_div_cancel_left₀ _ (speed_ne _)

public lemma numerator_diff (h : Cell d.scale.k n z) : DifferentiableAt ℂ d.numerator z := by
  have t := ((dcoord h.pos d.scale.k).const_mul (π:ℂ)).ccos
  have e := ((h.diff d.scale rfl).comp z (dcoord h.pos d.scale.k).differentiableAt).sub ((dwave h.pos d.scale.k).differentiableAt.pow 2)
  exact (t.differentiableAt.const_mul _).mul e.cexp

public lemma kernel_diff (h : Cell d.scale.k n z) (p : z ≠ (pole d.scale.k n:ℂ)) :
    DifferentiableAt ℂ d.kernel z :=
  (d.numerator_diff h).div (dwave h.pos _).differentiableAt (h.no_zero p)

end Extension

end
end MandelbrotArea.AnalyticSum
