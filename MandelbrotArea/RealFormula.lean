module

public import MandelbrotArea.FiniteExpressions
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
# A real function with a controlled complex extension

The extension is given by a formula, and the integer output of the
bound is used in the later change of variables.
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g h : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

variable {F G H : ℝ → ℝ}

public structure Extension (F : ℝ → ℝ) where
  fn : ℂ → ℂ
  scale : Bound fn
  form : Formula fn
  real : ∀ t : ℝ, fn t = (F t:ℂ)

namespace Extension

variable (d : Extension F) (e : Extension G)

@[expose] public def identity : Extension (fun t ↦ t) :=
  ⟨_,Bound.identity,Formula.id,fun _ ↦ rfl⟩

@[expose] public def constant (a : ℝ) (p : Number a) : Extension (fun _ ↦ a) :=
  ⟨_,Bound.constant a,p,fun _ ↦ rfl⟩

@[expose] public def add : Extension (fun t ↦ F t + G t) :=
  ⟨_,d.scale.add e.scale,d.form.add e.form,fun t ↦ by rw [d.real,e.real,Complex.ofReal_add]⟩

@[expose] public def sub : Extension (fun t ↦ F t - G t) :=
  ⟨_,d.scale.sub e.scale,d.form.sub e.form,fun t ↦ by rw [d.real,e.real,Complex.ofReal_sub]⟩

@[expose] public def mul : Extension (fun t ↦ F t * G t) :=
  ⟨_,d.scale.mul e.scale,d.form.mul e.form,fun t ↦ by rw [d.real,e.real,Complex.ofReal_mul]⟩

@[expose] public def div (a : ℝ) (p : Number a) : Extension (fun t ↦ F t / a) :=
  ⟨_,d.scale.div a,d.form.div p,fun t ↦ by rw [d.real,Complex.ofReal_div]⟩

@[expose] public def pow (n : ℕ) : Extension (fun t ↦ F t ^ n) :=
  ⟨_,d.scale.pow n,d.form.pow n,fun t ↦ by rw [d.real,Complex.ofReal_pow]⟩

@[expose] public def sin : Extension (fun t ↦ Real.sin (F t)) :=
  ⟨_,d.scale.sin (fun t ↦ by rw [d.real,Complex.ofReal_im]),d.form.sin,fun t ↦
    by rw [d.real,Complex.ofReal_sin]⟩

@[expose] public def cos : Extension (fun t ↦ Real.cos (F t)) := by
  simp only [← Real.sin_add_pi_div_two]
  exact (d.add (constant _ (Number.pi.div .two))).sin

public lemma bound (b : 2 ≤ r) (a : |x| ≤ r) : |F x| ≤ r^d.scale.k := by
  have h := d.scale.base b a
  rwa [d.real,Complex.norm_real,Real.norm_eq_abs] at h

@[expose] public def root (p : ∀ y, 1/4 ≤ F y) : Extension (fun t ↦ √(F t)) := by
  have a : Away d.fn 2 := by
    intro r x q _
    rw [d.real,Complex.ofReal_re]
    exact (by norm_num : (1:ℝ) ≤ 1/4 * 2^2).trans
      (mul_le_mul (p _) (pow_le_pow_left₀ (by norm_num) q _) (by positivity) (by linarith [p x]))
  refine ⟨_,d.scale.root a,d.form.sqrt,fun t ↦ ?_⟩
  rw [d.real,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by linarith [p t])]

end Extension

end
end MandelbrotArea.AnalyticSum
