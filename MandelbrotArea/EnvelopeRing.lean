module

public import MandelbrotArea.AnalyticEnvelope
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
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic and oscillatory elementary functions
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g h : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

namespace Bound

variable (d : Bound f) (e : Bound g)

@[expose] public def add : Bound (fun z ↦ f z + g z) := by
  refine ⟨d.k+e.k+1,by omega,?_⟩
  intro r x z b t h
  obtain ⟨l,u⟩ := d.test b t (narrow b (by omega) h)
  obtain ⟨m,v⟩ := e.test b t (narrow b (by omega) h)
  refine ⟨l.add m,(norm_add_le _ _).trans ?_⟩
  have q : 0 < r := by linarith
  rw [pow_succ]
  linarith [powers b (Nat.le_add_right d.k e.k),powers b (Nat.le_add_left e.k d.k),
    mul_le_mul_of_nonneg_left b (show 0 ≤ r^(d.k+e.k) by positivity)]

@[expose] public def neg : Bound (fun z ↦ -f z) := by
  refine ⟨d.k,d.pos,?_⟩
  intro r x z b t h
  obtain ⟨l,u⟩ := d.test b t h
  exact ⟨l.neg,by rw [norm_neg]; exact u⟩

@[expose] public def sub : Bound (fun z ↦ f z - g z) := d.add e.neg

@[expose] public def mul : Bound (fun z ↦ f z * g z) := by
  refine ⟨d.k+e.k,by have := d.pos; omega,?_⟩
  intro r x z b t h
  obtain ⟨l,u⟩ := d.test b t (narrow b (by omega) h)
  obtain ⟨m,v⟩ := e.test b t (narrow b (by omega) h)
  refine ⟨l.mul m,?_⟩
  rw [norm_mul,pow_add]
  exact mul_le_mul u v (norm_nonneg _) ((norm_nonneg _).trans u)

@[expose] public def div (a : ℂ) : Bound (fun z ↦ f z/a) :=
  by simp only [div_eq_mul_inv]; exact d.mul (constant _)

@[expose] public def pow (n : ℕ) : Bound (fun z ↦ f z ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact constant _
  | succ n ih => simp only [pow_succ]; exact ih.mul d

@[expose] public def exp (p : ∀ t : ℝ, (f t).re ≤ 0) :
    Bound (fun z ↦ Complex.exp (f z)) := by
  refine ⟨2*d.k+1+0,by omega,?_⟩
  intro r x z b t h
  have u := d.test b t (narrow b (by omega) h)
  refine ⟨u.1.cexp,?_⟩
  have w := d.close b t (n:=0) h
  rw [pow_zero,mul_one,dist_eq_norm] at w
  have a := Complex.re_le_norm (f z - f (x:ℂ))
  rw [Complex.sub_re] at a
  rw [Complex.norm_exp]
  apply (Real.exp_le_exp.mpr (show (f z).re ≤ 1 by linarith [p x])).trans
  have l := powers b (show 2 ≤ 2*d.k+1+0 by have := d.pos; omega)
  nlinarith [Real.exp_one_lt_d9]

@[expose] public def sin (p : ∀ t : ℝ, (f t).im = 0) :
    Bound (fun z ↦ Complex.sin (f z)) := by
  have l := (d.mul (constant I)).exp (by intro t; simp [p t])
  have m := (d.neg.mul (constant I)).exp (by intro t; simp [p t])
  have a := ((m.sub l).mul (constant I)).div 2
  simpa only [Complex.sin,neg_mul] using a

end Bound

end
end MandelbrotArea.AnalyticSum
