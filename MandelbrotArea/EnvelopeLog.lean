module

public import MandelbrotArea.EnvelopeRing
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
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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
# Logarithms and square roots in the right half-plane

A reciprocal polynomial lower bound on the real axis keeps the
function in the right half-plane throughout a smaller disk.
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g h : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

@[expose] public def Away (f : ℂ → ℂ) (n : ℕ) :=
  ∀ {r x : ℝ}, 2 ≤ r → |x| ≤ r → 1 ≤ (f (x:ℂ)).re*r^n

public lemma log_bound (b : 2 ≤ a) (v : ‖z‖ ≤ a) (l : 1 ≤ ‖z‖*a) :
    ‖Complex.log z‖ ≤ 4*a := by
  have p : 0 < ‖z‖ := pos_of_mul_pos_left (by linarith : 0 < ‖z‖*a) (by linarith)
  have h : ‖z‖⁻¹ ≤ a := (inv_le_iff_one_le_mul₀ p).mpr (by rw [mul_comm]; exact l)
  have m := (Real.log_le_self (inv_nonneg.mpr p.le)).trans h
  rw [Real.log_inv] at m
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re,Complex.log_im]
  have x : |Real.log ‖z‖| ≤ a := abs_le.mpr
    ⟨by linarith,(Real.log_le_self p.le).trans v⟩
  have y : |z.arg| ≤ π := abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
  linarith [Real.pi_lt_four]

namespace Bound
variable (d : Bound f)

public theorem away (b : 2 ≤ r) (t : |x| ≤ r) (l : Away f n)
    (h : dist z (x:ℂ)*r^(2*d.k+1+(n+1)) < 1) :
    f z ∈ Complex.slitPlane ∧ 1 ≤ ‖f z‖*r^(n+1) := by
  have p : 0 < r := by linarith
  have e := d.close b t h
  rw [dist_comm,dist_eq_norm] at e
  have a := mul_le_mul_of_nonneg_right (Complex.re_le_norm (f (x:ℂ)-f z))
    (show 0 ≤ r^(n+1) by positivity)
  rw [Complex.sub_re] at a
  have j : 1 ≤ (f z).re*r^(n+1) := by
    have v := mul_le_mul_of_nonneg_right (l b t) p.le
    rw [pow_succ] at *
    linarith
  have q := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one j) (by positivity)
  exact ⟨Or.inl q,j.trans (mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (by positivity))⟩

@[expose] public def onRight (a : Away f n)
    (l : ∀ z ∈ Complex.slitPlane, DifferentiableAt ℂ g z)
    (v : ∀ {z : ℂ} {b : ℝ}, 2 ≤ b → ‖z‖ ≤ b → 1 ≤ ‖z‖*b → ‖g z‖ ≤ 4*b) :
    Bound (fun z ↦ g (f z)) := by
  let m := 2*d.k+1+(n+1)
  refine ⟨m+2,by omega,?_⟩
  intro r x z b t h
  have p : 0 < r := by linarith
  have c := narrow b (Nat.le_add_right m 2) h
  obtain ⟨u,y⟩ := d.test b t (narrow b (by unfold m; omega) c)
  obtain ⟨j,o⟩ := d.away b t a c
  have a : ‖f z‖ ≤ r^m := y.trans (powers b (by unfold m; omega))
  have e := o.trans (mul_le_mul_of_nonneg_left (powers b
    (by unfold m; omega : n+1 ≤ m)) (norm_nonneg _))
  refine ⟨(l _ j).comp z u,(v (two b (by unfold m; omega)) a e).trans ?_⟩
  rw [pow_add r m 2,mul_comm 4]
  exact mul_le_mul_of_nonneg_left (show 4 ≤ r^2 by nlinarith) (show 0 ≤ r^m by positivity)

@[expose] public def log (a : Away f n) : Bound (fun z ↦ Complex.log (f z)) :=
  d.onRight a (fun _ v ↦ Complex.differentiableAt_log v) (fun b u l ↦ log_bound b u l)

@[expose] public def root (a : Away f n) : Bound (fun z ↦ f z ^ ((1/2:ℝ):ℂ)) := by
  apply d.onRight (g:=fun z ↦ z ^ ((1/2:ℝ):ℂ)) a
  · exact fun z v ↦ (show DifferentiableAt ℂ (fun w : ℂ ↦ w) z from differentiableAt_id).cpow_const v
  intro z b e u l
  rw [Complex.norm_cpow_real,← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)

end Bound

end
end MandelbrotArea.AnalyticSum
