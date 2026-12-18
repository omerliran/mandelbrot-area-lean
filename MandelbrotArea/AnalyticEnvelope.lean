module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Analytic control on polynomially thin neighborhoods

The activity at a real point x of size at most R is controlled in a
complex disk of radius R^(-k). The exponent is part of the data, so it
can be propagated through finite elementary expressions.
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g h : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

public structure Bound (f : ℂ → ℂ) where
  k : ℕ
  pos : 0 < k
  test : ∀ {r x : ℝ} {z : ℂ}, 2 ≤ r → |x| ≤ r → dist z (x:ℂ)*r^k < 1 →
    DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ r^k

public lemma powers (p : 2 ≤ r) (h : n ≤ m) : r^n ≤ r^m :=
  pow_le_pow_right₀ (by linarith) h

public lemma two (p : 2 ≤ r) (h : 0 < n) : 2 ≤ r^n := p.trans
  (by simpa only [pow_one] using powers p (show 1 ≤ n from h))

public lemma narrow (p : 2 ≤ r) (h : n ≤ m) (a : dist z (x:ℂ)*r^m < 1) :
    dist z (x:ℂ)*r^n < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (powers p h) dist_nonneg) a

namespace Bound

variable (d : Bound f)

public lemma base (b : 2 ≤ r) (t : |x| ≤ r) : ‖f (x:ℂ)‖ ≤ r^d.k :=
  (d.test b t (by simp : dist (x:ℂ) (x:ℂ)*r^d.k < 1)).2

public lemma variation (b : 2 ≤ r) (t : |x| ≤ r) (h : dist z (x:ℂ)*r^d.k < 1) :
    dist (f z) (f (x:ℂ)) ≤ 2*(r^d.k)^2 * dist z (x:ℂ) := by
  have a : 0 < r^d.k := by linarith [two b d.pos]
  have v (w : ℂ) (m : w ∈ ball (x:ℂ) (1/r^d.k)) :=
    d.test b t ((lt_div_iff₀ a).mp (mem_ball.mp m))
  have u : MapsTo f (ball (x:ℂ) (1/r^d.k)) (closedBall (f (x:ℂ)) (2*r^d.k)) := by
    intro w m
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [(v w m).2,d.base b t])
  have e := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun _ m ↦ (v _ m).1.differentiableWithinAt) u (mem_ball.mpr ((lt_div_iff₀ a).mpr h))
  exact e.trans_eq (by rw [div_div_eq_mul_div,div_one]; ring)

public lemma close (b : 2 ≤ r) (t : |x| ≤ r)
    (h : dist z (x:ℂ)*r^(2*d.k+1+n) < 1) :
    dist (f z) (f (x:ℂ))*r^n < 1 := by
  have p : 0 < r := by linarith
  have a := mul_le_mul_of_nonneg_right (d.variation b t (narrow b (by omega) h))
    (show 0 ≤ r^n by positivity)
  rw [pow_add,pow_add,pow_one,mul_comm 2 d.k,pow_mul] at h
  linarith only [a,h,mul_le_mul_of_nonneg_right b
    (show 0 ≤ (r^d.k)^2 * dist z (x:ℂ)*r^n by positivity)]

@[expose] public def constant (a : ℂ) : Bound (fun _ ↦ a) := by
  let k := ⌈‖a‖⌉₊+1
  refine ⟨k,by unfold k; omega,fun {r x z} b _ _ ↦ ⟨differentiableAt_const _,?_⟩⟩
  have q : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  exact (Nat.le_ceil _).trans ((show (⌈‖a‖⌉₊:ℝ) ≤ k by unfold k; push_cast; linarith).trans
    (q.trans (pow_le_pow_left₀ (by norm_num) b _)))

@[expose] public def identity : Bound (fun z ↦ z) := by
  refine ⟨2,by decide,fun {r x z} b t h ↦ ⟨differentiableAt_id,?_⟩⟩
  have q := narrow b (by decide : 0 ≤ 2) h
  rw [pow_zero,mul_one,dist_eq_norm] at q
  have w := norm_add_le (z-(x:ℂ)) (x:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at w
  nlinarith

end Bound

end
end MandelbrotArea.AnalyticSum
