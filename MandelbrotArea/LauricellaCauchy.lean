module

public import MandelbrotArea.LauricellaContour
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.TaylorSeries
public import Ray.Analytic.ConjConj

/-!
# Cauchy's formula paired with a reflected Taylor series
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

variable {H B : ℂ → ℂ → ℂ → ℂ} {C : ι → ℂ → ℂ}

open Metric
open scoped ComplexConjugate
variable {r : ℝ}

@[expose] public def taylor (f : ℂ → ℂ) (n : ℕ) := iteratedDeriv n f 0 / n.factorial

@[expose] public def energy (f : ℂ → ℂ) (n : ℕ) : ℝ := π * n * ‖taylor f n‖^2

@[expose] public def kernel (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  conj (taylor f n) * ((z⁻¹)^n * deriv f z)

public lemma kernel_sum (p : DifferentiableOn ℂ f (ball 0 1)) (u : 1 < ‖z‖) :
    HasSum (fun n ↦ kernel f n z) (integrand f z) := by
  have q : conj z⁻¹ ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,Complex.norm_conj,norm_inv]
    exact inv_lt_one_of_one_lt₀ u
  have h := Complex.hasSum_taylorSeries_on_ball p q
  rw [integrand,reflect,mul_comm]
  apply ((Complex.hasSum_conj'.mpr h).mul_right _).congr_fun
  intro n
  simp only [kernel,taylor,sub_zero,smul_eq_mul,map_mul,map_pow,starRingEnd_self_apply,div_eq_mul_inv]
  ring

public lemma moment_zero (hr : 0 < r) (p : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    (∮ z in C(0,r), deriv f z) = 0 :=
  circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f:=f) hr.le
    (fun z h ↦ (p z (sphere_subset_closedBall h)).differentiableAt.hasDerivAt.hasDerivWithinAt)

public lemma moment_succ (hr : 0 < r) (p : AnalyticOnNhd ℂ f (closedBall 0 r))
    (n : ℕ) :
    (∮ z in C(0,r), (z⁻¹)^(n+1) * deriv f z) =
      (2*π*Complex.I) * ((n+1:ℂ)*taylor f (n+1)) := by
  have u := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hr n
    (show DifferentiableOn ℂ (deriv f) (closedBall 0 r) from
      fun z e ↦ (p z e).deriv.differentiableAt.differentiableWithinAt)
  simp only [sub_zero,one_div,← inv_pow,smul_eq_mul] at u
  rw [u,taylor,iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  have v : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have d : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp

public lemma moment_eq (hr : 0 < r) (p : AnalyticOnNhd ℂ f (closedBall 0 r))
    (n : ℕ) :
    (∮ z in C(0,r), kernel f n z) = 2 * Complex.I * (energy f n : ℂ) := by
  unfold kernel
  rw [circleIntegral.integral_const_mul]
  cases n with
  | zero =>
    simp only [energy,Nat.cast_zero,mul_zero,zero_mul,pow_zero,one_mul,
      moment_zero hr p,Complex.ofReal_zero]
  | succ n =>
    rw [moment_succ hr p,energy]
    push_cast
    rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    ring

end
end MandelbrotArea.Lauricella
