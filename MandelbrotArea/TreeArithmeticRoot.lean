module

public import MandelbrotArea.TreeArithmeticPeak
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.AbsMax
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The projected inverse cannot vanish on a compatible large circle
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open Renorm

namespace Arithmetic

open scoped ComplexConjugate

variable {t : ℂ} {R : ℝ}

public lemma power_match (u : ‖t‖ = 1) (e : t^q = 1) (d : q ∣ n+m) :
    t^n = conj (t^m) := by
  have l : t^n * t^m = 1 := by
    rw [← pow_add]
    obtain ⟨a,h⟩ := d
    rw [h,pow_mul,e,one_pow]
  apply mul_right_cancel₀ (pow_ne_zero m (norm_ne_zero_iff.mp (u.trans_ne one_ne_zero)))
  rw [l,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,u]
  simp

public theorem Circle.project_nonzero (a : Circle c n R) (s : c ∉ M)
    (p : 0 < q) (u : ‖t‖ = 1) (e : t^q = 1) (d : q ∣ n+m) (hz : ‖z‖ = R) :
    projection c t q m z ≠ 0 := by
  let F := fun k : ℕ ↦ (conj (t^m))^k * (determinant c (t^k*z))⁻¹
  let A := weightedTerm c z n
  have v (k : ℕ) : ‖A*F k - 1‖ ≤ 2/5 := by
    have y : ‖t^k*z‖ = R := by rw [norm_mul,norm_pow,u,one_pow,one_mul,hz]
    have b : A * (conj (t^m))^k = weightedTerm c (t^k*z) n := by
      unfold A weightedTerm
      rw [← power_match u e d,mul_pow,pow_right_comm t k n]
      ring
    unfold F
    rw [← mul_assoc,b]
    exact a.reciprocal_bound s y
  intro r
  change ∑ k ∈ Finset.range q, F k = 0 at r
  have b := (norm_sum_le (Finset.range q) (fun k ↦ A*F k - 1)).trans
    (Finset.sum_le_sum (fun i _ ↦ v i))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,r,mul_zero,zero_sub,norm_neg,
    Finset.sum_const,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    Complex.norm_natCast,nsmul_eq_mul] at b
  linarith only [b,show 0 < (q:ℝ) from by exact_mod_cast p]

@[expose] public def cleared (c t : ℂ) (q m : ℕ) (z : ℂ) :=
  ∑ k ∈ Finset.range q, (conj (t^m))^k *
      ∏ i ∈ (Finset.range q).erase k, determinant c (t^i*z)

public lemma cleared_analytic (s : c ∉ M) (t : ℂ) (q m : ℕ) :
    AnalyticOnNhd ℂ (cleared c t q m) univ := by
  intro z _
  apply Finset.analyticAt_fun_sum
  intro k _
  refine analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ ?_)
  exact fun i _ ↦ (escape_entire s _).comp (analyticAt_const.fun_mul analyticAt_id)

public lemma cleared_eq (m : ℕ)
    (d : ∀ k ∈ Finset.range q, determinant c (t^k*z) ≠ 0) :
    cleared c t q m z =
      projection c t q m z * ∏ k ∈ Finset.range q, determinant c (t^k*z) := by
  rw [cleared,projection,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k l
  rw [← Finset.mul_prod_erase _ (fun i ↦ determinant c (t^i*z)) l,
    mul_assoc,inv_mul_cancel_left₀ (d k l)]

public theorem cleared_nonzero (s : c ∉ M) (p : 0 < q) (u : ‖t‖ = 1)
    (e : t^q = 1) (l : m < q) : ∃ z, cleared c t q m z ≠ 0 := by
  obtain ⟨N,y⟩ := eventually_atTop.mp (circles s)
  let n := N*q + (q-m)
  have k : N ≤ n := (Nat.le_mul_of_pos_right N p).trans (Nat.le_add_right _ _)
  have j : q ∣ n+m := by
    unfold n
    rw [Nat.add_assoc,Nat.sub_add_cancel l.le]
    exact dvd_add (dvd_mul_left q N) (dvd_refl q)
  obtain ⟨R,a⟩ := y n k
  have h : ‖(R:ℂ)‖ = R := by rw [Complex.norm_real,Real.norm_of_nonneg a.pos.le]
  have v : ∀ k ∈ Finset.range q, determinant c (t^k*R) ≠ 0 :=
    fun k _ ↦ a.value_ne s (by rw [norm_mul,norm_pow,u,one_pow,one_mul,h])
  refine ⟨R,?_⟩
  rw [cleared_eq _ v]
  exact mul_ne_zero (a.project_nonzero s p u e j h) (Finset.prod_ne_zero_iff.mpr v)

end Arithmetic

end
end MandelbrotArea.Periods.Susceptibility
