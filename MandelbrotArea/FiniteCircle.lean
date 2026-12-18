module

public import MandelbrotArea.CubicSeries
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.OfScalars
import Ray.Analytic.Log
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Discrete Parseval for Taylor polynomials

Sampling a polynomial of degree less than n on n equally spaced
points recovers the sum of the squares of its coefficients.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


variable {t u : ℂ} {r R B : ℝ}

open scoped ComplexConjugate

public lemma root_square (p : IsPrimitiveRoot z n) (d : i < n) (e : m < n) :
    (∑ k ∈ Finset.range n, (z^i * conj (z^m))^k) =
      if i = m then (n:ℂ) else 0 := by
  have v : z^m * conj (z^m) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,p.norm'_eq_one (by omega)]
    simp
  split_ifs with h
  · rw [h,v]
    simp
  have w : z^i * conj (z^m) ≠ 1 := by
    intro y
    exact h (p.pow_inj d e (mul_right_cancel₀
      (right_ne_zero_of_mul (show z^m * conj (z^m) ≠ 0 by rw [v]; norm_num)) (y.trans v.symm)))
  rw [geom_sum_eq w,mul_pow,← map_pow,pow_right_comm z i n,pow_right_comm z m n,p.pow_eq_one]
  simp

public theorem parseval (p : IsPrimitiveRoot z n) (u : ℕ → ℂ) :
    (∑ k ∈ Finset.range n, ‖∑ i ∈ Finset.range n, u i * (z^k)^i‖^2) =
      n * ∑ i ∈ Finset.range n, ‖u i‖^2 := by
  suffices (∑ k ∈ Finset.range n,
      (∑ i ∈ Finset.range n, u i * (z^k)^i) * conj (∑ i ∈ Finset.range n, u i * (z^k)^i)) =
      (n:ℂ) * ∑ i ∈ Finset.range n, u i * conj (u i) by
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq] at this
    exact_mod_cast this
  let F := fun i j k : ℕ ↦ u i * conj (u j) * (z^i * conj (z^j))^k
  have a (k : ℕ) :
      (∑ i ∈ Finset.range n, u i * (z^k)^i) * conj (∑ i ∈ Finset.range n, u i * (z^k)^i) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j k := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_right_comm z k i,pow_right_comm z k j]
    simp only [F,map_mul,map_pow,mul_pow]
    ring
  simp_rw [a]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i w
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem i w]
  · unfold F
    rw [← Finset.mul_sum,root_square p (Finset.mem_range.mp w) (Finset.mem_range.mp w),
      ite_eq_left rfl,mul_comm]
  intro j v h
  unfold F
  rw [← Finset.mul_sum,root_square p (Finset.mem_range.mp w) (Finset.mem_range.mp v),
    ite_eq_right h.symm,mul_zero]

public lemma polynomial_energy (h : 0 < n) (u : ℕ → ℂ)
    (b : ∀ w : ℂ, ‖w‖ = 1 → ‖∑ i ∈ Finset.range n, u i * w^i‖ ≤ B) :
    (∑ i ∈ Finset.range n, ‖u i‖^2) ≤ B^2 := by
  have p := Complex.isPrimitiveRoot_exp n h.ne'
  apply le_of_mul_le_mul_left _ (by exact_mod_cast h : 0 < (n:ℝ))
  rw [← parseval p]
  have d := Finset.sum_le_sum (s:=Finset.range n) fun k _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (b (Complex.exp (2 * ↑π * Complex.I / ↑n)^k)
      (by rw [norm_pow,p.norm'_eq_one h.ne',one_pow])) 2
  rwa [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at d

end
end MandelbrotArea.Periods.Susceptibility
