module

public import MandelbrotArea.FrequentMeans
public import MandelbrotArea.TraceAssembly
public import MandelbrotArea.UniformReturn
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
The squared parameter traces have upper Cesàro mean at least one
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Contraction.Carve
variable {θ : ℝ}

public lemma convolve (n : ℕ) (c : ℂ) :
    n * (dyn c n)⁻¹ = ∑ j ∈ Finset.range n, trace (j+1) c * (dyn c (n-1-j))⁻¹ := by
  have z : trace 0 c = 0 := by rw [trace_rec]; simp
  have e : (∑ j ∈ Finset.range (n+1), trace j c * (dyn c (n-j))⁻¹) = n * (dyn c n)⁻¹ := by
    rw [Finset.sum_range_succ,Nat.sub_self,show dyn c 0 = 1 by rfl,inv_one,mul_one]
    exact (eq_add_of_sub_eq' (trace_rec n c).symm).symm
  rw [Finset.sum_range_succ',z,zero_mul,add_zero] at e
  rw [← e]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [show n-(j+1) = n-1-j by omega]

public theorem squared (n : ℕ) (c : ℂ) :
    (n:ℝ)^2 * ‖(dyn c n)⁻¹‖^2 ≤
      (∑ j ∈ Finset.range n, ‖trace (j+1) c‖^2) * ∑ j ∈ Finset.range n, ‖(dyn c j)⁻¹‖^2 := by
  have t := norm_sum_le (Finset.range n)
    (fun j ↦ trace (j+1) c * (dyn c (n-1-j))⁻¹)
  rw [← convolve,norm_mul,Complex.norm_natCast] at t
  simp only [norm_mul] at t
  have u := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun j ↦ ‖trace (j+1) c‖) (fun j ↦ ‖(dyn c (n-1-j))⁻¹‖)
  rw [Finset.sum_range_reflect (fun j ↦ ‖(dyn c j)⁻¹‖^2)] at u
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) t 2).trans u

public lemma recurrent (h : InfiniteReturns c) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop, ε ≤ ‖(dyn c n)⁻¹‖^2 := by
  obtain ⟨K,p,t⟩ := uniform_return
  refine ⟨(K⁻¹)^2,by positivity,frequently_atTop.mpr ?_⟩
  intro n
  obtain ⟨j,u,_,l⟩ := frequently_atTop.mp (t c h 1 one_pos) n
  refine ⟨j+1,by omega,?_⟩
  rw [norm_inv]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (norm_pos_iff.mpr (h.nonzero _)) l.le) 2

public theorem trace_means (h : InfiniteReturns c) (p : 0 < θ) (d : θ < 1) :
    ∃ᶠ n : ℕ in atTop, θ*n < ∑ j ∈ Finset.range n, ‖trace (j+1) c‖^2 := by
  obtain ⟨ε,e,x⟩ := recurrent h
  apply (Means.large p d e x).mono
  intro n t
  have l := squared n c
  have r : 0 < (n:ℝ) := by
    have : n ≠ 0 := by rintro rfl; simp at t
    positivity
  by_contra! k
  have y := l.trans (mul_le_mul_of_nonneg_right k (by positivity))
  linarith only [y,mul_lt_mul_of_pos_left t r]

public lemma avoids (h : InfiniteReturns c) (n : ℕ) : c ∉ candidates n := by
  rintro v
  obtain ⟨j,_,a⟩ := candidate_iff.mp v
  exact h.no_center j a

public theorem cauchy_means (h : InfiniteReturns c) (p : 0 < θ) (d : θ < 1) :
    ∃ᶠ n : ℕ in atTop, θ*n <
      ∑ j ∈ Finset.range n, ‖∑ a ∈ roots j, kernel j a (fun z ↦ (c-z)⁻¹)‖^2 := by
  simpa only [fun j ↦ cauchy_trace (n:=j) (avoids h _)] using trace_means h p d

end
end MandelbrotArea.Periods.Susceptibility
