module

public import MandelbrotArea.RimArea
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Summing the squared costs in the lifting disk
-/

open Set Filter Function Metric
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Univalent.Punctured
noncomputable section

open Periods.Renorm
variable {f g F : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ} {E : Set ℂ}

variable {I : Finset ℕ} {X V : ℕ → ℂ}

@[expose] public def loss (v : ℂ) := (1-‖v‖)^2

public theorem Spaced.sum (h : Spaced I X) (p : 0 ≤ b) (u : b ≤ 1/4)
    (l : ∀ i ∈ I, ‖V i‖ < 1)
    (t : ∀ i ∈ I, 1-‖V i‖ ≤ b^2)
    (k : ∀ i ∈ I, (1-‖V i‖)/128 ≤ 1-‖X i‖) :
    ∑ i ∈ I, loss (V i) ≤ 10^23*b := by
  let J := I.filter (fun i ↦ 1-‖X i‖ ≤ b)
  have j : J ⊆ I := Finset.filter_subset _ _
  have a := (h.restrict j).rim p u (fun _ e ↦ (Finset.mem_filter.mp e).2)
  have d : ∑ i ∈ J, loss (V i) ≤ (128*10^9:ℝ)^2*(4*b) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left a (sq_nonneg (128*10^9:ℝ)))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i e
    rw [← mul_pow,loss,width]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (l i (j e)).le) (by linarith only [k i (j e)]) _
  have y : ∑ i ∈ I \ J, loss (V i) ≤ (10^9*b)^2 := by
    have z := (h.restrict (Finset.sdiff_subset : I \ J ⊆ I)).mass
    apply le_trans _ ((mul_le_mul_of_nonneg_left z (sq_nonneg (10^9*b))).trans
      (mul_one _).le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i e
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp e
    have q : b < 1-‖X i‖ := lt_of_not_ge (fun s ↦ n (Finset.mem_filter.mpr ⟨m,s⟩))
    rw [← mul_pow,loss,width]
    apply pow_le_pow_left₀ (sub_nonneg.mpr (l i m).le) ((t i m).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left q.le p]
  rw [← Finset.sum_sdiff j]
  linarith only [p,d,y,mul_le_mul_of_nonneg_left u p]

end
end MandelbrotArea.Univalent.Punctured
