module

public import MandelbrotArea.CubicSeries
public import MandelbrotArea.CubicOrbit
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The inverse derivative series on the open unit disk

Convergence follows from the two earlier visits bound. The critical
value is in the closure of the escaping set, so the scaled transfer
theorem excludes zeros throughout the disk.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm
variable {t u : ℂ} {r R B : ℝ}

public lemma determinant_terms (h : InfiniteReturns c) (p : ‖t‖ < 1) :
    Summable (weightedTerm c t) :=
  cubic_sum (b:=fun n ↦ (dyn c n)⁻¹) (Visits.cubic_return h) p

public theorem determinant_analytic (h : InfiniteReturns c) :
    AnalyticOnNhd ℂ (determinant c) (ball 0 1) := fun _ w ↦
  sum_analytic (b:=fun n ↦ (dyn c n)⁻¹) (fun _ ↦ determinant_terms h) (mem_ball_zero_iff.mp w)

public theorem determinant_coeff (h : InfiniteReturns c) (n : ℕ) :
    coeff (determinant c) n = (dyn c n)⁻¹ :=
  sum_coeff (b:=fun n ↦ (dyn c n)⁻¹) (fun _ ↦ determinant_terms h) n

public lemma determinant_zero (c : ℂ) : determinant c 0 = 1 := by
  rw [determinant,tsum_eq_single 0]
  · simp [weightedTerm,dyn,orbit]
  intro j u
  rw [weightedTerm,zero_pow u,zero_mul]

public lemma escaping_near (h : InfiniteReturns c) : c ∈ closure {p | Esc c p} := by
  by_contra b
  have b : c ∈ interior {p | Esc c p}ᶜ := by rw [interior_compl]; exact b
  apply (Contraction.value_boundary h).2
  refine interior_mono ?_ b
  intro x u
  exact Tip.bounded_of (B:=3) h.exceptional_mem.1
    (fun i ↦ le_of_not_ge fun l ↦ u ⟨i,l⟩)

public theorem determinant_ne (h : InfiniteReturns c) (p : ‖t‖ < 1) :
    determinant c t ≠ 0 :=
  scaled_nonzero h.exceptional_mem.1 h.nonzero (escaping_near h) p.le (determinant_terms h p)

public lemma determinant_log (h : InfiniteReturns c) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 1) ∧ g 0 = 0 ∧
      ∀ z ∈ ball (0:ℂ) 1, determinant c z = Complex.exp (g z) := by
  simpa only [determinant_zero,Complex.log_one] using
    (determinant_analytic h).exists_log (fun _ w ↦ determinant_ne h (mem_ball_zero_iff.mp w))

end
end MandelbrotArea.Periods.Susceptibility
