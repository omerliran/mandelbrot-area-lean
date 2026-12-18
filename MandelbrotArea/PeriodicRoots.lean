module

public import MandelbrotArea.LevelExpansion
public import MandelbrotArea.TraceMeans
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
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The Cauchy transform of the fixed points of an iterate

All roots are simple under strict repulsion. The starting variable here
is dynamical, with c kept fixed.
-/

open Set Filter Function Metric Polynomial
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm

public lemma repelling (s : InfiniteReturns c) : Repelling c := by
  intro i p x e
  rw [(state _ _ _).1] at e
  exact Envelope.all_repelling s p e

public lemma iterate_eval (c z : ℂ) (n : ℕ) :
    (iteratePoly c n).eval z = (quad c)^[n] z := by
  induction n with
  | zero => simp [iteratePoly]
  | succ n ih =>
    rw [iteratePoly,eval_add,eval_pow,eval_C,ih,iterate_succ_apply',quad]

public lemma period_value (c z : ℂ) (n : ℕ) :
    (periodPoly c n).eval z = (quad c)^[n] z - z := by
  rw [periodPoly,eval_sub,eval_X,iterate_eval]

public lemma period_derivative (c z : ℂ) (n : ℕ) :
    (periodPoly c n).derivative.eval z = mulAt c z n - 1 := by
  have d := (periodPoly c n).hasDerivAt z
  simp_rw [period_value] at d
  exact d.unique ((state c z n).2.sub (hasDerivAt_id' z))

@[expose] public def fixed (c : ℂ) (n : ℕ) : Finset ℂ :=
  (periodPoly c n).roots.toFinset

public lemma fixed_iff (p : 0 < n) : z ∈ fixed c n ↔ (quad c)^[n] z = z := by
  rw [fixed,Multiset.mem_toFinset,mem_roots (monic_period _ p).ne_zero,
    IsRoot.def,period_value,sub_eq_zero]

public lemma repels (s : Repelling c) (p : 0 < n) (h : z ∈ fixed c n) :
    1 < ‖mulAt c z n‖ :=
  s _ p z ((state c z n).1.trans ((fixed_iff p).mp h))

public lemma simple_period (s : Repelling c) (p : 0 < n) :
    (periodPoly c n).roots.Nodup := by
  apply nodup_roots
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro z
  simp only [coe_aeval_eq_eval,period_value,period_derivative,ne_eq,sub_eq_zero]
  refine or_iff_not_imp_left.mpr fun d e ↦ ?_
  have l := repels (z:=z) s p ((fixed_iff p).mpr (not_not.mp d))
  rw [e,norm_one] at l
  exact lt_irrefl _ l

public theorem fixed_kernel (s : Repelling c) (p : 0 < n) (b : z ∉ fixed c n) :
    (∑ w ∈ fixed c n, (w-z)⁻¹) = (1-mulAt c z n) / ((quad c)^[n] z - z) := by
  have u : (periodPoly c n).eval z ≠ 0 := by
    rw [period_value,Ne,sub_eq_zero]
    exact mt (fixed_iff p).mpr b
  have t := (IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero u
  rw [period_derivative,period_value] at t
  rw [← neg_sub,neg_div,t]
  unfold fixed Finset.sum
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (simple_period s p)]
  simp only [one_div,← Multiset.sum_map_neg]
  congr 1
  apply Multiset.map_congr rfl
  intro w _
  rw [← inv_neg,neg_sub]

end
end MandelbrotArea.Periods.Susceptibility
