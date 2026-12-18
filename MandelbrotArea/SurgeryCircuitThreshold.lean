module

public import MandelbrotArea.SurgeryCircuitCoverage
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A polynomial sublevel threshold depending only on local degree
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Cluster
open scoped Classical
variable {H : ↑components} {I W₀ : Finset (↑components)}

@[expose] public def threshold (C : ℝ) (m n : ℕ) :=
  (12*scale m n)^m * (2*C)

@[expose] public def premium (C : ℝ) (m : ℕ) :=
  threshold C m 0 * Real.exp m

public lemma threshold_one (a : 1 ≤ C) (m n : ℕ) :
    1 ≤ threshold C m n :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀
    (one_le_mul_of_one_le_of_one_le (by norm_num) (scale_one m n)))
    (one_le_mul_of_one_le_of_one_le (by norm_num) a)

public lemma premium_one (a : 1 ≤ C) (m : ℕ) : 1 ≤ premium C m :=
  one_le_mul_of_one_le_of_one_le (threshold_one a m 0) (Real.one_le_exp (by positivity))

public lemma threshold_lt (a : 1 ≤ C) (l : Low c C n) (m : ℕ) :
    (12*scale m n)^m * ‖dyn c n‖ < threshold C m n := by
  have p := one_pos.trans_le (scale_one m n)
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact l.bounded.trans_lt (by linarith only [a])

public lemma threshold_budget (a : 1 ≤ C) (m n : ℕ) :
    budget n (threshold C m n) ≤ (170+Real.log (2*premium C m))*Real.sqrt (n+1) := by
  have q : 1 ≤ Real.sqrt (n+1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n+1 by simp)
  have h := threshold_one a m 0
  have e := Real.log_nonneg (show 1 ≤ 2*threshold C m 0 by linarith only [h])
  have k := one_pos.trans_le h
  have p := one_pos.trans_le q
  have w : 2*threshold C m n = 2*threshold C m 0 * Real.sqrt (n+1)^m := by
    simp only [threshold,scale,Nat.cast_zero,zero_add,Real.sqrt_one,mul_one]
    rw [← mul_assoc (12:ℝ) _ (Real.sqrt (n+1)),mul_pow _ (Real.sqrt (n+1))]
    ring
  rw [budget,w,Real.log_mul (by positivity) (by positivity),Real.log_pow,premium,
    ← mul_assoc (2:ℝ) (threshold C m 0),Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp]
  linarith only [le_mul_of_one_le_right e q,
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos p) (Nat.cast_nonneg (α:=ℝ) m),
    Nat.cast_nonneg (α:=ℝ) m]

end Circuit

end
end MandelbrotArea.Periods.Surgery
