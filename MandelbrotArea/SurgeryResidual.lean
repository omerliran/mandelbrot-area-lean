module

public import MandelbrotArea.SurgeryReadout
import Mathlib.Analysis.Calculus.Deriv.Polynomial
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
# Finite arithmetic bounds for complete tail regions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Detector

open Polynomial

variable {P Q : ℂ[X]} {b : ℕ}

/-- A computable upper bound on a closed unit disk. -/
@[expose] public def size (P : ℂ[X]) :=
  ∑ i ∈ Finset.range (P.natDegree+1), ‖P.coeff i‖

public lemma size_nonneg (P : ℂ[X]) : 0 ≤ size P := by unfold size; positivity

public lemma eval_le (P : ℂ[X]) (u : ‖z‖ ≤ 1) : ‖P.eval z‖ ≤ size P := by
  rw [eval_eq_sum_range]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) u)

public lemma prod_error (u : ‖x‖ ≤ C) (v : ‖z‖ ≤ B)
    (s : ‖y-x‖ ≤ R) (t : ‖w-z‖ ≤ r) :
    ‖y*w-x*z‖ ≤ (C+R)*r+R*B := by
  have m : ‖y‖ ≤ C+R :=
    (norm_le_norm_sub_add y x).trans (by linarith only [s,u])
  rw [show y*w-x*z = y*(w-z) + (y-x)*z by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul m t (norm_nonneg _) ((norm_nonneg _).trans m))
    (mul_le_mul s v (norm_nonneg _) ((norm_nonneg _).trans s))

public lemma square_error (u : ‖x‖ ≤ C) (s : ‖y-x‖ ≤ R) :
    ‖y^2-x^2‖ ≤ (2*C+R)*R := by
  simpa only [sq,show (C+R)*R+R*C=(2*C+R)*R by ring] using prod_error u u s s

public lemma product_head (x : ℂ) (j k : ℕ) :
    product x j (k+1) = 2 * critical j x * product x (j+1) k := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    conv_lhs => rw [product,ih]
    conv_rhs => rw [product]
    rw [show j+1+k=j+(k+1) by omega]
    ring

public lemma tail_step (v : j < n) (x : ℂ) :
    tail n j x = 2 * critical j x * tail n (j+1) x := by
  rw [tail,tail,show n-j = n-(j+1)+1 by omega,product_head]

/-- Polynomial approximations to the critical orbit and the derivative
tails, with absolute error budgets. Their degrees can be chosen freely. -/
public structure Tape where
  orbit : ℕ → ℂ[X]
  tails : ℕ → ℂ[X]
  phaseError : ℕ → ℝ
  tailError : ℕ → ℝ

namespace Tape

variable (T : Tape)

@[expose] public def forward (P : ℂ[X]) (j : ℕ) :=
  size ((T.orbit j)^2+P-T.orbit (j+1)) +
    (2*size (T.orbit j)+T.phaseError j)*T.phaseError j

@[expose] public def backward (j : ℕ) :=
  size (2*T.orbit j*T.tails (j+1)-T.tails j) +
    2*((size (T.orbit j)+T.phaseError j)*T.tailError (j+1) +
      T.phaseError j*size (T.tails (j+1)))

public structure Correct (P : ℂ[X]) (n b : ℕ) : Prop where
  start : size (P-T.orbit 0) ≤ T.phaseError 0
  step : ∀ j < n, T.forward P j ≤ T.phaseError (j+1)
  last : size (1-T.tails n) ≤ T.tailError n
  back : ∀ j < n, T.backward j ≤ T.tailError j
  bound : ∀ j ≤ n, size (T.tails j) + T.tailError j ≤ (2:ℝ)^b

end Tape

end Detector

end
end MandelbrotArea.Periods.Surgery
