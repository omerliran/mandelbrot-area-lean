module

public import MandelbrotArea.VisitScale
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Subpolynomial loss for a common record

The lower bound for the derivative and the lower bound after the next
step apply together. The loss depends only on the observation time.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Real

@[expose] public def penalty (n : ℕ) : ℝ :=
  Real.exp (Real.sqrt (2*Real.log ((n:ℝ)+1)*Real.log 10))

public theorem optimize (n : ℕ) : ∃ m, n+1 ≤ span m ∧ (10:ℝ)^m ≤ 10*penalty n := by
  let b := log ((n:ℝ)+1)
  let a := log 10
  let y := √(2*b*a)
  have p : 0 < a := log_pos (by norm_num)
  have r : 0 ≤ b := log_nonneg (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
  have q : 0 ≤ y := sqrt_nonneg _
  let m := ⌈y/a⌉₊
  have h : y ≤ m*a := (div_le_iff₀ p).mp (Nat.le_ceil _)
  have w : 2*b ≤ m*((m:ℝ)+1)*a := by
    apply le_of_mul_le_mul_right _ p
    have d : y^2 = 2*b*a := sq_sqrt (by positivity)
    linarith only [d,pow_le_pow_left₀ q h 2,show 0 ≤ (m:ℝ)*a^2 by positivity]
  refine ⟨m,?_,?_⟩
  · suffices ((n:ℝ)+1)^2 ≤ (span m : ℝ)^2 by
      have k : ((n:ℝ)+1) ≤ (span m:ℝ) := le_of_sq_le_sq this (by positivity)
      exact_mod_cast k
    have d : (span m:ℝ)^2 = 10^(m*(m+1)) := by exact_mod_cast span_sq m
    rw [d,← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    exact w
  have t : (m:ℝ)*a < (y/a+1)*a := mul_lt_mul_of_pos_right
    (Nat.ceil_lt_add_one (div_nonneg q p.le)) p
  change (10:ℝ)^m ≤ 10*exp y
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,
    log_mul (by norm_num) (exp_pos _).ne',log_exp]
  change m*a ≤ a+y
  rw [add_mul,div_mul_cancel₀ _ p.ne'] at t
  linarith

public theorem common (h : InfiniteReturns c) (n : ℕ) :
    ∃ j ≤ n, (∀ i < j, ‖critical j c‖ < ‖critical i c‖) ∧
      ‖critical j c‖ < 20*penalty n*‖critical n c‖ ∧
      1 ≤ 320*penalty n*‖critical n c‖*‖dyn c j‖ ∧
      1 ≤ 160*penalty n*‖dyn c (j+1)‖ := by
  obtain ⟨m,d,t⟩ := optimize n
  obtain ⟨j,l,q,b,v,o⟩ := previous h d
  refine ⟨j,l,q,?_,?_,?_⟩
  · linarith only [b,mul_le_mul_of_nonneg_right t (norm_nonneg (critical n c))]
  · linarith only [v,mul_le_mul_of_nonneg_right t
      (mul_nonneg (norm_nonneg (critical n c)) (norm_nonneg (dyn c j)))]
  linarith only [o,mul_le_mul_of_nonneg_right t (norm_nonneg (dyn c (j+1)))]

end
end MandelbrotArea.Periods.Renorm.Visits
