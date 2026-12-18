module

public import MandelbrotArea.TraceMoments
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
The full Laurent jets at infinity from ordinary residues at finite centers
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

public abbrev Data := ℕ → ℂ → ℂ
variable {A B : Data} {x y : ℕ → ℂ}


@[expose] public def conv (x y : ℕ → ℂ) (m : ℕ) :=
  ∑ i ∈ Finset.range (m+1), x i * y (m-i)

@[expose] public def unit (m : ℕ) : ℂ := if m = 0 then 1 else 0

@[expose] public def power (x : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => unit
  | k+1 => conv (power x k) x

public lemma unit_coeff : unit = coeff (fun _ ↦ 1) := by
  ext m
  cases m <;> simp [coeff,unit,iteratedDeriv_const]

public lemma power_coeff (p : AnalyticAt ℂ f 0) (k : ℕ) :
    power (coeff f) k = coeff (fun z ↦ f z ^ k) := by
  induction k with
  | zero => simp [power,unit_coeff]
  | succ k ih =>
    funext m
    rw [power,ih]
    simp only [pow_succ,conv,coeff_mul (p.fun_pow _) p]

@[expose] public def jet (A : Data) (a : ↑centers) : ℕ → ℂ
  | 0 => a.val
  | k+1 => A (duration a * (k+1)) a.val / ((duration a * (k+1) : ℕ):ℂ)

public lemma jet_eq (a : ↑centers) : jet residue a = coeff (inverseBranch a).g := by
  funext k
  cases k with
  | zero => rw [jet,Reversion.zero,(inverseBranch a).center]
  | succ k =>
    have b : (((index a+1)*(k+1):ℕ):ℂ) ≠ 0 := by exact_mod_cast (show (index a+1)*(k+1) ≠ 0 by simp)
    rw [jet,cycle,center_residue,mul_div_cancel_left₀ _ b]
    rfl

/-- The degree m+1 entry uses only the first n+1 rows of A. -/
@[expose] public def moment (A : Data) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | _+1, 0 => 0
  | n+1, m+1 => (n+1:ℂ)/(m+1:ℂ) * ∑ a ∈ roots n,
      power (jet A a) (m+1) ((n+1)/duration a)

public theorem moment_eq (n : ℕ) : moment residue n = coeff (reflected n) := by
  funext m
  cases n with
  | zero =>
    have r : reflected 0 = fun _ ↦ 0 := funext reflected_base
    simp [r,moment,coeff]
  | succ n =>
    cases m with
    | zero => rw [moment,Reversion.zero,reflected_zero]
    | succ m =>
      rw [moment,trace_moments]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [jet_eq,power_coeff ((inverseBranch a).analytic _ (mem_ball_self one_pos))]

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
