module

public import MandelbrotArea.RecoverInverse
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
Getting the nth exterior coefficient from ordinary residues at rows up to N with 2^N > n+1
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

variable {A B : Data} {x y : ℕ → ℂ}


@[expose] public def evaluate (A : Data) (N : ℕ) (t : ℂ) (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (N+1), t^j * inverseTable A j m

public lemma evaluate_eq (N : ℕ) (t : ℂ) :
    evaluate residue N t = coeff (atInfinity N t) := by
  funext m
  have e : atInfinity N t = fun z ↦ ∑ j ∈ Finset.range (N+1), t^j * original j z := rfl
  rw [e,finite_coeff _ (fun j z ↦ t^j * original j z)
    (fun _ _ ↦ analyticAt_const.fun_mul (original_at _)),evaluate]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [inverse_eq,Reversion.scale (original_at _)]

/-- Coefficient equation r * y = x with unit constant coefficient of y. -/
@[expose] public def divide (x y : ℕ → ℂ) (m : ℕ) : ℂ :=
  x m - ∑ i ∈ Finset.range m, if _ : i < m then divide x y i * y (m-i) else 0
termination_by m

public lemma divide_step (x y : ℕ → ℂ) (m : ℕ) :
    divide x y m = x m - ∑ i ∈ Finset.range m, divide x y i * y (m-i) := by
  rw [divide]
  apply congrArg (x m - ·)
  exact Finset.sum_congr rfl fun i l ↦ by rw [dite_eq_left (Finset.mem_range.mp l)]

public lemma divide_eq (a : AnalyticAt ℂ f 0) (p : AnalyticAt ℂ g 0) (b : g 0 = 1)
    (e : (fun z ↦ f z * g z) =ᶠ[𝓝 0] h) : divide (coeff h) (coeff g) = coeff f := by
  funext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [divide_step,← coeff_congr e,coeff_mul a p,Finset.sum_range_succ,Nat.sub_self,
      Reversion.zero,b,mul_one,add_comm,sub_eq_iff_eq_add]
    apply congrArg (coeff f m + ·)
    exact Finset.sum_congr rfl fun i l ↦ by rw [ih i (Finset.mem_range.mp l)]

@[expose] public def logarithm (A : Data) (N : ℕ) :=
  divide (fun m ↦ evaluate A N 2 m - evaluate A N 1 m) (evaluate A N 2)

public theorem logarithm_eq (N : ℕ) : logarithm residue N = coeff (slope N) := by
  have a := atInfinity_analytic N 1
  have b := atInfinity_analytic N 2
  have p := atInfinity_zero N 2
  have u : (fun m ↦ coeff (atInfinity N 2) m - coeff (atInfinity N 1) m) =
      coeff (fun z ↦ atInfinity N 2 z - atInfinity N 1 z) := by
    funext m
    rw [coeff,coeff,coeff,iteratedDeriv_fun_sub b.contDiffAt a.contDiffAt,sub_div]
  rw [logarithm,evaluate_eq,evaluate_eq,u]
  apply divide_eq (slope_analytic _) b p
  filter_upwards [b.continuousAt.eventually_ne (show atInfinity N 2 0 ≠ 0 by simp [p])]
    with z l
  rw [slope,sub_mul,one_mul,div_mul_cancel₀ _ l]

@[expose] public def read (A : Data) (N n : ℕ) : ℂ :=
  integrateExp (logarithm A N) n (n+1)

public theorem exterior {N : ℕ} (l : n+1 < 2^N) :
    read residue N n = -(n:ℂ) * b n := by
  rw [read,logarithm_eq,read_exterior l]

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
