module

public import MandelbrotArea.RecoverRange
public import MandelbrotArea.ResidueCoverage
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
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Exterior and attracting energies from the same ordinary residues
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

variable {A B : Data} {x y : ℕ → ℂ}

open MeasureTheory

@[expose] public def depth (n : ℕ) : ℕ := Nat.log 2 (n+1) + 1

public lemma lt_depth (n : ℕ) : n+1 < 2^depth n := Nat.lt_pow_succ_log_self (by decide) _

@[expose] public def outer (A : Data) (n : ℕ) := ‖read A (depth n) n‖^2 / (n:ℝ)

public lemma outer_eq (n : ℕ) : outer residue n = weight n := by
  rw [outer,exterior (lt_depth _),norm_mul,norm_neg,Complex.norm_natCast,Complex.norm_ratCast,
    mul_pow,sq_abs,weight]
  rcases n.eq_zero_or_pos with rfl|p
  · simp
  have h : (n:ℝ) ≠ 0 := by positivity
  field_simp

public theorem exterior_sum : HasSum (outer residue) (F 1) := by
  rw [show outer residue = weight from funext outer_eq]
  simpa only [F,Damped.series,one_pow,mul_one] using weight_sum.hasSum

public theorem area : volume.real M = π * (1 - ∑' n, outer residue n) := by
  rw [exterior_sum.tsum_eq,area_endpoint]

@[expose] public def both (n : ℕ) := outer residue n + row n

public theorem deficit : volume.real exceptional = π * (1 - F 1 - ∑' n, row n) :=
  tendsto_nhds_unique gap_converges gap

public theorem total : HasSum both (1 - volume.real exceptional/π) := by
  have p := Real.pi_pos
  rw [deficit,mul_div_cancel_left₀ _ p.ne',
    show 1 - (1 - F 1 - ∑' n, row n) = F 1 + ∑' n, row n by ring]
  exact exterior_sum.add row_total.summable.hasSum

public theorem full_iff : volume exceptional = 0 ↔ ∑' n, both n = 1 := by
  rw [null_iff,← exterior_sum.tsum_eq,← exterior_sum.summable.tsum_add row_total.summable]
  rfl

public theorem radial :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      2 * (π:ℂ) * ((∑' n, outer residue n : ℝ) - (∑' n, both n : ℝ)) := by
  rw [unweighted,show both = fun n ↦ outer residue n + row n from rfl,
    exterior_sum.summable.tsum_add row_total.summable]
  push_cast
  ring

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
