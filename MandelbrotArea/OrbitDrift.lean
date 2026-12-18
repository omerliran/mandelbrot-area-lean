module

public import MandelbrotArea.OrbitSecants
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
Estimate the two derivative products together. The cost is a
signed sum, so a gain in one part of the orbit can pay for a loss
in another part.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a c z : ℂ} {i n q : ℕ} {s t : ℕ → ℂ} {K η : ℝ}

@[expose] public def drift (a c z : ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (‖critical i a‖ / ‖stateAt c z i‖ - 1)

lemma scalar (x y : ℂ) (p : y ≠ 0) :
    ‖2*x‖ * ‖x+y‖ ≤ Real.exp (3/2 * (‖x‖/‖y‖-1)) * ‖2*y‖^2 := by
  have v := norm_pos_iff.mpr p
  have u : ‖x‖ ≤ Real.exp (‖x‖/‖y‖-1) * ‖y‖ := by
    rw [← div_le_iff₀ v]
    linarith [Real.add_one_le_exp (‖x‖/‖y‖-1)]
  have j : ‖x+y‖ ≤ Real.exp ((‖x‖/‖y‖-1)/2) * (2*‖y‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [← div_le_iff₀ (by positivity)]
    have k := Real.add_one_le_exp ((‖x‖/‖y‖-1)/2)
    rw [add_div,div_mul_eq_div_div,div_mul_eq_div_div,div_right_comm ‖x‖,
      div_right_comm ‖y‖,div_self v.ne']
    linarith
  rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,
    show 3/2 * (‖x‖/‖y‖-1) = (‖x‖/‖y‖-1) + (‖x‖/‖y‖-1)/2 by ring,Real.exp_add]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))
    j (norm_nonneg _) (by positivity)).trans_eq (by ring)

public theorem drift_bound (a : ℂ) (k : ∀ i < n, stateAt c z i ≠ 0) :
    ‖gain (multiplierAt a a) n‖ * ‖gain (middle a c z) n‖ ≤
      Real.exp (3/2 * drift a c z n) * ‖gain (multiplierAt c z) n‖^2 := by
  induction n with
  | zero => simp [gain,drift]
  | succ n ih =>
    have h := scalar (critical n a) _ (k _ (Nat.lt_succ_self _))
    rw [gain,gain,gain,norm_mul,norm_mul,norm_mul,drift,Finset.sum_range_succ,mul_add,
      Real.exp_add,middle,multiplierAt,multiplierAt,show stateAt a a n = critical n a from
        (critical_eq _ _).symm,mul_mul_mul_comm]
    exact (mul_le_mul h (ih fun i hi ↦ k i (hi.trans (Nat.lt_succ_self _))) (by positivity)
      (by positivity)).trans_eq (by unfold drift; ring)

end
end MandelbrotArea.Rigidity
