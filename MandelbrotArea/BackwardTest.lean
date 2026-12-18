module

public import MandelbrotArea.BackwardAllowance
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
A single explicit test on a backwards orbit. It involves only
the linearized orbit and norms, with no error sequence to be
guessed and no search in the parameter plane.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Backward

variable {a c z t : ℂ} {r R K : ℝ} {i n q : ℕ}
    {g f : ℂ → ℂ} {x v : ℕ → ℂ} {E : ℕ → ℝ}
variable {y b : ℝ}

@[expose] public def test (c : ℂ) (x v : ℕ → ℂ) (n : ℕ) :=
  ‖c - x 0‖ * ∑ i ∈ Finset.range n,
    (weight x i + 3*‖v i‖/‖1-v 0‖)^2 / (2 * weight x (i+1))

namespace Linear
variable (h : Linear c n x v)
include h

public theorem fit_of_total (p : 0 < r) (d : r*‖1-v 0‖ ≤ 2*‖c-x 0‖)
    (l : y ≤ r*‖1-v 0‖ - ‖c-x 0‖) (b : total x v r y n < y) :
    Fits c (x 0) n 3 := by
  obtain ⟨t,⟨u,w⟩,k⟩ := scalar_fix b
  have m := h.small_sum b w k
  have j := h.plan p u k m
  refine ⟨r,x,v,allowance x v r t,j,rfl,?_,d,j.cost_le ?_⟩
  · rw [allowance_zero]
    linarith
  · exact (Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right
      (allowance_le _ _ _ _ i) (norm_nonneg _)).trans_lt m

omit h in
public lemma total_eq (c : ℂ) (x v : ℕ → ℂ) (n : ℕ) :
    total x v (3*‖c-x 0‖ / (2*‖1-v 0‖)) (‖c-x 0‖/2) n =
      ‖c-x 0‖/2 * test c x v n := by
  unfold total test envelope
  rw [← mul_assoc,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

public theorem fit (e : c ≠ x 0) (u : 1-v 0 ≠ 0) (k : test c x v n < 1) :
    Fits c (x 0) n 3 := by
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  have w := norm_pos_iff.mpr u
  let s := 3*‖c-x 0‖ / (2*‖1-v 0‖)
  have b : s * ‖1-v 0‖ = 3*‖c-x 0‖/2 := by unfold s; field_simp
  apply h.fit_of_total (r := s) (y := ‖c-x 0‖/2)
    (by unfold s; positivity) (by linarith) (by linarith)
  unfold s
  rw [total_eq]
  exact mul_lt_of_lt_one_right (half_pos p) k

end Linear

end Backward

end
end MandelbrotArea.Rigidity
