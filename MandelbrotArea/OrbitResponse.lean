module

public import MandelbrotArea.OrbitDrift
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
The response of the second recursion is a finite sum. Each
summand propagates a single discrepancy to the end of the orbit,
with the new factors on its left and the original ones on its right.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a c z : ℂ} {i n q : ℕ} {s t : ℕ → ℂ} {K η : ℝ}

@[expose] public def later (s : ℕ → ℂ) (i : ℕ) : ℕ → ℂ
  | 0 => 1
  | n+1 => if i < n then s n * later s i n else 1

@[expose] public def contribution (s t : ℕ → ℂ) (n i : ℕ) :=
  later t i n * (t i - s i) * force s i

@[expose] public def response (a c z : ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n,
    (contribution (multiplierAt a a) (middle a c z) n i / force (multiplierAt a a) n).re

public theorem contributions (s t : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range n, contribution s t n i = force t n - force s n := by
  induction n with
  | zero => simp [force]
  | succ n ih =>
    have e : ∑ i ∈ Finset.range n, contribution s t (n+1) i =
        t n * ∑ i ∈ Finset.range n, contribution s t n i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [contribution,later,ite_eq_left (Finset.mem_range.mp hi),contribution]
      ring
    rw [Finset.sum_range_succ,e,ih,contribution,later,ite_eq_right (lt_irrefl n),force,force]
    ring

public theorem response_eq (h : critical n a = 0) (v : ∀ i < n, critical i a ≠ 0)
    (c z : ℂ) :
    response a c z n = (force (middle a c z) n/force (multiplierAt a a) n).re - 1 := by
  rw [response,← Complex.re_sum,← Finset.sum_div,contributions,sub_div,
    div_self (nonvanishing h v),Complex.sub_re,Complex.one_re]

public theorem response_bound (h : critical n a = 0) (v : ∀ i < n, critical i a ≠ 0)
    (k : η-1 ≤ response a c z n) :
    η * ‖force (multiplierAt a a) n‖ ≤ ‖force (middle a c z) n‖ := by
  rw [response_eq h v] at k
  have i := Complex.re_le_norm (force (middle a c z) n/force (multiplierAt a a) n)
  rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr (nonvanishing h v))] at i
  exact (mul_le_mul_of_nonneg_right (show η ≤ (force (middle a c z) n/force (multiplierAt a a) n).re by linarith)
    (norm_nonneg _)).trans i

public theorem secant_bound (h : critical n a = 0) (v : ∀ i < n, critical i a ≠ 0)
    (p : (quad c)^[n] z = 0) (l : ∀ i < n, stateAt c z i ≠ 0)
    (d : drift a c z n ≤ K) (k : η-1 ≤ response a c z n) (b : 0 < η) :
    dist c a * ‖centerDerivative a n‖ ≤
      2 * Real.exp (3/2*K) * phaseValue c n z / η := by
  have w := drift_bound a l
  have t := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 3/2)))
    (sq_nonneg ‖gain (multiplierAt c z) n‖)
  rw [le_div_iff₀ b,gain_center,phaseValue,← gain_state]
  calc
    _ = (2*‖gain (multiplierAt a a) n‖ * dist c a) *
        (η * ‖force (multiplierAt a a) n‖) := by ring
    _ ≤ (2*‖gain (multiplierAt a a) n‖ * dist c a) *
        ‖force (middle a c z) n‖ :=
      mul_le_mul_of_nonneg_left (response_bound h v k) (by positivity)
    _ = 2 * (‖gain (multiplierAt a a) n‖ * ‖gain (middle a c z) n‖) * ‖c-z‖ := by
      rw [mul_assoc,secant h p]
      ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (w.trans t) (norm_nonneg (c-z))]

end
end MandelbrotArea.Rigidity
