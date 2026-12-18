module

public import MandelbrotArea.IntervalBudget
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
# A fourth-power comparison using the real intervals

The phase part is automatic for real levels. A failure of coverage
would require a loss of transversality or large normalized tails of
the inverse derivatives relative to every permitted extension.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Interval

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}
variable {z : ℂ} {K η : ℝ}

variable {L R A B x y d : ℝ}

open Backward

@[expose] public def fourth (c z : ℂ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, (1+3*‖rest c z n j / partialSum c z n‖)^4

public lemma split_theta (c z : ℂ) (n : ℕ) :
    theta c z n^2 ≤ (∑ j ∈ Finset.range n, normalized c z j^2)*fourth c z n := by
  let f (j : ℕ) := (1+3*‖rest c z n j / partialSum c z n‖)^2
  have t : theta c z n = ∑ j ∈ Finset.range n, normalized c z j * f j := by
    rw [theta,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold normalized rowWeight f
    ring
  have b (j : ℕ) : (1+3*‖rest c z n j / partialSum c z n‖)^4 = (f j)^2 := by
    unfold f; ring
  unfold fourth
  simp_rw [t,b]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

public theorem estimate (w : Row c q) (h : Shadow c q z)
    (p : 1 < K) (b : margin c q K) :
    8*(K-1)^2*theta c z (q-1)^2 ≤ fourth c z (q-1) := by
  refine (mul_le_mul_of_nonneg_left (split_theta c z (q-1)) (by positivity :
    0 ≤ 8*(K-1)^2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by unfold fourth; positivity) (budget w h p b)

public theorem test (w : Row c q) (h : Shadow c q z) (p : 1 < K) (b : margin c q K)
    (v : fourth c z (q-1) < 8*(K-1)^2) : theta c z (q-1) < 1 := by
  have u := (estimate w h p b).trans_lt v
  by_contra! l
  exact u.not_ge (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l))

public theorem coverage (b : ∃ᶠ q : ℕ in atTop, Row c q ∧ ∃ z, Shadow c q z ∧
    partialSum c z (q-1) ≠ 0 ∧ ∃ k : ℝ, 1 < k ∧ margin c q k ∧
      fourth c z (q-1) < 8*(k-1)^2) : (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  apply real_theta
  refine b.mono ?_
  rintro q ⟨w,x,h,u,k,a,s,l⟩
  exact ⟨w,x,h,u,test w h a s l⟩

public theorem obstruction (u : ¬ Ample (c:ℂ)) :
    ∀ᶠ q in atTop, Row c q → ∃! z, Shadow c q z ∧
      (partialSum c z (q-1) = 0 ∨ ∀ k : ℝ, 1 < k → margin c q k →
        8*(k-1)^2 ≤ fourth c z (q-1)) := by
  filter_upwards [real_obstruction u] with q p w
  obtain ⟨x,⟨h,v⟩,_⟩ := p w
  refine ⟨x,⟨h,v.imp_right ?_⟩,fun _ b ↦ b.1.unique h⟩
  intro l k a b
  exact le_of_not_gt fun t ↦ l.not_gt (test w h a b t)

end Interval

end
end MandelbrotArea.Rigidity
