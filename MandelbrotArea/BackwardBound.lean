module

public import MandelbrotArea.BackwardNewton
public import MandelbrotArea.TransportEstimate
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
A precritical Newton test. The iterate is evaluated at a point
landing on zero, so the initial error lies in the critical-value
plane. The other inputs are finite recurrences at the same parameter.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Backward

variable {a c z t : ℂ} {r R K : ℝ} {i n q : ℕ}
    {g f : ℂ → ℂ} {x v : ℕ → ℂ} {E : ℕ → ℝ}

namespace Plan
variable (h : Plan c r n x v E)
include h

variable (m : ‖c-x 0‖ + E 0 < r*‖1-v 0‖)
include m

public theorem located : ∃ a ∈ ball c r,
    critical n a = 0 ∧ (∀ i < n, critical i a ≠ 0) ∧
    ‖centerDerivative a n‖ ≤
      4 * Real.exp (cost r x v E n) * ‖(orbit c (x 0) n).2‖^2 * ‖1-v 0‖ := by
  obtain ⟨g,u⟩ := h.motion
  obtain ⟨a,b,t,e,_⟩ := u.fixed h.pos (h.nonneg _ (Nat.zero_le _)) m
  obtain ⟨k,d⟩ := h.hits u b t
  refine ⟨a,b,k,d,?_⟩
  rw [h.jacobian u b t,norm_mul,norm_mul,norm_pow,show ‖(2:ℂ)‖ = 2 by simp]
  have y := mul_le_mul (h.distortion u b t) e (norm_nonneg _) (by positivity)
  linarith

public theorem bound (p : r*‖1-v 0‖ ≤ 2*‖c-x 0‖) (w : cost r x v E n ≤ K) :
    ∃ C : ↑components, Periods.period C = n+1 ∧ (central C).val ∈ ball c r ∧
      score c C ≤ (8 * Real.exp K * phaseValue c n (x 0))^2 := by
  obtain ⟨a,b,k,d,j⟩ := h.located m
  obtain ⟨C,l,e,v⟩ := root_index k d
  refine ⟨C,l,e.symm ▸ b,?_⟩
  rw [score,e,v,dist_comm]
  apply pow_le_pow_left₀ (by positivity)
  refine (mul_le_mul (mem_ball.mp b).le j (norm_nonneg _) h.pos.le).trans ?_
  have l := mul_le_mul (Real.exp_le_exp.mpr w) p
    (mul_nonneg h.pos.le (norm_nonneg _)) (Real.exp_pos _).le
  unfold phaseValue
  linarith [mul_le_mul_of_nonneg_right l (sq_nonneg ‖(orbit c (x 0) n).2‖)]

end Plan

@[expose] public def Fits (c z : ℂ) (n : ℕ) (K : ℝ) : Prop :=
  ∃ r x v E, Plan c r n x v E ∧ x 0 = z ∧
    ‖c-z‖ + E 0 < r*‖1-v 0‖ ∧ r*‖1-v 0‖ ≤ 2*‖c-z‖ ∧ cost r x v E n ≤ K

public theorem Fits.score_bound (h : Fits c z n K) (d : phaseValue c n z ≤ R) :
    ∃ C : ↑components, Periods.period C = n+1 ∧
      score c C ≤ (8 * Real.exp K * R)^2 := by
  obtain ⟨r,x,v,E,h,rfl,m,p,w⟩ := h
  obtain ⟨C,k,_,b⟩ := h.bound m p w
  refine ⟨C,k,b.trans (pow_le_pow_left₀ ?_ ?_ 2)⟩
  · unfold phaseValue; positivity
  · exact mul_le_mul_of_nonneg_left d (by positivity)

end Backward

end
end MandelbrotArea.Rigidity
