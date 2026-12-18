module

public import MandelbrotArea.RescaleTrackedRatio
public import MandelbrotArea.CenterClearance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Factorization of the derivative at a center with two short pieces
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

public lemma split_first (u : clear c R (n+1)) (l : i ≤ n) (m : j ≤ n)
    (h : a ∈ ball c R) (w : Pull c R (j+1) W) (p : W a = critical i a) :
    FirstHit a (i+(j+1)) := by
  have E := w.ends a h
  rw [p,critical_split] at E
  refine ⟨E,?_⟩
  intro k t e
  have G : n < k := by
    by_contra! r
    exact u _ h _ (Nat.lt_succ_of_le r) e
  have d : critical (k+1) a = a := by change critical k a ^ 2 + a = a; rw [e]; ring
  apply u _ h (i+(j+1)-(k+1)) (by omega)
  rw [critical_eq]
  nth_rw 2 [← d]
  rw [critical_split,show k+1+(i+(j+1)-(k+1)) = i+(j+1) by omega,E]

public lemma dyn_tail (a : ℂ) (i j : ℕ) :
    dyn a (i+j) = mulAt a (critical i a) j * dyn a i := by
  rw [Nat.add_comm,critical_eq]
  exact NeutralCycle.weight_add a a j i

public lemma split_jacobian (q : 0 < D) (w : Pull a D j W)
    (p : W a = critical i a) (y : FirstHit a (i+j)) :
    centerDerivative a (i+j) =
      2 * dyn a i * (mulAt a (W a) j)^2 * (deriv (critical i) a - deriv W a) := by
  have X := w.crossing_at q p y.earlier
  rw [dyn_tail,← p] at X
  have B : dyn a i ≠ 0 :=
    dyn_before_return (fun _ l ↦ y.earlier _ (by omega))
  have J : deriv (critical (i+j)) a = mulAt a (W a) j *
      (deriv (critical i) a - deriv W a) := by
    apply mul_left_cancel₀ B
    rw [X]
    ring
  rw [centerDerivative,dyn_tail,← p,J]
  ring

public lemma center_price (q : 0 < D) (w : Pull a D j W)
    (p : W a = critical i a) (y : FirstHit a (i+j))
    (h : ‖deriv (critical i) a - deriv W a‖ * D ≤ K * ‖critical i a‖) :
    D * ‖centerDerivative a (i+j)‖ ≤ K * ‖dyn a (i+1)‖ * ‖mulAt a (W a) j‖^2 := by
  rw [split_jacobian q w p y,norm_mul,norm_mul,norm_pow,norm_mul,Complex.norm_two,
    critical_step]
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ ‖dyn a i‖ * ‖mulAt a (W a) j‖^2 by positivity)]

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
