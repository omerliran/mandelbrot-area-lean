module

public import MandelbrotArea.RescaleCircuitExtend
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
# Control of the center derivative at each enclosed multiple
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

namespace Circuit
open Span.Branch Powers
variable {C L : ℝ} {S : Set ℂ}

public lemma cost (p : 0 < D) (l : 1 ≤ L) (t : 1 ≤ T)
    (d : dist x c ≤ L*D) (h : critical i x = 0)
    (q : ∀ z ∈ sphere x D, ‖dyn z (i+1)‖ ≤ T) :
    ∃ j ≤ i, FirstHit x j ∧ dist x c * ‖centerDerivative x j‖ ≤ L*T := by
  obtain ⟨G,rfl,g⟩ := LocalSize.hit h
  have u := Nat.le_of_dvd (Nat.succ_pos i) g
  have k := Nat.div_pos u (period_pos G)
  have w := pow_le_pow_right₀ t (show 1 ≤ (i+1)/period G from k)
  rw [pow_one] at w
  have z := LocalSize.multiple_bound (H:=G) (Nat.succ_pos i) g (mem_ball_self p)
    (zero_le_one.trans t) (fun z o ↦ (q z o).trans w)
  rw [dist_self,jac] at z
  refine ⟨period G-1,by omega,central_hit G,le_of_mul_le_mul_left ?_ p⟩
  linarith only [mul_le_mul_of_nonneg_left z (zero_le_one.trans l),
    mul_le_mul_of_nonneg_right d
      (show 0 ≤ D*‖centerDerivative (central G).val (period G-1)‖ by positivity)]

public lemma block (p : 0 < D) (g : IsCompact S) (v : 1 ≤ K) (t : 1 ≤ T)
    (u : ∀ y ∈ S, ∀ z ∈ closedBall y D, Contacts.Deep z n K ∧ ‖dyn z (n+1)‖ ≤ A)
    (r : ∀ y ∈ S, clear y (9*D) (n+1))
    (w : ∀ z ∈ solid S, ∀ i ≤ n, critical i z ≠ 0)
    (o : x ∈ solid S)
    (e : ∀ {a : ℂ}, critical n a ≠ 0 → Contacts.Deep a n K → ‖dyn a (n+1)‖ ≤ A →
      (∀ j ≤ k, ‖dyn a (j*(n+1))‖ ≤ T) ∧
      ∀ i < k*(n+1), critical i a = 0 → ∃ j ≤ k, i+1 = j*(n+1))
    (s : 1 ≤ A) (b : i < k*(n+1)) (h : critical i x = 0) :
    ∀ z ∈ sphere x D, ‖dyn z (i+1)‖ ≤ T := by
  have m (y : ℂ) (a : y ∈ S) := u y a y (mem_closedBall_self p.le)
  have U := inside g (one_pos.trans_le v) (fun y a ↦ (m y a).1)
    (fun z a j d ↦ w z a j d.le) o
  have V : ‖dyn x (n+1)‖ ≤ A := o (fun a ↦ dyn a (n+1))
    (fun y ↦ (dyn_analytic y _).differentiableAt) _ (zero_le_one.trans s)
    (fun y a ↦ (m y a).2)
  obtain ⟨j,d,y⟩ := (e (w x o n le_rfl) U V).2 i b h
  rw [y]
  intro z a
  apply translated (f:=fun a ↦ dyn a (j*(n+1))) o (sphere_subset_closedBall a)
    (fun y ↦ (dyn_analytic y _).differentiableAt) (zero_le_one.trans t)
  intro y m z q
  obtain ⟨F,G⟩ := u y m z q
  exact (e (r y m z (closedBall_subset_ball (by linarith only [p]) q)
    _ (Nat.lt_succ_self _)) F G).1 _ d

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
