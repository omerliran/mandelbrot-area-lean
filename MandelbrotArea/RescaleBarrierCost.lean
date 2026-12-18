module

public import MandelbrotArea.RescaleBarrierRemainder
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
# Bounding an enclosed center using the remainder of the period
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

namespace Barrier
open Ramified.Landing.FullPull.Gap
variable {C L : ℝ} {S : Set ℂ}

public lemma cost (p : 0 < D) (l : 1 ≤ L) (t : 1 ≤ T) (u : 1 ≤ A)
    (d : dist a c ≤ L*D) (g : FirstHit a q) (w : q ≤ n)
    (r : 1 ≤ T*‖dyn a ((n+1)%(q+1))‖)
    (e : ∀ z ∈ sphere a D, ‖dyn z (n+1)‖ ≤ A) :
    dist a c * ‖centerDerivative a q‖ ≤ L*(A*T) := by
  obtain ⟨G,rfl,y⟩ := Sublevel.exact_center g
  have z := LocalSize.orbit_bound (H:=G) (mem_ball_self p) e
  rw [dist_self,zero_pow (by decide : 2 ≠ 0),sub_zero,jac,y,Nat.add_sub_cancel] at z
  let m := (n+1)/(q+1)
  have h : 0 < m := Nat.div_pos (by omega) (Nat.succ_pos _)
  let a := (central G).val
  let J := ‖centerDerivative a q‖
  have j : 0 ≤ J := norm_nonneg _
  have R : (D^2*J)^m ≤ D^m*(A*T) := by
    have v : 0 ≤ (D^2*J)^m := by positivity
    calc
      _ ≤ (D^2*J)^m*(T*‖dyn a ((n+1)%(q+1))‖) := le_mul_of_one_le_right v r
      _ = ((D^2*J)^m*‖dyn a ((n+1)%(q+1))‖)*T := by ring
      _ ≤ (D^m*A)*T := mul_le_mul_of_nonneg_right z (zero_le_one.trans t)
      _ = _ := by ring
  have Q : D^2*J ≤ D*(A*T) := by
    apply le_of_pow_le_pow_left₀ h.ne' (by positivity)
    rw [mul_pow D (A*T)]
    exact R.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le u t) h.ne') (by positivity))
  change dist a c * J ≤ _
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_left Q (zero_le_one.trans l),
    mul_le_mul_of_nonneg_right d (show 0 ≤ D*J by positivity)]

end Barrier

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
