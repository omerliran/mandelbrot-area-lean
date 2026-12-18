module

public import MandelbrotArea.RescaleCrowdTransfer
public import MandelbrotArea.DistortionShift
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
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A fast preimage covers an entire disk in one extra iterate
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

namespace Crowd
open Ramified.Landing.FullPull.Gap ClusterPath
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

public theorem covers (p : 0 < D) (e : (quad c)^[n] x = 0)
    (t : 50688*π*R < D*‖mulAt c x n‖) (r : 0 ≤ R) :
    closedBall c (R^2) ⊆ ((quad c)^[n+1]) '' (ball x D) := by
  intro y m
  obtain ⟨v,b⟩ := IsAlgClosed.exists_pow_nat_eq (y-c) (by decide : 0 < 2)
  have k : ‖v‖ ≤ R := le_of_sq_le_sq (by
    rw [← norm_pow,b,← dist_eq_norm]
    exact mem_closedBall.mp m) r
  have j : quad c v = y := by rw [quad,b,sub_add_cancel]
  have N (z) (q : z ∈ ball x D) (u : (quad c)^[n] z = v ∨ (quad c)^[n] z = -v) :
      y ∈ ((quad c)^[n+1]) '' (ball x D) := by
    refine ⟨z,q,?_⟩
    rw [iterate_succ_apply',← j,quad,quad]
    exact congrArg (· + c) (sq_eq_sq_iff_eq_or_eq_neg.mpr u)
  by_contra h
  have V : v ≠ 0 := fun w ↦ h (N _ (mem_ball_self p) (Or.inl (e.trans w.symm)))
  have P := Distortion.opposite_moving ((iterate_entire c n).mono (subset_univ _))
    p e (G:=fun _ ↦ v) analyticOnNhd_const (fun _ _ ↦ V)
    (fun z q a ↦ h (N z q (Or.inl a))) ∅
    (fun z q a ↦ False.elim (h (N z q (Or.inr a))))
  rw [(state c x n).2.deriv,Finset.card_empty,Nat.cast_zero,zero_add,mul_one] at P
  apply t.not_ge
  unfold mulAt
  exact P.trans (mul_le_mul_of_nonneg_left k (by positivity))

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
