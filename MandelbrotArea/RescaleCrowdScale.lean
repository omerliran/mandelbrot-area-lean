module

public import MandelbrotArea.RescaleCrowdSchwarz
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
# A single final bound protects the whole precritical interval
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

/-- If a late iterate is controlled on an initial phase disk, an earlier
root cannot be too near its center. Schwarz at the nearest root and
a second preimage estimate give opposite bounds linear and quadratic
in the nearest distance. -/
public theorem protect (a : 1 ≤ C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n m : ℕ}, c ∉ attracting →
      Bounded c n m 4 C → Barrier.AtScale c n m T := by
  let K := (2*Punctures.cost 2 1+1)*(2*C)
  have t := Punctures.cost_one le_rfl 2
  have k : 0 < K := by unfold K;positivity
  let T := max 1 (scaleCost*K^2)
  have l : 1 ≤ T := le_max_left _ _
  refine ⟨T,l,?_⟩
  intro c n m s H
  obtain ⟨Y,h⟩ := nearest (proximity_pos s m) (gap_clear c m)
  obtain ⟨i,b,v⟩ := h.member
  let r := ‖critical n c‖
  have p : 0 < r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have D : 0 < dist (Y c) c := dist_pos.mpr (sub_ne_zero.mp (h.nonzero (mem_ball_self h.pos)))
  intro z e
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.least _ e) (zero_le_one.trans l))
  change r^2 ≤ T*dist (Y c) c
  rcases le_or_gt (r^2) (dist (Y c) c) with u|u
  · exact u.trans (le_mul_of_one_le_left D.le l)
  have Q : ∀ x ∈ ball (Y c) (2*r^2), ‖(quad c)^[m] x‖ ≤ C*r := by
    intro x w
    apply H
    change dist x c ≤ 4*r^2
    linarith only [mem_ball.mp w,dist_triangle x (Y c) c,u,D]
  have F := below s (sq_pos_of_pos p) (mul_pos (one_pos.trans_le a) p) Q b v
    (show dist c (Y c) < r^2 by rwa [dist_comm])
  rw [← critical_eq,dist_comm] at F
  have G : ‖critical i c‖*r ≤ K*dist (Y c) c := by
    apply (mul_le_mul_of_nonneg_right F p.le).trans_eq
    unfold K
    field_simp
  obtain ⟨x,⟨j,w,g⟩,d⟩ := first_root s i
  have P := (h.least x ⟨j,w.trans b,g⟩).trans d
  have A := one_pos.trans_le scale_one
  apply le_of_mul_le_mul_right _ D
  calc
    _ ≤ r^2*(scaleCost*‖critical i c‖^2) := mul_le_mul_of_nonneg_left P (sq_nonneg _)
    _ = scaleCost*(‖critical i c‖*r)^2 := by ring
    _ ≤ scaleCost*(K*dist (Y c) c)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) G _) A.le
    _ = scaleCost*K^2*dist (Y c) c*dist (Y c) c := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) D.le) D.le

public theorem shield_later (a : 1 ≤ C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n m : ℕ}, c ∉ attracting →
      Bounded c n m 4 C → Shielded c m T := by
  obtain ⟨T,t,G⟩ := protect a
  refine ⟨C^2*T,one_le_mul_of_one_le_of_one_le (one_le_pow₀ a) t,?_⟩
  intro c n m s h i b y e
  have F := h c (mem_closedBall_self (by positivity))
  rw [← critical_eq] at F
  apply (pow_le_pow_left₀ (norm_nonneg _) F 2).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (G s h y ⟨i,b,e⟩) (sq_nonneg _)

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
