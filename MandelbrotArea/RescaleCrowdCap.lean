module

public import MandelbrotArea.RescaleCrowdScale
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
# Earlier root derivatives under a bound on a larger disk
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

public lemma Bounded.cap (H : Bounded c n m (A^2+1) C)
    (s : c ∉ attracting) (a : 0 < A) (t : 0 < C) (l : j ≤ m) (e : (quad c)^[j+1] z = 0)
    (w : ‖z‖ ≤ A*‖critical n c‖) : ‖mulAt c z (j+1)‖ ≤ 2*A*(101376*π*C) := by
  let r := ‖critical n c‖
  have p : 0 < r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have v : dist (quad c z) c ≤ A^2*r^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) w 2
  have F : ∀ y ∈ ball (quad c z) (r^2), ‖(quad c)^[m] y‖ ≤ C*r := by
    intro y u
    apply H
    change dist y c ≤ (A^2+1)*r^2
    linarith only [dist_triangle y (quad c z) c,v,mem_ball.mp u]
  rw [iterate_succ_apply] at e
  have G := PhaseHull.all_earlier s (sq_pos_of_pos p) (mul_pos t p) F l e
  have V : r*‖mulAt c (quad c z) j‖ ≤ 101376*π*C := by
    apply le_of_mul_le_mul_right _ p
    linarith only [G]
  rw [Backward.step,norm_mul,norm_mul,Complex.norm_ofNat]
  change ‖z‖ ≤ A*r at w
  linarith only [mul_le_mul_of_nonneg_right w (norm_nonneg (mulAt c (quad c z) j)),
    mul_le_mul_of_nonneg_left V a.le]

/-- At a late time bounded on two specified phase disks, there is no
fixed multiplicative improvement in center distance even at doubling. -/
public theorem cap_window (p : 0 < δ) (t : 1 ≤ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c → ∀ {K : ℝ}, 0 < K →
      ∀ᶠ m : ℕ in atTop, ∀ {n l : ℕ}, Bounded c n m 4 C → Bounded c n m A K →
        l ≤ m → proximity c m < (1+δ)*proximity c (m+1+l) := by
  obtain ⟨T,u,F⟩ := shield_later t
  obtain ⟨D,d,H⟩ := free_drop p u
  have g := mul_pos (one_pos.trans_le d) (one_pos.trans_le t)
  refine ⟨(D*C)^2+1,le_add_of_nonneg_left (sq_nonneg _),?_⟩
  intro c s f K k
  filter_upwards [H s f (2*(D*C)*(101376*π*K)) (by positivity)] with m h
  intro n l B Q r
  by_contra! J
  obtain ⟨z,j,v,e,w,_,M⟩ := h (F s B) r J
  apply M.not_ge
  apply Q.cap s g k (v.trans r) e
  have Y := B c (mem_closedBall_self (by positivity))
  rw [← critical_eq] at Y
  rw [mul_assoc]
  exact w.trans (mul_le_mul_of_nonneg_left Y (zero_le_one.trans d))

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
