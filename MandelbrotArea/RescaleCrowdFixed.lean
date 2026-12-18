module

public import MandelbrotArea.RescaleCrowdWords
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
# Two fixed points of the return iterate near each sufficiently fast root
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

public theorem fixed_pair (p : 0 < D) (e : (quad c)^[n] x = 0) (m : D ≤ dist x c)
    (t : 101376*π*R < D*‖mulAt c x n‖) (v : dist x c ≤ R^2) (r : 0 ≤ R) :
    ∃ y ∈ ball x D, ∃ z ∈ ball x D, y ≠ z ∧
      (quad c)^[n+1] y = y ∧ (quad c)^[n+1] z = z := by
  classical
  have W : AnalyticOnNhd ℂ (fun z ↦ z-c) (ball x D) :=
    analyticOnNhd_id.fun_sub analyticOnNhd_const
  have q (z) (o : z ∈ ball x D) : z-c ≠ 0 := sub_ne_zero.mpr (by
    rintro rfl
    exact (mem_ball.mp o).not_ge (by rwa [dist_comm]))
  obtain ⟨G,a,_,h⟩ := W.exists_root q (by decide : (2:ℕ) ≠ 0)
  have l (z) (o : z ∈ ball x D) : G z ≠ 0 := by
    intro g
    have b := h z o
    rw [g,zero_pow (by decide : 2 ≠ 0)] at b
    exact q _ o b
  have H : ‖G x‖ ≤ R := le_of_sq_le_sq (by
    rw [← norm_pow,← h x (mem_ball_self p),← dist_eq_norm]
    exact v) r
  have one (E : Finset ℂ) (k : E.card ≤ 1) :
      ∃ y ∈ ball x D, y ∉ E ∧ (quad c)^[n+1] y = y := by
    by_contra! b
    have A (z) (o : z ∈ ball x D)
        (v : (quad c)^[n] z = G z ∨ (quad c)^[n] z = -G z) : z ∈ E := by
      by_contra m
      apply b _ o m
      rw [iterate_succ_apply',quad,sq_eq_sq_iff_eq_or_eq_neg.mpr v,← h z o,sub_add_cancel]
    have V := Distortion.two_graphs ((iterate_entire c n).mono (subset_univ _)) p e a l E A k
    rw [(state c x n).2.deriv] at V
    exact t.not_ge (V.trans (mul_le_mul_of_nonneg_left H (by positivity)))
  obtain ⟨y,d,_,g⟩ := one ∅ (by simp)
  obtain ⟨z,i,j,o⟩ := one {y} (by simp)
  exact ⟨y,d,z,i,(show z ≠ y by simpa using j).symm,g,o⟩

public theorem Disks.fixed {F : Fin m → ℂ} (h : Disks c n m r R F) (i : Fin m) :
    ∃ y ∈ ball (F i) r, ∃ z ∈ ball (F i) r, y ≠ z ∧
      (quad c)^[n+1] y = y ∧ (quad c)^[n+1] z = z := by
  apply fixed_pair h.inner (h.roots i) (h.away i) (h.fast i) _ (Real.sqrt_nonneg R)
  rw [Real.sq_sqrt h.outer.le]
  exact mem_closedBall.mp (h.inside i (mem_closedBall_self h.inner.le))

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
