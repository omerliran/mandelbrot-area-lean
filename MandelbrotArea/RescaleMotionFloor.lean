module

public import MandelbrotArea.RescaleMotionCapture
public import MandelbrotArea.ReturnDisk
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
# The rescaled critical value is separated from zero at a deep return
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

namespace Motion
variable {S D : Set ℂ}

open Powers

public theorem floor (s : c ∉ attracting) (h : Contacts.Deep c n 1000) :
    1/1024 < ‖model n c‖ := by
  have o := LocalSize.no_zero s n
  obtain ⟨r,F⟩ := chart o (K:=1) le_rfl (by simpa)
  have b := norm_pos_iff.mpr o
  have v : 0 < ‖dyn c n‖ :=
    pos_of_mul_pos_right (F.width.trans_eq F.size.symm) F.radius.le
  by_contra! t
  rw [model,norm_mul] at t
  have j : ∀ z ∈ ball (0:ℂ) (32*‖critical n c‖),
      ‖(quad c)^[n+1] z‖ ≤ 1*(32*‖critical n c‖) := by
    intro z a
    have u : quad c z ∈ closedBall c r := by
      rw [mem_closedBall,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
      apply (pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp a).le 2).trans
      apply le_of_mul_le_mul_right _ v
      rw [F.size]
      linarith only [mul_le_mul_of_nonneg_right t b.le]
    rw [iterate_succ_apply]
    linarith only [F.nearby u,b]
  have m := flat_of_return_bound (by positivity) le_rfl j
  exact s (mem_iUnion.mpr ⟨_,capture_return (by positivity) m (by linarith)⟩)

end Motion

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
