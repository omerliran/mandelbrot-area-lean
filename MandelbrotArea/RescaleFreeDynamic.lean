module

public import MandelbrotArea.RescaleFreeSlope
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
# Bounded spatial derivative throughout the inner parameter disk from one scale inequality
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

@[expose] public def freeCost (H B : ℝ) :=
  256*(1+ratioBound H B*thickness H)*(ratioBound H B*Punctures.cost (2*H) 1)

public lemma free_pos (t : 1 ≤ H) (b : 1 ≤ B) : 0 < freeCost H B := by
  have T := thickness_pos t
  have K := one_pos.trans_le (ratio_one t b)
  have L := one_pos.trans_le (cost_one le_rfl (2*H))
  unfold freeCost
  positivity

public theorem Nearest.free_dynamic (basis : Nearest c R n Y) (s : c ∉ attracting)
    (q : 0 < D) (v : r+D ≤ R) (t : 1 ≤ H) (e : r ≤ H*D)
    (h : dist a c + D ≤ r) (l : i ≤ n) (b : 1 ≤ B)
    (u : ‖critical i c‖^2 ≤ B*dist (Y c) c) :
    ‖dyn a (i+1)‖ ≤ freeCost H B := by
  have C : Core c R r D (2*H) := ⟨q,by linarith only [v],by linarith only [e]⟩
  have U : a ∈ ball c r := mem_ball.mpr (by linarith only [h,q])
  have W := ball_subset_closedBall U
  have J := basis.moved s q v t e h l b u
  have X : 0 < dist (Y a) a := dist_pos.mpr (sub_ne_zero.mp (basis.nonzero (C.inside W)))
  have T := thickness_pos t
  have K := one_pos.trans_le (ratio_one t b)
  have L := one_pos.trans_le (cost_one le_rfl (2*H))
  have Q : 1 ≤ 1+ratioBound H B*thickness H := le_add_of_nonneg_right (by positivity)
  refine free_slope (div_pos X L) (one_pos.trans_le Q)
    (fun _ m ↦ basis.absent C W l m) ?_ ?_
  · intro j d
    have o := basis.uniform s q v t e U (d.trans l)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    apply J.trans
    apply (mul_le_mul_of_nonneg_left o K.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ Q (by decide : 2 ≠ 0)))
      (sq_nonneg _)
  field_simp
  exact J

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
