module

public import MandelbrotArea.RescaleTracks
public import MandelbrotArea.RescaleGuidedBlock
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
# Injective disks maintained along the parameter motion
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

@[expose] public def diskCost (H A : ℝ) := Punctures.cost H 1 * penalty (Punctures.cost H A)

public lemma disk_one (p : 1 ≤ A) : 1 ≤ diskCost H A :=
  one_le_mul_of_one_le_of_one_le (cost_one le_rfl _) (penalty_one (cost_one p _))

/-- No comparison at the final image is needed. The disk is a fixed
fraction of the moving distance to the nearest original preimage. -/
public theorem Nearest.tracked (basis : Nearest c R n Y)
    (h : Core c R r D H) (v : a ∈ closedBall c r)
    (l : i ≤ n) (p : 1 ≤ A) (e : (quad c)^[i] x = 0) (w : Tracks c x i A) :
    ClearDisk a i (dist (Y a) a / diskCost H A) := by
  obtain ⟨Z,t,rfl⟩ := Punctures.extend basis.free (mem_ball_self basis.pos)
    (l.trans (Nat.le_succ _)) e
  have k := w.move p basis.free h v l t
  have q : 0 < dist (Y a) a := dist_pos.mpr (sub_ne_zero.mp (basis.nonzero (h.inside v)))
  rw [diskCost,div_mul_eq_div_div]
  exact k.disk (cost_one p H) (t.ends _ (h.inside v))
    (div_pos q (one_pos.trans_le (cost_one le_rfl H)))
    (fun _ j _ u ↦ basis.absent h v (j.trans l) u)

public lemma disk_price (b : 1 ≤ K) (w : ClearDisk a i (s/K))
    (t : ‖critical i a‖^2 ≤ B*s) : ‖dyn a (i+1)‖ ≤ 8*K*B := by
  have o := one_pos.trans_le b
  have q : 0 < s := by simpa only [zero_mul] using (lt_div_iff₀ o).mp w.pos
  have m := w.slope le_rfl
  rw [div_mul_eq_mul_div,div_le_iff₀ o] at m
  rw [critical_step]
  apply le_of_mul_le_mul_left _ q
  linarith only [mul_le_mul_of_nonneg_right m (norm_nonneg (critical i a)),
    mul_le_mul_of_nonneg_left t o.le]

public theorem Nearest.dynamic (basis : Nearest c R n Y) (s : c ∉ attracting)
    (q : 0 < D) (v : r+D ≤ R) (t : 1 ≤ H) (e : r ≤ H*D)
    (h : dist a c + D ≤ r) (l : i ≤ n) (b : 1 ≤ B)
    (u : ‖critical i c‖^2 ≤ B*dist (Y c) c)
    (p : 1 ≤ A) (m : (quad c)^[i] x = 0) (w : Tracks c x i A) :
    ‖dyn a (i+1)‖ ≤ 8*diskCost (2*H) A * ratioBound H B := by
  have C : Core c R r D (2*H) := ⟨q,by linarith only [v],by linarith only [e]⟩
  have V := basis.tracked C (mem_closedBall.mpr (by linarith only [h,q] : dist a c ≤ r))
    l p m w
  exact disk_price (disk_one p) V (basis.moved s q v t e h l b u)

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
