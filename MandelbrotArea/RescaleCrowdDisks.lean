module

public import MandelbrotArea.RescaleCrowdSpread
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
# Every selected root covers the same large disk after one extra step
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

public structure Disks (c : ℂ) (n m : ℕ) (r R : ℝ) (F : Fin m → ℂ) : Prop where
  inner : 0 < r
  outer : 0 < R
  roots : ∀ i, (quad c)^[n] (F i) = 0
  away : ∀ i, r ≤ dist (F i) c
  fast : ∀ i, 101376*π*Real.sqrt R < r*‖mulAt c (F i) n‖
  gap : ∀ i j, i ≠ j → 4*r < dist (F i) (F j)
  inside : ∀ i, closedBall (F i) r ⊆ closedBall c R

public theorem Disks.onto {F : Fin m → ℂ} (h : Disks c n m r R F) (i : Fin m) :
    closedBall c R ⊆ ((quad c)^[n+1]) '' (ball (F i) r) := by
  have k := h.fast i
  have t : 0 < Real.sqrt R := Real.sqrt_pos_of_pos h.outer
  have H := covers h.inner (h.roots i)
    (by linarith only [k,mul_pos Real.pi_pos t] :
      50688*π*Real.sqrt R < r*‖mulAt c (F i) n‖) t.le
  rwa [Real.sq_sqrt h.outer.le] at H

public lemma Fast.rapid (h : Fast c x n B ε) (p : 0 < ε) (t : 0 < δ)
    (l : 4 ≤ L) (v : 4*scaleCost*ε*(50688*π*L) < δ)
    (o : 0 < ‖critical n c‖) :
    101376*π*Real.sqrt (L*‖critical n c‖^2) <
      δ*‖critical n c‖^2*‖mulAt c x n‖ := by
  let r := ‖critical n c‖
  have m : 0 < r := o
  have g := one_pos.trans_le scale_one
  have u : 0 < L := by linarith only [l]
  have w : 50688*π*L < δ*r*‖mulAt c x n‖ := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4*scaleCost*ε)
    apply v.trans_le
    unfold r
    linarith only [mul_le_mul_of_nonneg_left h.lower t.le]
  have J : Real.sqrt (L*r^2) ≤ L*r/2 :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,by
      linarith only [mul_le_mul_of_nonneg_right l (show 0 ≤ L*r^2 by positivity)]⟩)
  change 101376*π*Real.sqrt (L*r^2) < δ*r^2*‖mulAt c x n‖
  linarith only [mul_lt_mul_of_pos_right w m,mul_le_mul_of_nonneg_left J Real.pi_pos.le]

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
