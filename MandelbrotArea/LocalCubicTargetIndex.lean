module

public import MandelbrotArea.LocalCubicTargetDistance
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
# A time fraction and a second fraction for close approaches
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

/-- A positive weight loses at least its square when the current index is
a weak visit to the target. This is satisfied by the reciprocal of one
plus the number of those visits up to that time. -/
public structure Weights (c y : ℂ) (R : ℝ) (w : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 < w j
  le : ∀ j, w j ≤ 1
  anti : Antitone w
  step : ∀ i j, i < j → dist (critical j c) y ≤ R →
    4096*‖y‖^2*‖dyn c j‖ < R → w j+(w j)^2 ≤ w i

@[expose] public def Start (c y : ℂ) (m : ℕ) (R : ℝ) : Prop :=
  ∀ i : ℕ, i+1 < m → R ≤ dist (critical i c) y

@[expose] public def Inside (c y : ℂ) (m n : ℕ) (R : ℝ) (w : ℕ → ℝ) : Prop :=
  4*dist (critical n c) y ≤ (1+share m (n+1)+w n)*R

@[expose] public def Cost (c y : ℂ) (m n : ℕ) (R : ℝ) (w : ℕ → ℝ) : Prop :=
  share m (n+1)^3 * (w n)^2 * R ≤ 4096*‖y‖^2*‖dyn c n‖

public structure Loss (c y : ℂ) (m n : ℕ) (R : ℝ) (w : ℕ → ℝ) : Prop where
  safe : NoShort c (n+1)
  early : Start c y m R
  pos : 0 < R
  radius : R ≤ ‖y‖
  start : 0 < m
  late : m ≤ n+1
  rank : Weights c y R w
  inside : Inside c y m n R w
  small : 4096*‖y‖^2*‖dyn c n‖ < share m (n+1)^3 * (w n)^2 * R
  earlier : ∀ i < n, m ≤ i+1 → Inside c y m i R w → Cost c y m i R w

namespace Loss
variable (h : Loss c y m n R w)
include h

public lemma xpos : 0 < share m (n+1) := share_pos h.start (by omega)

public lemma cap : share m (n+1) ≤ 1 := share_one h.start h.late

public lemma close : 4*dist (critical n c) y ≤ 3*R := by
  have e := h.inside
  unfold Inside at e
  linarith only [e,mul_le_mul_of_nonneg_right h.cap h.pos.le,
    mul_le_mul_of_nonneg_right (h.rank.le n) h.pos.le]

public lemma weak : 4096*‖y‖^2*‖dyn c n‖ < R :=
  h.small.trans_le (mul_le_of_le_one_left h.pos.le ((mul_le_of_le_one_left
    (sq_nonneg _) (pow_le_one₀ h.xpos.le h.cap)).trans (pow_le_one₀ (h.rank.pos n).le (h.rank.le n))))

public lemma earlier_hit : ∃ k, Near c n n k ∧
    64*dist (critical k c) (critical n c) < (w n)^2 * R := by
  have f : ‖critical n c‖ ≤ 2*‖y‖ := by
    have z := dist_triangle (critical n c) y 0
    rw [dist_zero_right,dist_zero_right] at z
    linarith only [h.radius,h.close,h.pos,z]
  obtain ⟨k,v,d⟩ := approach h.safe h.pos h.radius f
    (by linarith only [h.weak,h.pos])
  have g := mul_le_mul_of_nonneg_right
    (pow_le_one₀ h.xpos.le h.cap (n:=3)) (mul_nonneg (sq_nonneg (w n)) h.pos.le)
  exact ⟨k,v,by linarith only [d,h.small,g]⟩

end Loss

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
