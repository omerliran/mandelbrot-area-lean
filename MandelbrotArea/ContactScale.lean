module

public import MandelbrotArea.DoubleConflict
public import MandelbrotArea.LevelInterior
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Controlling the velocity of every phase at a center

The derivative of the multiplier is large only if all the earlier
returns times the last dynamical derivative are large. Use this to
gain a factor in the logarithmic derivative estimates.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
open Complex (exp)
namespace Crowd
open Double
variable {h F : ℂ → ℂ} {d M : ℝ}

@[expose] public def rate (A : ℝ) :=
  163840 + 4*gapCost 0 + 4224*A*(Real.log (1+65536*A^2)+12)

public lemma rate_large (u : 0 ≤ A) : 163840 ≤ rate A := by
  have y := Real.log_nonneg (show 1 ≤ 1+65536*A^2 by linarith [sq_nonneg A])
  have g := gapCost_pos 0
  unfold rate
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

public lemma rate_pos (u : 0 ≤ A) : 0 < rate A :=
  lt_of_lt_of_le (by norm_num) (rate_large u)

public lemma pricing {x : ℝ} (u : 0 ≤ A) (m : 1 ≤ 4*t) (d : x ≤ A * rate A)
    (j : x ≤ gapCost t) : x ≤ t * rate A := by
  have p : 0 < t := by linarith
  have a := gapCost_pos 0
  have y := Real.log_nonneg (show 1 ≤ 1+65536*A^2 by linarith [sq_nonneg A])
  rcases le_total A t with l|l
  · exact d.trans (mul_le_mul_of_nonneg_right l (rate_pos u).le)
  apply j.trans
  refine max_le ?_ ?_
  · have b : lateCost (9/4) ≤ gapCost 0 := le_max_left _ _
    have w : 4*gapCost 0 ≤ rate A := by
      unfold rate; exact (le_add_of_nonneg_left (by norm_num)).trans (le_add_of_nonneg_right (by positivity))
    linarith only [b,mul_le_mul_of_nonneg_left w p.le,mul_le_mul_of_nonneg_right m a.le]
  · have v := pow_le_pow_left₀ p.le l 2
    have e := Real.log_le_log (by positivity : 0 < 1+65536*t^2)
      (show 1+65536*t^2 ≤ 1+65536*A^2 by linarith only [v])
    unfold separationCost
    rw [show 4224*t^2*(Real.log (1+65536*t^2)+12) =
      t*(4224*t*(Real.log (1+65536*t^2)+12)) by ring]
    apply mul_le_mul_of_nonneg_left _ p.le
    apply le_trans _ (le_add_of_nonneg_left (a := 4224*A*(Real.log (1+65536*A^2)+12))
      (show 0 ≤ 163840+4*gapCost 0 by positivity))
    apply (mul_le_mul_of_nonneg_left (add_le_add_left e _) (show 0 ≤ 4224*t by positivity)).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [l]) (by positivity)

public structure Region (a : ℂ) (R : ℝ) (n : ℕ) (A : ℝ) : Prop where
  pos : 0 < R
  size : 0 ≤ A
  free : clear a (2*R) n
  budget : ∀ x ∈ closedBall a R, critical n x = 0 →
    R * ‖centerDerivative x n‖ ≤ A * rate A

namespace Region
variable (s : Region a R n A)
include s

public lemma inner : closedBall a R ⊆ ball a (2*R) := closedBall_subset_ball (by linarith [s.pos])

public lemma first (v : x ∈ closedBall a R) (e : critical n x = 0) :
    FirstHit x n := ⟨e,s.free x (s.inner v)⟩

public lemma short (v : x ∈ closedBall a R) : clear x R n := by
  have b : ball x R ⊆ ball a (2*R) := ball_subset_ball' (by linarith [mem_closedBall.mp v])
  exact fun _ p ↦ s.free _ (b p)

public lemma speed (v : x ∈ closedBall a R) (e : critical n x = 0) (l : i < n) :
    R * ‖centerDerivative x n‖ ≤ (‖critical i x‖ * ‖dyn x n‖)*rate A := by
  have t := s.first v e
  apply pricing s.size _ (s.budget x v e) (t.all_gaps (Double.no_short t) s.pos (s.short v) l)
  have g := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<4)
    (norm_pos_iff.mpr t.regular))).mp (t.clear _ l)
  linarith only [g]

end Region

end Crowd

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
