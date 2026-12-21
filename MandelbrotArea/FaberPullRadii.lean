module

public import MandelbrotArea.FaberPullLift
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The exact gap between successive shrinking disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


/-- Radii decrease from twice the terminal radius to the terminal radius. -/
@[expose] public def radius (R : ℝ) (j : ℕ) := R * (1 + 1 / ((j:ℝ)+1))

public lemma radius_ge (p : 0 < R) (j : ℕ) : R ≤ radius R j := by
  unfold radius
  exact le_mul_of_one_le_right p.le (le_add_of_nonneg_right (by positivity))

public lemma radius_pos (p : 0 < R) (j : ℕ) : 0 < radius R j :=
  p.trans_le (radius_ge p j)

public lemma radius_le (p : 0 < R) (j : ℕ) : radius R j ≤ 2*R := by
  have b : 1/((j:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [radius,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [b]) p.le

public lemma radius_step (p : 0 < R) (j : ℕ) :
    radius R (j+1) < radius R j := by
  simp only [radius,Nat.cast_succ]
  gcongr
  linarith

public lemma radius_gap (p : 0 < R) (b : s ≤ radius R (j+1)) :
    1/((j:ℝ)+2)^2 ≤ 1 - s / radius R j := by
  refine le_trans ?_ (sub_le_sub_left (div_le_div_of_nonneg_right b (radius_pos p j).le) 1)
  simp only [radius,Nat.cast_succ]
  apply le_of_eq
  field_simp
  ring

public lemma stretch (p : 0 < R) (h : Branch c j w (radius R j) g)
    (a : z ∈ ball w (radius R (j+1))) :
    dist (g w) (g z) ≤ 4 * R * ((j:ℝ)+2)^4 * ‖deriv g z‖ := by
  have e := radius_gap p (mem_ball.mp a).le
  have v := h.analytic
  have m := ball_subset_ball (radius_step p j).le a
  refine (reverse_growth v h.inj m).trans ?_
  calc
    _ ≤ 2 * (‖deriv g z‖ * (2*R)) / (1/((j:ℝ)+2)^2)^2 := by
      have q := radius_pos p j
      gcongr
      exact radius_le p j
    _ = _ := by field_simp;ring
end
end MandelbrotArea.Faber.Pull
