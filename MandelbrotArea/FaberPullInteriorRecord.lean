module

public import MandelbrotArea.FaberPullInteriorCritical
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
# Each interior orbit stays a positive distance from zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods.Renorm.Recurrence
open Periods.Renorm.Tip (bounded_of)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


public lemma nearby_zero (a : Regular c) (s : Small c R) (h : x ∈ body c)
    (u : ‖(quad c)^[n] x‖ ≤ R^2) (g : Good c n x R) :
    ∃ z : ℂ, dist z x ≤ 24*R ∧ (quad c)^[n] z = 0 := by
  obtain ⟨G,d,l⟩ := g
  have p := s.pos
  have q : R^2 < R/2 := by nlinarith only [s.size,p]
  have m : dist 0 ((quad c)^[n] x) < R/2 := by
    rw [dist_zero_left]
    exact u.trans_lt q
  have b := forward_growth d.analytic d.inj m
  rw [l,dist_zero_left] at b
  have e : ‖(quad c)^[n] x‖ + R ≤ 3 := by
    linarith only [s.size,show ‖(quad c)^[n] x‖ ≤ 2 from h n]
  have t := d.deriv_upper a.mem e p
  refine ⟨G 0,b.trans ?_,d.right _ (mem_ball.mpr (m.trans (half_lt_self p)))⟩
  calc
    _ ≤ 4 * (6 / R) * R^2 := by gcongr
    _ = _ := by field_simp;ring

public theorem avoids (a : Regular c) (h : x ∈ interior (body c)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i : ℕ, ε ≤ ‖(quad c)^[i] x‖ := by
  obtain ⟨r,p,k⟩ := Metric.isOpen_iff.mp isOpen_interior x h
  obtain ⟨δ,d,v⟩ := a.small
  let R := min (r/48) δ
  have b : 0 < R := lt_min (by positivity) d
  have s := v R b (min_le_right _ _)
  refine ⟨R^2,sq_pos_of_pos b,?_⟩
  by_contra! l
  classical
  let n := Nat.find l
  have t : ‖(quad c)^[n] x‖ ≤ R^2 := (Nat.find_spec l).le
  have j : ‖(quad c)^[n] x‖ ≤ R := t.trans (by nlinarith only [s.size,b])
  have g := clear_at_zero a s j (fun i e ↦ lt_of_lt_of_le
    (show R^2/4 < R^2 by linarith only [sq_pos_of_pos b]) (le_of_not_gt (Nat.find_min l e)))
  obtain ⟨z,y,o⟩ := nearby_zero a s (interior_subset h) t g
  have q : z ∈ ball x r := mem_ball.mpr (by
    linarith only [p,y,show R ≤ r/48 from min_le_left _ _])
  exact (inside_nonzero a (k q) n).ne' (by rw [o,norm_zero])
end
end MandelbrotArea.Faber.Pull
