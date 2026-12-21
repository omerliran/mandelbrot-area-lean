module

public import MandelbrotArea.FaberPullInteriorExclude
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
# Recurrent interior points have a common positive distance from the boundary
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


public theorem recurrent_disk (a : Regular c) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ interior (body c), Returns c x →
      ball x r ⊆ interior (body c) := by
  obtain ⟨ε,p,k⟩ := recurrent_gap a
  obtain ⟨R,b,l,u⟩ := clear_radius a p
  refine ⟨R/8,by positivity,fun x h e ↦ interior_maximal ?_ isOpen_ball⟩
  intro z v
  refine bounded_of (B:=3) a.mem fun i ↦ ?_
  obtain ⟨n,t,_,d⟩ := e.late h one_pos i
  obtain ⟨g,f,q⟩ := clear (x:=x) (n:=n) a b (fun j _ ↦ u.trans_le (k x h e j))
  obtain ⟨w,m,rfl⟩ := return_cover f b q d v
  apply before a.mem t
  rw [f.right _ m]
  have y := dist_triangle w ((quad c)^[n] x) 0
  rw [dist_zero_right,dist_zero_right] at y
  linarith only [y,mem_ball.mp m,l,show ‖(quad c)^[n] x‖ ≤ 2 from interior_subset h n]
end
end MandelbrotArea.Faber.Pull
