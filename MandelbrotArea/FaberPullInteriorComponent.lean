module

public import MandelbrotArea.FaberPullInteriorDisk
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
# No component of bounded-orbit interior can consist of recurrent points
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


public theorem no_recurrent_component (a : Regular c) (h : x ∈ interior (body c))
    (u : ∀ z ∈ connectedComponentIn (interior (body c)) x, Returns c z) : False := by
  let U := connectedComponentIn (interior (body c)) x
  have v : U ⊆ interior (body c) := connectedComponentIn_subset _ _
  have m : x ∈ U := mem_connectedComponentIn h
  obtain ⟨r,p,t⟩ := recurrent_disk a
  have d (z : ℂ) (q : z ∈ U) : ball z r ⊆ U := by
    have b := (convex_ball z r).isPreconnected.subset_connectedComponentIn (mem_ball_self p)
      (t z (v q) (u z q))
    rwa [← connectedComponentIn_eq q] at b
  have f : IsClosed U := by
    apply isClosed_of_closure_subset
    intro z q
    obtain ⟨y,b,e⟩ := Metric.mem_closure_iff.mp q r p
    exact d y b (mem_ball.mpr e)
  have j : IsClopen U := ⟨f,isOpen_interior.connectedComponentIn⟩
  have k : (4:ℂ) ∈ U := by rw [j.eq_univ ⟨x,m⟩];exact mem_univ _
  have b : ‖(4:ℂ)‖ ≤ 2 := interior_subset (v k) 0
  norm_num at b
end
end MandelbrotArea.Faber.Pull
