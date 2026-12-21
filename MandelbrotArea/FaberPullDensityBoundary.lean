module

public import MandelbrotArea.FaberPullAreaOften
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
# Shrinking of inverse disks at points outside the interior
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods (ThickAt thick_ae)
open Periods.Renorm.Tip (bounded_of)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


/-- At a point outside the interior, the radius on which n iterates
remain bounded is eventually smaller than any fixed positive number. -/
public theorem escapes_near (a : c ∈ M) (h : x ∉ interior (body c)) (p : 0 < r) :
    ∃ z ∈ ball x r, ∃ i : ℕ, 3 < ‖(quad c)^[i] z‖ := by
  by_contra! b
  apply h
  refine mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (ball_mem_nhds x p) fun z m ↦ ?_)
  exact bounded_of (B:=3) a (b z m)

public lemma outside_forward (a : c ∈ M) (h : x ∉ interior (body c)) (n : ℕ) :
    (quad c)^[n] x ∉ interior (body c) := by
  intro v
  have u := (iterate_entire c n x (mem_univ _)).continuousAt
  apply h
  rw [mem_interior_iff_mem_nhds]
  refine mem_of_superset (u.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp v)) fun z e ↦ ?_
  have d : (quad c)^[n] z ∈ body c := e
  apply bounded_of (B:=3) a
  intro i
  rcases le_total i n with q|q
  · exact before a q ((show ‖(quad c)^[n] z‖ ≤ 2 from d 0).trans (by norm_num))
  have j : ‖(quad c)^[i-n] ((quad c)^[n] z)‖ ≤ 2 := d _
  rw [← iterate_add_apply,Nat.sub_add_cancel q] at j
  exact j.trans (by norm_num)

public theorem shrink (a : c ∈ M) (e : x ∈ body c) (h : x ∉ interior (body c))
    (b : R ≤ 1) (d : 0 < δ) :
    ∀ᶠ n in atTop, ∀ g, Branch c n ((quad c)^[n] x) R g → g ((quad c)^[n] x) = x →
      R * ‖deriv g ((quad c)^[n] x)‖ < δ := by
  obtain ⟨z,l,i,m⟩ := escapes_near a h (show 0 < δ/4 by positivity)
  filter_upwards [eventually_ge_atTop i] with n u g f v
  by_contra! t
  have q : z ∈ ball (g ((quad c)^[n] x)) (R * ‖deriv g ((quad c)^[n] x)‖ / 4) := by
    rw [v]
    exact ball_subset_ball (by linarith only [t] : δ/4 ≤ _) l
  obtain ⟨w,k,rfl⟩ := f.cover q
  apply m.not_ge
  apply before a u
  rw [f.right _ k]
  have s := dist_triangle w ((quad c)^[n] x) 0
  rw [dist_zero_right,dist_zero_right] at s
  linarith only [s,mem_ball.mp k,b,show ‖(quad c)^[n] x‖ ≤ 2 from e n]
end
end MandelbrotArea.Faber.Pull
