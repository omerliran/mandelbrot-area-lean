module

public import MandelbrotArea.FaberPullBranch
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
# Extending an inverse orbit by one quadratic preimage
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


public lemma analytic_square (d : AnalyticOnNhd ℂ g (ball w R))
    (p : 0 < R) (e : ∀ z ∈ ball w R, g z ≠ c) (b : g w = quad c y) :
    ∃ h, AnalyticOnNhd ℂ h (ball w R) ∧ h w = y ∧
      ∀ z ∈ ball w R, quad c (h z) = g z := by
  have a : AnalyticOnNhd ℂ (fun z ↦ g z - c) (ball w R) :=
    fun z m ↦ (d _ m).sub analyticAt_const
  obtain ⟨h,u,_,l⟩ := a.exists_root (fun z m ↦ sub_ne_zero.mpr (e z m)) (by decide : 2 ≠ 0)
  have q (z) (m : z ∈ ball w R) : quad c (h z) = g z := by
    change h z ^ 2 + c = _
    rw [← l z m,sub_add_cancel]
  have r : h w ^ 2 = y ^ 2 := add_right_cancel (show h w ^ 2 + c = y ^ 2 + c from
    (q w (mem_ball_self p)).trans b)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp r with v|v
  · exact ⟨h,u,v,q⟩
  refine ⟨fun z ↦ -h z,fun z m ↦ (u _ m).neg,by simp only [v,neg_neg],fun z m ↦ ?_⟩
  change (-h z)^2 + c = _
  rw [neg_sq]
  exact q z m

public lemma Branch.lift (a : Branch c n w R g) (p : 0 < r) (q : r ≤ R)
    (e : ∀ z ∈ ball w r, g z ≠ c) (b : g w = quad c y) :
    ∃ h, Branch c (n+1) w r h ∧ h w = y := by
  have h := a.trim (ball_subset_ball q)
  obtain ⟨f,d,j,v⟩ := analytic_square h.analytic p e b
  refine ⟨f,⟨d,fun z m ↦ ?_⟩,j⟩
  rw [iterate_succ_apply,v z m,h.right z m]

public lemma Branch.ne_zero (a : Branch c (n+1) w R g) (p : z ∈ ball w R) :
    g z ≠ 0 := by
  intro e
  have m := a.inverse p
  have l := (iterate_entire c n _ (mem_univ _)).differentiableAt.hasDerivAt.comp
    (g z) (quad_deriv c (g z))
  rw [iterate_succ,l.deriv,e] at m
  simp at m
end
end MandelbrotArea.Faber.Pull
