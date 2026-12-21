module

public import MandelbrotArea.FaberPullCollision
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
# A full inverse disk or an exponentially close earlier return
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


public lemma proceed (p : 0 < R) (a : n = i+j)
    (h : Branch c j ((quad c)^[n] x) (radius R j) g)
    (u : g ((quad c)^[n] x) = (quad c)^[i] x) :
    Good c n x R ∨ Hit c n x R := by
  induction i generalizing j g with
  | zero =>
    rw [Nat.zero_add] at a
    subst j
    exact Or.inl ⟨g,h.trim (ball_subset_ball (radius_ge p n)),u⟩
  | succ i ih =>
    rw [iterate_succ_apply'] at u
    by_cases b : ∀ z ∈ ball ((quad c)^[n] x) (radius R (j+1)), g z ≠ c
    · obtain ⟨f,d,v⟩ := h.lift (radius_pos p _) (radius_step p j).le b u
      exact ih (by omega) d v
    push Not at b
    obtain ⟨z,m,e⟩ := b
    exact Or.inr ⟨j,i,a,h.collision p u m e⟩

public theorem alternative (c : ℂ) (n : ℕ) (x : ℂ) (p : 0 < R) :
    Good c n x R ∨ Hit c n x R :=
  proceed (g:=id) p (Nat.add_zero n).symm ⟨analyticOnNhd_id,fun _ _ ↦ rfl⟩ rfl
end
end MandelbrotArea.Faber.Pull
