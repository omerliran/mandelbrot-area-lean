module

public import MandelbrotArea.FiniteWalk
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
# Translating a vertex by a closest marked point

Zero is also a shift candidate. Clearance is imposed only at the
other punctures, so the chain is allowed to start at zero.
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

@[expose] public def unit (m : ℕ) := 1/scale m

public lemma unit_pos (m : ℕ) : 0 < unit m := one_div_pos.mpr (scale_pos m)

public lemma unit_succ (m : ℕ) : unit (m+1) = unit m/2 := by
  rw [unit,unit,scale_succ]
  ring

public lemma unit_small (m : ℕ) : unit m ≤ scale m :=
  (one_div_le_one_div_of_le one_pos (scale_one m)).trans (by simpa using scale_one m)

public structure Clear (S : Set (ℂ → ℂ)) (b : ℂ) (m : ℕ) (w : ℂ) : Prop where
  size : ‖w‖ ≤ scale m
  away : ∀ Z ∈ S, Z ≠ 0 → unit m ≤ dist w (Z b)

public structure Shift (S : Set (ℂ → ℂ)) (b x w z : ℂ) : Prop where
  marked : ∃ Y ∈ S, (∀ Z ∈ S, dist w (Y b) ≤ dist w (Z b)) ∧ z = w + (Y x-Y b)

public lemma exists_shift (h : Frame S b R) (f : S.Finite) (x : ℂ) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ ∀ w, Shift S b x w (g w) := by
  have k (w : ℂ) : ∃ z, Shift S b x w z ∧ (w = 0 → z = 0) := by
    by_cases d : w = 0
    · subst w
      exact ⟨0,⟨0,h.zero,by simp,by simp⟩,fun _ ↦ rfl⟩
    obtain ⟨Y,y,t⟩ := f.toFinset.exists_min_image (fun Z ↦ dist w (Z b))
      ⟨0,f.mem_toFinset.mpr h.zero⟩
    exact ⟨_,⟨Y,f.mem_toFinset.mp y,fun _ u ↦ t _ (f.mem_toFinset.mpr u),rfl⟩,
      fun j ↦ (d j).elim⟩
  choose g y w using k
  exact ⟨g,w _ rfl,y⟩

namespace Hop
variable (h : Hop S b x m R)
include h

omit h in
public lemma picked (d : Clear S b m w) (e : dist w z ≤ dist w 0) :
    ‖z‖ ≤ 4*scale m := by
  rw [dist_zero_right] at e
  have v := dist_triangle_left z 0 w
  rw [dist_zero_right,dist_zero_right] at v
  linarith only [v,e,d.size,scale_pos m]

public lemma offset (d : Clear S b m w) (s : Shift S b x w z) :
    1000*dist z w ≤ scale m := by
  obtain ⟨Y,y,u,rfl⟩ := s.marked
  rw [dist_eq_norm,add_sub_cancel_left,← dist_eq_norm]
  exact h.shift y (picked d (u _ h.src.zero))

end Hop

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
