module

public import MandelbrotArea.FaberPullInteriorRecord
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
# Nondegenerate derivatives and inverse images at returns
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


public theorem all_good (a : Regular c) (h : x ∈ interior (body c)) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ∀ n : ℕ, Good c n x R := by
  obtain ⟨ε,p,l⟩ := avoids a h
  obtain ⟨R,d,b,q⟩ := clear_radius a p
  exact ⟨R,d,b,fun _ ↦ clear a d fun i _ ↦ q.trans_le (l i)⟩

public theorem interior_lower (a : Regular c) (h : x ∈ interior (body c)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ n : ℕ, ρ ≤ ‖deriv ((quad c)^[n]) x‖ := by
  obtain ⟨R,p,l,q⟩ := all_good a h
  refine ⟨R/6,by positivity,fun n ↦ ?_⟩
  obtain ⟨g,d,b⟩ := q n
  have m := congrArg norm (d.inverse (mem_ball_self p))
  rw [norm_mul,b,norm_one] at m
  have u : ‖(quad c)^[n] x‖+R ≤ 3 :=
    (add_le_add (show ‖(quad c)^[n] x‖ ≤ 2 from interior_subset h n) l).trans (by norm_num)
  have e := mul_le_mul_of_nonneg_left (d.deriv_upper a.mem u p)
    (norm_nonneg (deriv ((quad c)^[n]) x))
  rw [m,← mul_div_assoc,le_div_iff₀ p] at e
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 6)).mpr (by linarith only [e])

public lemma return_cover (g : Branch c n ((quad c)^[n] x) R f)
    (p : 0 < R) (u : f ((quad c)^[n] x) = x) (b : ‖deriv ((quad c)^[n]) x‖ ≤ 2) :
    ball x (R/8) ⊆ f '' ball ((quad c)^[n] x) R := by
  have m := congrArg norm (g.inverse (mem_ball_self p))
  rw [norm_mul,u,norm_one] at m
  have j := mul_le_mul_of_nonneg_right b (norm_nonneg (deriv f ((quad c)^[n] x)))
  rw [m] at j
  have l := g.cover
  rw [u] at l
  exact (ball_subset_ball (by linarith only [mul_le_mul_of_nonneg_left j p.le] :
    R / 8 ≤ _)).trans l
end
end MandelbrotArea.Faber.Pull
