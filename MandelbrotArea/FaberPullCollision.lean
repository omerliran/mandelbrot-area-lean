module

public import MandelbrotArea.FaberPullRadii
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
# Cost of meeting the critical value for the first time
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


/-- The cost of a first obstruction after j successful inverse steps. -/
@[expose] public def cost (c : ℂ) (j : ℕ) :=
  2 * ((j:ℝ)+2)^2 * Real.sqrt ‖(dyn c j)⁻¹‖

public lemma cost_nonneg (c : ℂ) (j : ℕ) : 0 ≤ cost c j := by
  unfold cost
  positivity

public lemma cost_sq (c : ℂ) (j : ℕ) :
    cost c j ^ 2 = 4 * ((j:ℝ)+2)^4 * ‖(dyn c j)⁻¹‖ := by
  rw [cost,mul_pow,Real.sq_sqrt (norm_nonneg _)]
  ring

public lemma cost_pos (a : Expanding c) (j : ℕ) : 0 < cost c j := by
  have h := norm_pos_iff.mpr (inv_ne_zero ((Periods.expanding_data a).1 j))
  unfold cost
  positivity

public lemma Branch.collision (p : 0 < R) (h : Branch c j w (radius R j) g)
    (v : g w = quad c y) (a : z ∈ ball w (radius R (j+1))) (e : g z = c) :
    dist (critical j c) w < 2*R ∧ ‖y‖ ≤ Real.sqrt R * cost c j := by
  obtain ⟨b,l⟩ := h.at_critical (ball_subset_ball (radius_step p j).le a) e
  refine ⟨b ▸ (mem_ball.mp a).trans_le (radius_le p _),?_⟩
  have d := stretch p h a
  rw [v,e,l,dist_eq_norm,quad,add_sub_cancel_right,norm_pow] at d
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (cost_nonneg _ _))
  rw [mul_pow,Real.sq_sqrt p.le,cost_sq]
  exact d.trans_eq (by ring)

/-- A visit that obstructs extension of an inverse branch along the given orbit. -/
@[expose] public def Hit (c : ℂ) (n : ℕ) (x : ℂ) (R : ℝ) : Prop :=
  ∃ j i : ℕ, n = i + 1 + j ∧ dist (critical j c) ((quad c)^[n] x) < 2*R ∧
    ‖(quad c)^[i] x‖ ≤ Real.sqrt R * cost c j
end
end MandelbrotArea.Faber.Pull
