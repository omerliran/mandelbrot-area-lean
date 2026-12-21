module

public import MandelbrotArea.FaberPullDensityBoundary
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
# An omitted disk pulls back to a comparably distant omitted disk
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


public lemma Branch.movement (h : Branch c n w R g) (m : dist z w < R/2) :
    dist (g w) (g z) ≤ 2*(R * ‖deriv g w‖) ∧
    dist (g w) (g z) ≤ 8*R * ‖deriv g z‖ := by
  have s := dist_nonneg (x:=z) (y:=w)
  have p : 0 < R := by linarith only [s,m]
  constructor
  · rw [dist_comm]
    apply (forward_growth h.analytic h.inj m).trans
    exact ((mul_le_mul_of_nonneg_left m.le (by positivity :
      0 ≤ 4*‖deriv g w‖))).trans_eq (by ring)
  have l := reverse_growth h.analytic h.inj
    (mem_ball.mpr (show dist z w < R by linarith only [m,p]))
  have q : 1/2 ≤ 1-dist z w/R := by
    linarith only [(div_lt_iff₀ p).mpr (show dist z w < 1/2*R by linarith only [m])]
  exact l.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<(1/2)^2)
    (pow_le_pow_left₀ (by norm_num) q 2)).trans_eq (by ring))

public lemma Branch.hole (h : Branch c n w R g) (s : ball z r ⊆ ball w R)
    (q : ball z r ⊆ (body c)ᶜ) : ball (g z) (r * ‖deriv g z‖ / 4) ⊆ (body c)ᶜ := by
  intro x t v
  obtain ⟨y,l,rfl⟩ := (h.trim s).cover t
  have d : (quad c)^[n] (g y) ∈ body c := forward v n
  rw [h.right _ (s l)] at d
  exact q l d

public lemma relative_hole {K : ℕ} (h : Branch c n w R g) (m : dist z w < R/2)
    (d : 0 < r) (b : r ≤ R/2) (u : 32 * R < K*r)
    (q : ball z r ⊆ (body c)ᶜ) :
    dist (g w) (g z) / K < r*‖deriv g z‖/4 ∧
    ball (g z) (r * ‖deriv g z‖ / 4) ⊆ (body c)ᶜ := by
  have p := d.trans_le b
  have t : z ∈ ball w R := mem_ball.mpr (by linarith only [p,m])
  have j : 0 < (K:ℝ) := pos_of_mul_pos_left (by linarith only [u,p] :
    (0:ℝ) < K*r) d.le
  refine ⟨(div_lt_iff₀ j).mpr ((h.movement m).2.trans_lt ?_),h.hole ?_ q⟩
  · linarith only [mul_lt_mul_of_pos_right u (h.positive t)]
  intro y l
  rw [mem_ball]
  linarith only [dist_triangle y z w,mem_ball.mp l,b,m]
end
end MandelbrotArea.Faber.Pull
