module

public import MandelbrotArea.RadialSumPackingHeights
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound

/-!
# Disjoint disks along all external rays and times
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Packing
open MandelbrotArea.Periods.Renorm.Access
open Julia Expansion
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h P Q : ℕ}
  {r R t s d ε M₀ B D C δ τ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ} {W : ℕ → ℂ}

@[expose] public def pad (w : ℂ) (t : ℝ) := ball (node w t) (t/8192)

public lemma room (u : ‖w‖ = 1) (p : 0 < t) (q : t ≤ 1/2) :
    ball (node w t) (t/4) ⊆ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} := by
  intro z h
  have a := norm_sub_norm_le z (node w t)
  have b := norm_sub_norm_le (node w t) z
  rw [← dist_eq_norm,amplitude u] at a
  rw [← dist_eq_norm,dist_comm,amplitude u] at b
  rw [mem_ball] at h
  obtain ⟨l,r⟩ := exp_range p.le q
  constructor <;> linarith

public lemma pad_room (u : ‖w‖ = 1) (p : 0 < t) (q : t ≤ 1/2) :
    pad w t ⊆ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} :=
  (ball_subset_ball (by linarith : t/8192 ≤ t/4)).trans (room u p q)

public lemma radial_separation (a : ‖w‖ = 1) (b : ‖v‖ = 1) (p : 0 < s)
    (l : s ≤ t*ratio) (q : t ≤ 1/2) : Disjoint (pad w s) (pad v t) := by
  have j := pos_of_mul_pos_left (p.trans_le l) ratio_pos.le
  have h := l.trans (mul_le_of_le_one_right j.le ratio_small.le)
  have k := (exp_increment p.le h q).1
  have D := norm_sub_norm_le (node w s) (node v t)
  rw [amplitude a,amplitude b,← dist_eq_norm] at D
  rw [Set.disjoint_left]
  intro z x y
  have u := dist_triangle (node w s) z (node v t)
  rw [dist_comm (node w s) z] at u
  unfold pad at x y
  linarith only [u,D,k,mem_ball.mp x,mem_ball.mp y,l,mul_le_mul_of_nonneg_left ratio_upper j.le,j]

public lemma angular_separation (p : 0 < t) (q : t ≤ 1/2) (l : t ≤ dist w v) :
    Disjoint (pad w t) (pad v t) := by
  have D : t/2 ≤ dist (node w t) (node v t) := by
    rw [dist_eq_norm,node,node,← mul_sub,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,← dist_eq_norm]
    nlinarith [mul_le_mul (show 1/2 ≤ Real.exp (-t) by linarith [Real.add_one_le_exp (-t)])
      l p.le (Real.exp_pos _).le]
  rw [Set.disjoint_left]
  intro z x y
  have u := dist_triangle (node w t) z (node v t)
  rw [dist_comm (node w t) z] at u
  unfold pad at x y
  linarith only [u,D,p,mem_ball.mp x,mem_ball.mp y]

end Packing

end
end MandelbrotArea.Periods.Renorm
