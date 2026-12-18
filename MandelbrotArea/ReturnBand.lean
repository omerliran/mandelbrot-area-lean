module

public import MandelbrotArea.AdaptiveCoverage
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Detecting expansion without any angle condition

Read only the normalized critical distances in a block. Once the
first iterate is past, they must lie in a fixed annulus up to the
final return. No parameter derivative is tested.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Window.Good

variable {W : Window} {s u : ℂ}

public lemma partial_close (g : W.Good) (hs : ‖s‖ ≤ 3) (hu : ‖u‖ ≤ 12) :
    ‖W.beta s u - 1‖ ≤ 1/500 ∧ ‖W.alpha s u - 1‖ ≤ 1/500 := by
  have h (a b : ℂ) (m : ‖a‖ ≤ 1) (n : ‖b‖ ≤ 1) (e : a+b = 1) :
      ‖W.beta s u*a+W.alpha s u*b-1‖ ≤ 1/500 := by
    let f (z : ℂ) := W.err (s+z*a,u+z*b)
    have v : MapsTo f (ball 0 1) (closedBall (f 0) (1/500)) := by
      intro z hz
      have t := mem_ball_zero_iff.mp hz
      have i : ‖s+z*a‖ ≤ 4 := (norm_add_le _ _).trans (by
        rw [norm_mul]; nlinarith [norm_nonneg z])
      have j : ‖u+z*b‖ ≤ 16 := (norm_add_le _ _).trans (by
        rw [norm_mul]; nlinarith [norm_nonneg z])
      rw [mem_closedBall,dist_eq_norm]
      simp only [f,zero_mul,add_zero]
      apply (norm_sub_le _ _).trans
      linarith [g.approx _ _ i j,g.approx s u (by linarith) (by linarith)]
    have k (z : ℂ) : AnalyticAt ℂ f z :=
      (W.err_entire _).comp ((analyticAt_const.add (analyticAt_id.mul analyticAt_const)).prod
        (analyticAt_const.add (analyticAt_id.mul analyticAt_const)))
    have p := Complex.norm_deriv_le_div_of_mapsTo_ball
      (fun z _ ↦ (k z).differentiableAt.differentiableWithinAt) v zero_lt_one
    have d (x y : ℂ) : HasDerivAt (fun z : ℂ ↦ x+z*y) y 0 := by
      simpa using ((hasDerivAt_id' (0:ℂ)).mul_const y).const_add x
    have r : HasDerivAt f (W.beta s u*a+W.alpha s u*b-(a+b)) 0 :=
      (W.flat_dir s u a b).fun_sub ((d s a).fun_add (d u b))
    rwa [r.deriv,e,div_one] at p
  exact ⟨by simpa using h 1 0 (by simp) (by simp) (by simp),
    by simpa using h 0 1 (by simp) (by simp) (by simp)⟩

end Window.Good

/-- Positions at one parameter in an already normalized window. -/
public structure Annulus (W : Window) (s : ℂ) (m : ℕ) : Prop where
  good : W.Good
  inside : ‖s‖ ≤ 3
  length : 64 ≤ m
  range : ∀ i < m, 106/125 ≤ ‖W.Z s i‖ ∧ ‖W.Z s i‖ ≤ 13/5

namespace Annulus

variable {W : Window} {s : ℂ} {i m : ℕ} (r : Annulus W s m)
include r

public lemma square (h : i < m) : ‖W.Z s i^2‖ ≤ 12 := by
  rw [norm_pow]
  nlinarith [(r.range _ h).2,norm_nonneg (W.Z s i)]

public lemma factor (h : i < m) :
    42/25 ≤ ‖W.factor s i‖ ∧ ‖W.factor s i‖ ≤ 53/10 := by
  have t := (r.good.partial_bounds r.inside (r.square h)).2
  have p := r.range _ h
  rw [Window.factor,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  change 42/25 ≤ ‖W.alpha s (W.Z s i^2)‖ * (2*‖W.Z s i‖) ∧ _
  change _ ∧ ‖W.alpha s (W.Z s i^2)‖ * (2*‖W.Z s i‖) ≤ _
  have l := (r.good.partial_close r.inside (r.square h)).2
  have v := norm_sub_norm_le 1 (W.alpha s (W.Z s i^2))
  rw [norm_one,norm_sub_rev] at v
  constructor <;> nlinarith [p.1,p.2,t.2]

public lemma growth (h : i < m) :
    42/25 * ‖W.V s i‖ ≤ ‖W.V s (i+1)‖ := by
  rw [Window.V_next,norm_mul]
  exact mul_le_mul_of_nonneg_right (r.factor h).1 (norm_nonneg _)

public lemma V_pos (h : i ≤ m) : 0 < ‖W.V s i‖ := by
  induction i with
  | zero => exact r.good.vpos r.inside
  | succ i ih => exact lt_of_lt_of_le (mul_pos (by norm_num) (ih (Nat.le_of_succ_le h))) (r.growth h)

end Annulus

end
end MandelbrotArea.Periods.Renorm
