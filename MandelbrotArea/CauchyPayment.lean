module

public import MandelbrotArea.OrbitCauchy
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Paying for inverse disks with the atomic charge

The quarter theorem supplies a disk centered at the image point.
Every pole stays outside it, so its area pays for the value of
the atomic Cauchy transform there.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

public theorem pays (a : Inside c x) (u : Summable (fun i ↦ ‖b i‖)) :
    Pays c (transform x b) (weighted x b) univ := by
  intro g an inj sm es _
  let R := ‖deriv g 0‖/4
  have r0 : 0 ≤ R := by unfold R; positivity
  let Y := g '' ball 0 1
  have k : ball (g 0) R ⊆ Y := by simpa [R,Y] using koebe_quarter' an inj
  have m : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  have l (i : ℕ) : R ≤ dist (g 0) (x i) := by
    rw [dist_comm]
    by_contra! h
    obtain ⟨t,j,v⟩ := k (mem_ball.mpr h)
    exact a.ne (es t j) i (sub_eq_zero.mpr v)
  have v (i : ℕ) : dist (g 0) (x i) ≤ 8 := by
    rw [dist_eq_norm]
    linarith [norm_sub_le (g 0) (x i),sm _ m,a.norm i]
  let A := π * ‖deriv g 0‖^2
  have h (i : ℕ) :
      A * ‖b i / (g 0-x i)‖ ≤ 64 * (‖b i‖ * cost (x i) Y) := by
    have p : 0 < dist (g 0) (x i) := by
      rw [dist_eq_norm]; exact norm_pos_iff.mpr (a.ne (es _ m) i)
    have t := local_cost p (v i) (l i) k
    rw [area _ r0,dist_eq_norm] at t
    unfold R at t
    rw [norm_div]
    unfold A
    convert mul_le_mul_of_nonneg_left t (show 0 ≤ 16 * ‖b i‖ by positivity) using 1 <;> ring
  have t := (terms a u (es _ m)).norm
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm t)
    (show 0 ≤ A by unfold A; positivity)).trans ?_
  have l' := (t.mul_left A).tsum_le_tsum h ((weights x u Y).mul_left 64)
  rw [tsum_mul_left,tsum_mul_left] at l'
  exact l'

public theorem zero (a : c ∈ M) (f : Inside c x) (u : Summable (fun i ↦ ‖b i‖))
    (inv : ∀ y, Esc c y → transform x b y + transform x b (-y) =
      (2*y)^2 * transform x b (quad c y)) (lo : 3 < ‖w‖) (hi : ‖w‖ < 4) :
    transform x b w = 0 :=
  vanishing a (weighted_charge x u) (pays f u) inv lo hi

end
end MandelbrotArea.Periods.SummableOrbit
