module

public import MandelbrotArea.SmallSquareRoot
public import MandelbrotArea.EscapeReciprocal
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Choosing a consistent branch along an escape region

Keep the product of small square roots near one at distant
orbit points. The defining square equation restores the stronger
estimate after each change of endpoint.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

variable {f g : ℕ → ℂ}

variable {u v : ℂ} {R : ℝ}

@[expose] public def Lift (x : ℕ → ℂ) (p : ℂ) (R : ℝ) (u : ℂ) :=
  ∃ f, Good x f ∧ ∀ i, (f i)^2 = (x i-u)/(x i-p) ∧
    (4*R ≤ ‖x i-p‖ → ‖f i-1‖ ≤ 1/4)

public lemma product_small (l : ‖z-1‖ ≤ 1/4) (k : ‖w-1‖ ≤ 1/4)
    (e : ‖(z*w)^2-1‖ ≤ 1/4) : ‖z*w-1‖ ≤ 1/4 := by
  have l1 : ‖z‖ ≤ 5/4 := by
    have h := norm_sub_norm_le z 1; rw [norm_one] at h; linarith
  have t : ‖z*w-1‖ ≤ 1 := by
    have h := norm_add_le (z*(w-1)) (z-1)
    rw [show z*(w-1)+(z-1) = z*w-1 by ring,norm_mul] at h
    nlinarith [norm_nonneg z,norm_nonneg (w-1)]
  have q : 1 ≤ ‖z*w+1‖ := by
    have h := norm_sub_norm_le (2:ℂ) (-(z*w-1))
    rw [norm_neg,show (2:ℂ) - -(z*w-1) = z*w+1 by ring,Complex.norm_ofNat] at h
    linarith
  refine (le_mul_of_one_le_right (norm_nonneg _) q).trans ?_
  rw [← norm_mul,show (z*w-1)*(z*w+1) = (z*w)^2-1 by ring]
  exact e

public lemma Lift.step (a : Inside c x) (m : Esc c p) (k : Esc c u)
    (s : v ∈ ball p R) (small : ∀ i, 4*‖u-v‖ ≤ ‖x i-u‖) (l : Lift x p R u) :
    Lift x p R v := by
  obtain ⟨f,t,h⟩ := l
  have b := (Good.const x (u-v)).mul (Good.inverse a k)
  have j (i) : x i-u ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (a.ne k i)).symm
  have q (i) : x i-p ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (a.ne m i)).symm
  obtain ⟨g,o,y⟩ := b.root (fun i ↦ by
    rw [norm_mul,norm_inv,← div_eq_mul_inv,div_le_iff₀ (norm_pos_iff.mpr (j i))]
    linarith [small i])
  refine ⟨_,t.mul o,fun i ↦ ?_⟩
  have e : (f i*g i)^2 = (x i-v)/(x i-p) := by
    rw [mul_pow,(h i).1,(y i).1]
    have := j i
    have := q i
    field_simp
    ring
  refine ⟨e,fun d ↦ product_small ((h i).2 d) (y i).2 ?_⟩
  rw [e,show (x i-v)/(x i-p) - 1 = (p-v)/(x i-p) by
    have := q i; field_simp; ring,norm_div,div_le_iff₀ (norm_pos_iff.mpr (q i)),norm_sub_rev p]
  have y' := mem_ball.mp s
  rw [dist_eq_norm] at y'
  linarith

end
end MandelbrotArea.Periods.SummableOrbit
