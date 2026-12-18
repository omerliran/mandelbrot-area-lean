module

public import MandelbrotArea.HeightTest
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The orbit order implies the sharp height cutoff

Control the first part of the normalized interval by a secant.
Use the curvature bounds on the remaining two parts. The cut depends
on the third visit, and both alternatives imply a contradiction.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

variable {j : ℕ} {t : ℝ}

namespace Shape

variable (d : Shape j t) (h : Turns t) (l : 42/100 ≤ ratio j t)
include d h l

private lemma third_range :
    F j t (ratio j t ^ 2) ∈ Icc (638/1000:ℝ) (3/4) := by
  constructor
  · apply (mul_le_mul_iff_right₀ d.pos).mp
    rw [d.unit_height,← mul_pow,d.bending.toSimple.ratio_eq,mul_comm (p j t)]
    exact d.near_height h finish
  · have k := mul_le_mul (add_le_add_right l 1) (pow_le_pow_left₀ (by norm_num) l 2)
      (sq_nonneg _) (by linarith)
    linarith [d.bending.drop h]

private lemma separated {x k : ℝ} (f : F j t (ratio j t ^ 2) = x)
    (u : k ∈ Icc (35/100:ℝ) (46/100)) (w : k ≤ x^2) :
    1 + ratio j t - (1-x)*k/ratio j t^2 - 41/100*(x^2-k)^2 ≤
      F j t (x^2) + ratio j t + V j t (x^2)*(x^2-k) := by
  have s := d.bending.toSimple
  have r := d.bending.coarse h
  have b : x ∈ Icc (638/1000:ℝ) (3/4) := f ▸ d.third_range h l
  have a : x^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [b.1,b.2]⟩
  have g : k ∈ Icc (0:ℝ) 1 := ⟨by linarith [u.1],by linarith [u.2]⟩
  have z := d.secant (s.ratio_input h) g (by nlinarith [u.1])
  rw [f] at z
  have t := (le_div_iff₀ (sq_pos_of_pos (s.head h).1)).mpr z
  have e := d.V_reverse g a w
  have m : V j _ k ≤ 185/100 :=
    (d.V_anti (left_mem_Icc.mpr zero_le_one) g g.1).trans (by
      rw [V,mul_zero]; exact d.coarse_slope h)
  linarith [mul_le_mul_of_nonneg_right m (sq_nonneg (x^2-k)),sq_nonneg (x^2-k)]

public theorem jump : 442/1000 ≤ ratio (j+1) t := by
  let x := F j t (ratio j t ^ 2)
  have b : x ∈ Icc (638/1000:ℝ) (3/4) := d.third_range h l
  obtain ⟨k,u,w,q⟩ := cut b.1 b.2
  have a : x^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [b.1,b.2]⟩
  have g : V j t (x^2)*gain x ≤ F j t (x^2) + ratio j t := by
    have v := d.V_drop a (right_mem_Icc.mpr zero_le_one) a.2
    rw [at_one,sub_neg_eq_add] at v
    exact v
  have e := pass_test b.2 b.1 l (d.bending.coarse h).le u.1 w q g
    (d.separated h l rfl u (sub_nonneg.mp w.1))
  unfold x at e
  rw [d.bending.twice h] at e
  apply (mul_le_mul_iff_right₀ (d.bending.head h).1).mp
  linarith

omit l in
public theorem sharp : ratio j t < 42/100 :=
  lt_of_not_ge fun e ↦ (d.coarse_twice h).not_ge (d.jump h e)

end Shape

public theorem Turns.itinerary (h : Turns t) : Itinerary t := by
  have all (j : ℕ) : History j t ∧ 0 < p j t := by
    induction j with
    | zero => exact ⟨by intro i k; omega,by simpa [p,G] using h.positive⟩
    | succ j ih =>
      have d := ih.1.control ih.2
      have a := d.bending.sign h
      exact ⟨ih.1.succ ih.2 ⟨a.le,(div_le_iff₀ d.pos).mp (d.sharp h).le⟩,a⟩
  intro j
  have b := (all (j+1)).1 j (Nat.lt_succ_self j)
  exact ⟨b.1,b.2.bound⟩

public theorem Itinerary.turns (d : Itinerary t) : Turns t := by
  intro j
  rw [abs_of_pos (d (j+1)).1,abs_of_pos (d j).1]
  have m := ((d.controls j).location (d.steps j) finish).1
  exact ⟨d.decrease j,lt_of_lt_of_le (by linarith [(d j).1,(d j).2]) (le_abs_self _)⟩

public theorem turns_iff : Turns t ↔ Itinerary t := ⟨Turns.itinerary,Itinerary.turns⟩

end
end MandelbrotArea.Periods.Doubling
