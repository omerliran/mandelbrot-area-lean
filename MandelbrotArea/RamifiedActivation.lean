module

public import MandelbrotArea.RamifiedPost
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Forcing a critical value away from a marked preimage at the next step
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

open Expansion

public lemma root_distance (p : 0 < R) (t : 16*‖critical q x‖ ≤ R)
    (d : ∀ i < q, R ≤ dist (critical i x) (critical q x)) :
    ∃ y, (quad x)^[q] y = 0 ∧
      dist x y * ‖mulAt x y q‖ ≤ 32 * ‖critical q x‖ ∧
      ∀ z, ((quad x)^[q] z = 0 ∧ z ≠ y) ∨ R ≤ dist ((quad x)^[q] z) (critical q x) →
      R * dist x y ≤ 8 * ‖critical q x‖ * dist x z := by
  obtain ⟨g,h,k⟩ := land p (critical_eq q x).symm d
  let u := -critical q x / (R:ℂ)
  have j : R*‖u‖ = ‖critical q x‖ := by
    unfold u
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg p.le,mul_div_cancel₀ _ p.ne']
  have w : ‖u‖ ≤ 1/16 := by
    apply le_of_mul_le_mul_left _ p
    linarith only [j,t]
  have m : u ∈ disk := mem_ball_zero_iff.mpr (by linarith only [w])
  have e : (quad x)^[q] (g u) = 0 := by
    rw [h.solves u m,show u = -critical q x / (R:ℂ) from rfl,mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr p.ne'),add_neg_cancel]
  have v := (physical_growth h.ana h.inj
    (z := u) (by rw [dist_zero_right]; linarith only [w])).1
  rw [dist_zero_right,k,dist_comm] at v
  refine ⟨g u,e,?_,?_⟩
  · have l := (Univalent.reverse_growth h.ana h.inj (mem_ball_zero_iff.mp m)).2
    have a : ‖deriv g 0‖ ≤ 16 * ‖deriv g u‖ := by
      linarith only [l,mul_le_mul_of_nonneg_right w (norm_nonneg (deriv g 0)),
        norm_nonneg (deriv g u)]
    have b := v.trans (mul_le_mul_of_nonneg_left a (by positivity))
    refine (mul_le_mul_of_nonneg_right b (norm_nonneg (mulAt x (g u) q))).trans ?_
    apply le_of_eq
    linear_combination 32*‖u‖*(h.slope m) + 32*j
  intro z b
  have a : ‖deriv g 0‖/4 ≤ dist x z := by
    by_contra! l
    rw [← k,dist_comm] at l
    obtain ⟨w,i,rfl⟩ := koebe_quarter h.ana h.inj (mem_ball.mpr l)
    rcases b with ⟨b,y⟩|d
    · apply y
      rw [h.solves w i] at b
      rw [h.solves u m] at e
      rw [mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne') (add_left_cancel (b.trans e.symm))]
    rw [h.solves w i,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg p.le] at d
    exact d.not_gt (mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp i))
  have r : dist x (g u) ≤ 8*‖u‖*dist x z := by
    linarith only [v,mul_le_mul_of_nonneg_left a (norm_nonneg u)]
  refine (mul_le_mul_of_nonneg_left r p.le).trans ?_
  rw [← j]
  exact le_of_eq (by ring)

public theorem activated (w' : 0 < ‖w‖) (h : 1 ≤ K)
    (m : ∀ i < q, (256*K+2)*‖w‖ ≤ ‖critical i x‖)
    (e : (quad x)^[q+1] w = 0) (l : 128 < ‖mulAt x w (q+1)‖)
    (o : ∀ y, (quad x)^[q] y = 0 → y ≠ quad x w →
      dist x (quad x w) ≤ K * dist x y) : 2*‖w‖ ≤ ‖critical q x‖ := by
  by_contra! v
  have k := one_pos.trans_le h
  have r := mul_le_mul_of_nonneg_right h w'.le
  have f (i) (u : i < q) : (256*K)*‖w‖ ≤ dist (critical i x) (critical q x) := by
    have d := dist_triangle (critical i x) (critical q x) 0
    rw [dist_zero_right,dist_zero_right] at d
    linarith only [v,d,m i u]
  obtain ⟨y,t,s,b⟩ := root_distance (by positivity : 0 < (256*K)*‖w‖)
    (by linarith only [v,r,w']) f
  rw [iterate_succ_apply] at e
  rcases eq_or_ne (quad x w) y with rfl|j
  · rw [offset_sq] at s
    rw [first_weight] at l
    linarith only [mul_lt_mul_of_pos_right l w',s,v]
  have d := b _ (.inl ⟨e,j⟩)
  have a := o _ t j.symm
  rw [offset_sq] at a d
  linarith only [d,mul_le_mul_of_nonneg_right a w'.le,
    mul_lt_mul_of_pos_right v (sq_pos_of_pos w'),pow_pos w' 3]

end
end MandelbrotArea.Periods.Ramified
