module

public import MandelbrotArea.Sensitivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Locating a parameter from its itinerary and the next return

If a block follows the expanding itinerary, and its final critical
return times the dynamical derivative is bounded by 5/2, then the
parameter belongs to the next window. This is a converse to nesting.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

private lemma rate {m : ℕ} (l : 64 ≤ m) {d : ℝ} (sm : d ≤ 5*((3/10:ℝ)^m)^2) :
    4*d/(radius m)^2 ≤ (10/3:ℝ)^m/1000 := by
  have z : 0 < (3/10:ℝ)^m := by positivity
  have f := zoom_error l z le_rfl
  have p := radius_pos m
  rw [show (10/3:ℝ)=(3/10)⁻¹ by norm_num,inv_pow]
  set x := (3/10:ℝ)^m
  have t : 800000*x^3 ≤ (radius m)^2 := by
    field_simp at f
    linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right sm z.le,show 0 ≤ x^3 by positivity]

namespace Step

variable {W : Window} (A : Step W) {w : ℂ}
variable (p : W.Visit A.m w) (b : ‖W.V w (A.m+1)‖*‖W.spine w 0 (A.m+1)‖ ≤ 5/2)

include p b in
public lemma coarse :
    ‖w-A.s‖ ≤ 5*((3/10:ℝ)^A.m)^2 := by
  have h := p.separation A.land.visit A.good (by have := A.long; omega)
  rw [A.land.finish,sub_zero] at h
  have v := mul_le_mul_of_nonneg_right (p.V_large A.good) (norm_nonneg (W.spine w 0 (A.m+1)))
  rw [show (3/10:ℝ)=(10/3)⁻¹ by norm_num,inv_pow,inv_pow]
  have u : 0 < (10/3:ℝ)^A.m := by positivity
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h u.le]

public lemma local_estimates (sm : ‖w-A.s‖ ≤ 5*((3/10:ℝ)^A.m)^2) :
    99/100*‖W.V A.s (A.m+1)‖ ≤ ‖W.V w (A.m+1)‖ ∧
    99/100*‖W.U A.s (A.m+1)‖*‖w-A.s‖ ≤ ‖W.spine w 0 (A.m+1)‖ := by
  have z : 0 < (3/10:ℝ)^A.m := by positivity
  have d : ‖w-A.s‖ < radius A.m := by linarith [zoom_room A.long z le_rfl,sq_nonneg ((3/10:ℝ)^A.m)]
  have h := rate A.long sm
  have v := A.variation d
  have t := A.taylor d
  rw [add_sub_cancel] at v t
  have e := A.land.visit.V_large A.good
  have u := A.land.visit.U_large A.good
  constructor
  · have l := norm_sub_norm_le (W.V A.s (A.m+1)) (W.V w (A.m+1))
    rw [norm_sub_rev] at l
    linarith [norm_nonneg (W.V w (A.m+1))]
  · have l := norm_sub_norm_le (W.U A.s (A.m+1)*(w-A.s)) (W.spine w 0 (A.m+1))
    rw [norm_sub_rev,norm_mul] at l
    have e' : 4*‖w-A.s‖/(radius A.m)^2 ≤ ‖W.U A.s (A.m+1)‖/200 := by linarith
    have a := mul_le_mul_of_nonneg_right e' (norm_nonneg (w-A.s))
    rw [div_mul_eq_mul_div] at a
    have k : 4*‖w-A.s‖*‖w-A.s‖/(radius A.m)^2 = 2*(2*‖w-A.s‖^2/(radius A.m)^2) := by ring
    rw [k] at a
    linarith [mul_nonneg (norm_nonneg (W.U A.s (A.m+1))) (norm_nonneg (w-A.s))]

include p b in
public theorem locate : W.param w ∈ A.child.box := by
  obtain ⟨a,q⟩ := A.local_estimates (A.coarse p b)
  have t := (mul_le_mul a q (by positivity) (norm_nonneg _)).trans b
  have d : ‖W.V A.s (A.m+1)‖*‖W.U A.s (A.m+1)‖*‖w-A.s‖ ≤ 3 := by linarith
  refine ⟨(w-A.s)/A.τ,mem_closedBall_zero_iff.mpr ?_,?_⟩
  · rw [norm_div,τ,ρ,norm_div,norm_inv,div_div_eq_mul_div,div_inv_eq_mul]
    linarith
  · rw [A.param_child,mul_div_cancel₀ _ A.tau_ne,add_sub_cancel]

end Step

end
end MandelbrotArea.Periods.Renorm
