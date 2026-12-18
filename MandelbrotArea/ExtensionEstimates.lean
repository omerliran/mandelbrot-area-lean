module

public import MandelbrotArea.RealExtension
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
# Size of two inverse images

At a doubled level the target radius is 19/20 of the old height.
The image of the first real pullback lies in the domain of the
second pullback with room to spare.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

variable {j : ℕ} {t L T R x : ℝ}

namespace Itinerary
variable (d : Itinerary t)
include d

public theorem low (j : ℕ) : 1/5 ≤ ratio j t := by
  have s := d.controls j
  have h := d.controls (j+1)
  have q := s.fraction (d.steps j)
  have u := (h.m0 (d.steps (j+1))).1
  rw [m,show G j t 0 = p j t from rfl,← s.ratio_eq] at u
  by_contra! l
  have v : p j t*m j t (p j t^2) ≤ 6/5 := by linarith [s.endpoints.2.2.2]
  have a := mul_le_mul (s.m0 (d.steps j)).2 v
    (mul_pos s.pos (s.slope _ finish)).le (by norm_num)
  linarith [mul_le_mul_of_nonneg_left a q.1]

public theorem lower (j : ℕ) : 1/5 * p j t ≤ p (j+1) t :=
  (le_div_iff₀ (d j).1).mp (d.low _)

public theorem target_scale (j : ℕ) : 9/4 * p (j+1) t ≤ 19/20 * p j t := by
  linarith [(d j).1,(d j).2]

public lemma sign (j : ℕ) : G j t (p j t^2*(9/10)) < 0 := by
  have v := d.controls j
  have h := v.secant (by norm_num : (9/10:ℝ) ∈ Icc (0:ℝ) 1)
    (right_mem_Icc.mpr zero_le_one) (by norm_num)
  rw [Shape.at_one] at h
  rw [← v.unit_height]
  exact mul_neg_of_pos_of_neg v.pos (by linarith [d.low j])

end Itinerary

namespace Extension

private lemma square_estimate {p q R w Y : ℝ} (l : 0 < p) (a : p^2 < w)
    (r : 9/4*p ≤ R) (b : p/5 ≤ q) (b' : q ≤ R) (m : 93/100 ≤ p*Y)
    (h : Y*(w-p^2)*(R-19/20*p) ≤ (19/20*p-q)*(R-q)) :
    w < (31/20*p)^2 := by
  have s : 0 < R-19/20*p := by linarith
  have t : R-q ≤ 8/5*(R-19/20*p) := by linarith
  have y := sub_nonneg.mpr b'
  have x := mul_le_mul (show 19/20*p-q ≤ 3/4*p by linarith) t y (by positivity)
  have g : Y*(w-p^2) ≤ 6/5*p := by
    apply (mul_le_mul_iff_left₀ s).mp
    linarith
  linarith [mul_le_mul_of_nonneg_left g l.le,mul_le_mul_of_nonneg_right m (sub_nonneg.mpr a.le),
    sq_pos_of_pos l]

private lemma left_estimate {p R w y Y : ℝ} (l : 0 < p) (a : y < 0)
    (r : 9/4*p ≤ R) (q : w < 31/20*p) (m : 6/5 ≤ p*Y)
    (h : Y*(-y)*(R-w) ≤ (w-p)*(R-p)) :
    -(19/20*p)^2 < y := by
  have s : 0 < R-w := by linarith
  have t : R-p ≤ 9/5*(R-w) := by linarith
  have x := mul_le_mul (show w-p ≤ 11/20*p by linarith) t
    (show 0 ≤ R-p by linarith) (by positivity)
  have g : Y*(-y) ≤ 99/100*p := by
    apply (mul_le_mul_iff_left₀ s).mp
    linarith
  linarith [mul_le_mul_of_nonneg_left g l.le,mul_le_mul_of_nonneg_right m (neg_nonneg.mpr a.le),
    sq_pos_of_pos l]

end Extension

namespace Extension
variable (d : Extension t j L T R) (v : Itinerary t)
include d v

public lemma root_upper (hx : x ∈ Ioo L T) (h : G j t x = -(19/20*p j t)) :
    x < (31/20*p j t)^2 := by
  have b := v.controls j
  have s : p j t^2 < x := d.less (d.sub finish) (Ioo_subset_Icc_self hx) (by
    rw [h]; linarith [(v j).2,b.pos,p_next j t])
  have q := (d.route.triple (d.sub finish) (Ioo_subset_Icc_self hx)
    (right_mem_Icc.mpr d.total.le) (Or.inl ⟨s,hx.2⟩)).estimate (Or.inl ⟨s,hx.2⟩)
  have z : G j t (p j t^2) = -p (j+1) t := by rw [p_next,neg_neg]
  rw [h,d.at_right,z,abs_of_pos (sub_pos.mpr s),abs_of_neg (by linarith [d.large,b.pos] :
    -R - -(19/20*p j t) < 0),abs_of_neg (by linarith [(v j).2,b.pos] :
    -(19/20*p j t) - -p (j+1) t < 0),abs_of_neg (by linarith [d.large,(v j).2,b.pos] :
    -R - -p (j+1) t < 0)] at q
  exact square_estimate (q := p (j+1) t) b.pos s d.large (by linarith [v.lower j])
    (by linarith [d.large,(v j).2,b.pos]) (Y := m j t (p j t^2))
    (by linarith [b.endpoints.2.2.1,v.low j]) (by linarith)

public lemma left_room (hx : x ∈ Ioo L T) (a : x < 0) (h : G j t x < 31/20*p j t) :
    -(19/20*p j t)^2 < x := by
  have b := v.controls j
  have q := (d.route.triple (d.sub start) (Ioo_subset_Icc_self hx)
    (left_mem_Icc.mpr d.total.le) (Or.inr ⟨hx.1,a⟩)).estimate (Or.inr ⟨hx.1,a⟩)
  have u : p j t < G j t x := d.route.anti (Ioo_subset_Icc_self hx) (d.sub start) a
  rw [d.at_left,show G j t 0 = p j t from rfl,sub_zero,abs_of_neg a,
    abs_of_pos (by linarith [d.large,b.pos] : 0 < R - G j t x),abs_of_pos (sub_pos.mpr u),
    abs_of_pos (by linarith [d.large,b.pos] : 0 < R - p j t)] at q
  exact left_estimate b.pos a d.large h (Y := m j t 0) (by linarith [b.endpoints.2.1,v.low j]) q

end Extension

end
end MandelbrotArea.Periods.Doubling
