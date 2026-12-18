module

public import MandelbrotArea.Lambert
public import MandelbrotArea.Positive
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The complex extension of the endpoint combination

The same majorant that gives holomorphy on compact subdisks will
allow radial limits after multiplication by one minus the radius.
-/

open Filter Set Metric MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def area (q : ℕ) := volume.real (layer q)

public lemma area_sum : Summable area := period_sum.summable

public lemma area_nonneg (q : ℕ) : 0 ≤ area q := measureReal_nonneg

@[expose] public def piece (q : ℕ) (z : ℂ) := (area q : ℂ) * (2*z^q/(1+z^q))

@[expose] public def B (z : ℂ) := ∑' q, piece q z

public theorem B_real {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    B x = ((2 * L x - 4 * L (x^2) : ℝ) : ℂ) := by
  rw [lambert_difference hx h1, Complex.ofReal_tsum]
  apply tsum_congr
  intro q
  simp [piece,area]

public lemma denom_bound {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) (q : ℕ) :
    1-r ≤ ‖1+z^q‖ := by
  have le := (norm_nonneg _).trans hz
  by_cases h : q = 0
  · rw [h,pow_zero,one_add_one_eq_two,Complex.norm_ofNat]
    linarith
  have t := norm_sub_norm_le (1:ℂ) (-(z^q))
  rw [norm_one,norm_neg,norm_pow,sub_neg_eq_add] at t
  have e := pow_le_pow_of_le_one (norm_nonneg z) (hz.trans hr.le)
    (show 1 ≤ q from Nat.pos_of_ne_zero h)
  rw [pow_one] at e
  linarith

public lemma piece_bound {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) (q : ℕ) :
    ‖piece q z‖ ≤ area q * (2/(1-r)) := by
  rw [piece,norm_mul,Complex.norm_real,Real.norm_of_nonneg (area_nonneg q),norm_div,
    norm_mul,Complex.norm_ofNat,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (area_nonneg q)
  exact div_le_div₀ (by norm_num)
    (by linarith [pow_le_one₀ (norm_nonneg z) (hz.trans hr.le) (n := q)])
    (sub_pos.mpr hr) (denom_bound hz hr q)

public theorem B_holomorphic : DifferentiableOn ℂ B (ball (0:ℂ) 1) := by
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  obtain ⟨r,le,hr⟩ := exists_between hz
  have h : DifferentiableOn ℂ B (ball (0:ℂ) r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (F := piece)
      (area_sum.mul_right (2/(1-r))) ?_ isOpen_ball ?_
    · intro q w hw
      rw [mem_ball, dist_zero_right] at hw
      have ne := norm_pos_iff.mp ((sub_pos.mpr hr).trans_le (denom_bound hw.le hr q))
      exact ((differentiableWithinAt_const (area q : ℂ)).mul
        (((differentiableWithinAt_const (2:ℂ)).mul (differentiableWithinAt_id.pow q)).div
          ((differentiableWithinAt_const (1:ℂ)).add (differentiableWithinAt_id.pow q)) ne))
    · intro q w hw
      rw [mem_ball,dist_zero_right] at hw
      exact piece_bound hw.le hr q
  exact (h.differentiableAt (isOpen_ball.mem_nhds
    (by rwa [mem_ball,dist_zero_right] : z ∈ ball (0:ℂ) r))).differentiableWithinAt

public lemma scaled_bound {z : ℂ} {r : ℝ} (hz : ‖z‖ = 1) (hr : 0 ≤ r) (h1 : r < 1)
    (q : ℕ) : ‖((1-r:ℝ):ℂ) * piece q (r*z)‖ ≤ 2*area q := by
  have e : ‖(r:ℂ)*z‖ = r := by rw [norm_mul,Complex.norm_real, Real.norm_of_nonneg hr,hz,mul_one]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr h1.le)]
  refine (mul_le_mul_of_nonneg_left (piece_bound e.le h1 q) (sub_nonneg.mpr h1.le)).trans_eq ?_
  have p := sub_pos.mpr h1
  field_simp

end
end MandelbrotArea.Periods
