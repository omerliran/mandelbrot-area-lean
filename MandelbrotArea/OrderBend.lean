module

public import MandelbrotArea.CoarseRatio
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
# Control of two consecutive returns before the sharp cutoff

The coarser height bound is already enough to make the next
squared-input return convex with normalized curvature at most 1/2.
Consequently the following ratio also satisfies the coarse bound.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

namespace Shape

variable {j : ℕ} {t u : ℝ} (d : Shape j t) (h : Turns t)
include d h

public lemma coarse_height : p (j+1) t ≤ (442/1000)*p j t :=
  (div_le_iff₀ d.pos).mp (d.bending.coarse h).le

public lemma coarse_slope : p j t * m j t 0 ≤ 185/100 := by
  linarith [d.endpoints.1,d.bending.coarse h]

private lemma coarse_square : p (j+1) t^2 ≤ (442/1000)^2*p j t^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (d.bending.sign h).le (d.coarse_height h) 2

public lemma near_height (a : u ∈ segment (j+1) t) :
    638/1000 * p j t ≤ G j t u := by
  have s := mul_le_mul_of_nonneg_right (d.coarse_slope h) d.pos.le
  have q := mul_le_mul_of_nonneg_left (a.2.trans (d.coarse_square h)) (d.slope _ start).le
  linarith [d.tangent (Simple.sub h a),d.pos]

private lemma near_tilt (a : u ∈ segment (j+1) t) :
    662/1000 * (p j t*m j t u) ≤ G j t u/p j t + ratio j t := by
  have b := d.unit_in (Simple.sub h a)
  have x : u/p j t^2 ≤ (442/1000)^2 :=
    (div_le_iff₀ (sq_pos_of_pos d.pos)).mpr (a.2.trans (d.coarse_square h))
  have k := d.V_drop b (right_mem_Icc.mpr zero_le_one) b.2
  rw [V,F,d.unit_mul,at_one,sub_neg_eq_add] at k
  refine le_trans ?_ k
  rw [mul_comm (662/1000:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg d.pos.le (d.slope _ (Simple.sub h a)).le)
  nlinarith [b.1]

private lemma near_floor (a : u ∈ segment (j+1) t) :
    9/10 ≤ p j t * m j t u := by
  have u0 := Simple.sub h a
  have q := mul_le_mul_of_nonneg_left (a.2.trans (d.coarse_square h)) (d.slope _ start).le
  apply (mul_le_mul_iff_right₀ d.pos).mp
  have l := mul_le_mul_of_nonneg_left d.endpoints.2.1 d.pos.le
  linarith [d.m_lower u0,d.pos,(d.bending.sign h),d.bending.toSimple.ratio_eq]

private lemma near_cancel (a : u ∈ segment (j+1) t) :
    1 ≤ 2*G j t u*m j t u := by
  linarith [mul_le_mul_of_nonneg_right (d.near_height h a)
    (d.slope _ (Simple.sub h a)).le,d.near_floor h a]

private lemma near_curve (a : u ∈ segment (j+1) t) :
    ξ (j+1) t u ≤ m j t u / G j t u := by
  have b := d.bending
  have s := Simple.sub h a
  have k := b.lands h a
  have g := d.slope _ s
  have w := d.slope _ k
  have y := d.near_height h a
  have r : 0 < G j t u := by linarith [d.pos]
  have i : ξ (j+1) t u = ξ j t u + m j t u/G j t u -
      2*G j t u*m j t u*ξ j t (G j t u^2) := by
    unfold ξ
    rw [e,m]
    field_simp
    ring
  have e : u ≤ G j t u^2 := a.2.trans (pow_le_pow_left₀ (b.sign h).le
    ((le_abs_self _).trans (b.order h a).1.le) _)
  rw [i]
  linarith [d.mono s k e,mul_le_mul_of_nonneg_right (d.near_cancel h a) (d.ξ_nn k)]

public theorem bend_twice : Bend (j+1) t := by
  have sim := d.bending.simpler h
  refine ⟨sim,?_⟩
  intro u a
  have r : 0 < G j t u := by linarith [d.near_height h a,d.pos]
  have q : p (j+1) t^2 * (m j t u / G j t u) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ r]
    have m0 := (d.slope _ (Simple.sub h a)).le
    have b := mul_le_mul_of_nonneg_right (d.coarse_square h) m0
    have l := mul_le_mul_of_nonneg_right (d.near_tilt h a) d.pos.le
    rw [add_mul,div_mul_cancel₀ _ d.pos.ne',d.ratio_eq] at l
    linarith [d.pos,d.near_height h a,d.coarse_height h]
  have y := (mul_le_mul_of_nonneg_left (d.near_curve h a) (sq_nonneg _)).trans q
  rw [ξ,← mul_div_assoc,div_le_iff₀ (sim.slope _ a)] at y
  linarith [mul_le_mul_of_nonneg_right a.2 (sim.convex _ a)]

public theorem coarse_twice : ratio (j+1) t < 442/1000 := (d.bend_twice h).coarse h

end Shape

end
end MandelbrotArea.Periods.Doubling
