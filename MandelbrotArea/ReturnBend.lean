module

public import MandelbrotArea.UnitReturn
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
# The curvature estimate survives doubling

In the recursion for e/m the old value is canceled by part of
the logarithmic derivative at the outer input. Monotonicity in
the squared input gives the sign needed for this cancellation.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

namespace Shape

variable {j : ℕ} {t u : ℝ} (d : Shape j t) (r : Ratio j t)
include d r

public lemma m_next (a : u ∈ segment (j+1) t) : 0 < m (j+1) t u := by
  rw [m]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (d.inside r a)) (d.slope _ (d.sub r a)))
    (d.slope _ (d.lands r a))

public lemma e_next (a : u ∈ segment (j+1) t) : 0 ≤ e (j+1) t u := by
  rw [e]
  exact add_nonneg (mul_nonneg (mul_nonneg (by linarith [d.inside r a])
    (d.convex _ (d.sub r a))) (d.slope _ (d.lands r a)).le)
    (mul_nonneg (by positivity) (d.bend (d.lands r a)))

public lemma ξ_next (a : u ∈ segment (j+1) t) :
    ξ (j+1) t u = ξ j t u + (m j t u / G j t u)*(1-2*G j t u^2*ξ j t (G j t u^2)) := by
  have b := d.inside r a
  have c := d.slope _ (d.sub r a)
  have x := d.slope _ (d.lands r a)
  unfold ξ
  rw [e,m]
  field_simp

public lemma ξ_next_mono : MonotoneOn (ξ (j+1) t) (segment (j+1) t) := by
  intro x hx y hy hxy
  have a := d.lands r hx
  have b := d.lands r hy
  have h := d.G_anti (d.sub r hx) (d.sub r hy) hxy
  have c := pow_le_pow_left₀ (d.inside r hy).le h 2
  rw [d.ξ_next r hx,d.ξ_next r hy]
  apply add_le_add (d.mono (d.sub r hx) (d.sub r hy) hxy)
  apply mul_le_mul (d.quotient_mono r hx hy hxy) _
    _ (div_nonneg (d.slope _ (d.sub r hy)).le (d.inside r hy).le)
  · exact sub_le_sub_left (mul_le_mul (mul_le_mul_of_nonneg_left c (by norm_num))
      (d.mono b a c) (d.ξ_nn b) (by positivity)) 1
  · linarith [mul_le_mul_of_nonneg_right a.2 (d.ξ_nn a),d.ξ_bound a]

public lemma ξ_next_le (a : u ∈ segment (j+1) t) :
    ξ (j+1) t u ≤ m j t u / G j t u := by
  have u0 := d.sub r a
  have b := d.lands r a
  have t1 := d.mono u0 b (a.2.trans (d.separation r a).le)
  have w := mul_le_mul_of_nonneg_right (d.cancellation r a) (d.ξ_nn b)
  rw [d.ξ_next r a]
  have g := d.inside r a
  have q : m j t u/G j t u * (1-2*G j t u^2*ξ j t (G j t u^2)) =
      m j t u/G j t u-2*G j t u*m j t u*ξ j t (G j t u^2) := by field_simp
  rw [q]
  linarith

/-- Integrate the old slope from the inner input to the right endpoint.
This is stronger than just using the maximum slope at zero. -/
public lemma tilt (a : u ∈ segment (j+1) t) :
    67/100 * (p j t*m j t u) ≤ G j t u/p j t + ratio j t := by
  have b := d.unit_in (d.sub r a)
  have x : u/p j t^2 ≤ (42/100)^2 :=
    (div_le_iff₀ (sq_pos_of_pos d.pos)).mpr (a.2.trans (short r))
  have k := d.V_drop b (right_mem_Icc.mpr zero_le_one) b.2
  rw [V,F,d.unit_mul,at_one,sub_neg_eq_add] at k
  refine le_trans ?_ k
  rw [mul_comm (67/100:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg d.pos.le (d.slope _ (d.sub r a)).le)
  nlinarith [b.1]

public lemma ξ_preserved (a : u ∈ segment (j+1) t) :
    p (j+1) t^2 * e (j+1) t u ≤ 11/25 * m (j+1) t u := by
  have v := d.slope _ (d.sub r a)
  have q : p (j+1) t^2 * (m j t u / G j t u) ≤ 11/25 := by
    rw [← mul_div_assoc,div_le_iff₀ (d.inside r a)]
    have b := mul_le_mul_of_nonneg_right (short r) v.le
    have l := mul_le_mul_of_nonneg_right (d.tilt r a) d.pos.le
    rw [add_mul,div_mul_cancel₀ _ d.pos.ne',d.ratio_eq] at l
    linarith [d.pos,(d.location r a).1,r.bound]
  have y := (mul_le_mul_of_nonneg_left (d.ξ_next_le r a) (sq_nonneg _)).trans q
  rw [ξ,← mul_div_assoc,div_le_iff₀ (d.m_next r a)] at y
  exact y

public theorem double (a : 0 < p (j+1) t) : Shape (j+1) t :=
  ⟨a,fun _ ↦ d.m_next r,fun _ ↦ d.e_next r,fun _ ↦ d.ξ_preserved r,d.ξ_next_mono r⟩

end Shape

end
end MandelbrotArea.Periods.Doubling
