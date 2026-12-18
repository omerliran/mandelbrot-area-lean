module

public import MandelbrotArea.ReturnBend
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
# Propagation of the parameter tangent

The parameter derivative need only stay positive on the smaller
interval. On the full interval we use an upper bound, together
with an estimate for the mixed derivative relative to the slope.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

public structure Tangent (j : ℕ) (t : ℝ) extends Shape j t where
  speed : 0 < H j t
  mixed : ∀ u ∈ segment j t, 0 ≤ l j t u
  small : ∀ u ∈ segment j t, p j t*l j t u ≤ 2*H j t*m j t u

namespace Tangent

variable {j : ℕ} {t u : ℝ} (d : Tangent j t)
include d

public lemma h_le (a : u ∈ segment j t) : h j t u ≤ H j t := by
  have b : AntitoneOn (h j t) (segment j t) :=
    fall fun _ hv ↦ ⟨_,h_space _ _ _,neg_nonpos.mpr (d.mixed _ hv)⟩
  exact b start a a.1

public lemma h_lower (a : u ∈ segment j t) :
    H j t*(2*G j t u-p j t) ≤ p j t*h j t u := by
  have b : MonotoneOn (fun x ↦ p j t*h j t x - 2*H j t*G j t x) (segment j t) := by
    apply rise
    intro x hx
    exact ⟨_,((h_space j t x).const_mul _).fun_sub ((G_space j t x).const_mul _),
      by linarith [d.small x hx]⟩
  have l := b start a a.1
  dsimp at l
  rw [show G j t 0 = p j t from rfl,show h j t 0 = H j t from rfl] at l
  linarith

public lemma speed_lower :
    (2*(p j t*m j t (p j t^2))-1)*H j t ≤ H (j+1) t := by
  rw [H_next]
  linarith [d.h_le finish]

public theorem increase :
    (14/25+39/25*ratio j t)*H j t ≤ H (j+1) t := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ d.speed.le) d.speed_lower
  linarith [d.endpoints.2.2.1]

public lemma forward (q : 0 ≤ p (j+1) t) : 14/25 * H j t ≤ H (j+1) t := by
  have b : 0 ≤ ratio j t := div_nonneg q d.pos.le
  linarith [d.increase,mul_nonneg b d.speed.le]

public lemma speed_next (q : 0 ≤ p (j+1) t) : 0 < H (j+1) t :=
  (mul_pos (by norm_num) d.speed).trans_le (d.forward q)

public lemma ratio_strict (q : 0 ≤ p (j+1) t) :
    ratio j t * H j t < H (j+1) t := by
  have b : 0 ≤ ratio j t := div_nonneg q d.pos.le
  linarith [d.increase,mul_nonneg b d.speed.le,d.speed]

variable (r : Ratio j t)
include r

public lemma h_inner (a : u ∈ segment (j+1) t) : 0 < h j t u := by
  have b : 0 < 2*G j t u-p j t := by linarith [(d.location r a).1,d.pos]
  exact pos_of_mul_pos_right ((mul_pos d.speed b).trans_le (d.h_lower (d.sub r a))) d.pos.le

public lemma mixed_next (a : u ∈ segment (j+1) t) : 0 ≤ l (j+1) t u := by
  have yp := d.inside r a
  have b := d.sub r a
  have v := d.lands r a
  have w := d.slope _ b
  have g := d.slope _ v
  have k := d.mixed _ b
  have r1 := d.mixed _ v
  have t1 := d.h_inner r a
  have z := d.bend v
  rw [l]
  positivity

public lemma mixed_bound (a : u ∈ segment (j+1) t) :
    p j t*l (j+1) t u ≤ 11/2*H j t*m (j+1) t u := by
  have yp := d.inside r a
  have b := d.sub r a
  have v := d.lands r a
  have w := d.slope _ b
  have g := d.slope _ v
  have k := d.h_inner r a
  have f := mul_le_mul_of_nonneg_right (d.small _ b)
    (show 0 ≤ 2*G j t u*m j t (G j t u^2) by positivity)
  have i := mul_le_mul_of_nonneg_right (d.small _ v)
    (show 0 ≤ 2*G j t u*m j t u by positivity)
  have x : p j t*h j t u ≤ 3/2*G j t u*H j t := by
    refine (mul_le_mul_of_nonneg_left (d.h_le b) d.pos.le).trans
      (mul_le_mul_of_nonneg_right ?_ d.speed.le)
    linarith [(d.location r a).1,d.pos]
  have q := mul_le_mul_of_nonneg_right x (show 0 ≤ 2*m j t u*m j t (G j t u^2) by positivity)
  have y := mul_nonneg (mul_nonneg (mul_nonneg d.pos.le w.le) k.le)
    (mul_nonneg (sq_nonneg (G j t u)) (d.convex _ v))
  rw [l,m]
  linarith

public theorem double (a : 0 < p (j+1) t) : Tangent (j+1) t := by
  refine ⟨d.toShape.double r a,d.speed_next a.le,fun _ ↦ d.mixed_next r,?_⟩
  intro u hu
  have v : 11/2 * ratio j t * H j t ≤ 2*H (j+1) t := by
    have q : 11/2 * ratio j t ≤ 2*(14/25+39/25*ratio j t) := by linarith [(d.fraction r).2]
    linarith [mul_le_mul_of_nonneg_right q d.speed.le,d.increase]
  have t1 := mul_le_mul_of_nonneg_left (d.mixed_bound r hu) (d.fraction r).1
  have t2 := mul_le_mul_of_nonneg_right v (d.m_next r hu).le
  rw [← d.ratio_eq]
  linarith

end Tangent

end
end MandelbrotArea.Periods.Doubling
